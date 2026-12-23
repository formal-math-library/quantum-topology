/-
Lemmas only: a finger across a lower circle matches the generators by a birth.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Witness
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Bigon
import Canon.Lemmas.FloerApplications.Signs.Finger.FarPoints
import Canon.Lemmas.FloerApplications.Signs.Finger.Potential
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Units
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Waves

/-!
# A birth

At a small finger across a lower circle the generators of the diagram with the two new crossings
are the translates of those without and pairs with a lens.  The lens counts one modulo two near
the complex structure, and the non-negative discs and triangles off the basepoints form no cycle
along this matching, in the order of a birth and in that of a death.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_isFingerBirth_of_birth`: the finger.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsCircleWitness bandCurve topPoint
  isCircleSystem_comp_exp)
open FarFloer.Based (BasedDiagram AnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isAdmissible_withCircles)
open FarFloer.Signs (IsTangencyAt IsBandShift IsBirthCrossing IsBirthWindows IsWindowData
  IsTranslateBy HasWaveRegion exists_birthAngles exists_slices)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram} {b c : Fin D.d → Circle → D.Surface}

/-- The data of a birth from the circles `b` to the circles `c`: units of the lens, windows, far
points and the side of the finger. -/
structure IsBirth (D : BasedDiagram) (b c : Fin D.d → Circle → D.Surface)
    (hc : IsDiagramFamily D c) (hac : CurveFamily.Crosses D.lower c) (T : D.Surface → D.Surface) :
    Prop where
  /-- The birth with its lens, windows, far points and side. -/
  exists_data : ∃ (p p' : D.Surface) (k₀ i₀ : Fin D.d) (lo₀ hi₀ : ℝ) (Qf K : Set D.Surface)
    (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
    (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
    (qq : D.Surface → ZMod 4 → D.Surface) (side : D.Surface → ℤ),
    (∀ A : AnalyticData (withCircles (isDiagramFamily_lower D) hc hac),
      ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        ∀ (x y : (withCircles (isDiagramFamily_lower D) hc hac).Generator) (M : Multiset D.Surface),
          SymmetricProductSpace.points x.1 = p ::ₘ M →
          SymmetricProductSpace.points y.1 = p' ::ₘ M →
          hatMatrix (withCircles (isDiagramFamily_lower D) hc hac) J x y = 1) ∧
    IsBirthCrossing (range ∘ D.lower) (range ∘ b) (range ∘ c) k₀ i₀ T p p' ∧
    IsBirthWindows D.lower b circ lo hi T p p' k₀ lo₀ hi₀ ∧
    IsWindowData D.lower b Qf K circ lo hi ch qq ∧
    range D.w ⊆ Qf ∧ Disjoint (circleSet c) K ∧
    (D.lower k₀ (Circle.exp lo₀) ∈ K ∧ D.lower k₀ (Circle.exp hi₀) ∈ K) ∧
    ∀ f : D.Surface → ℤ,
      (∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet D.lower ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (D.lower k₀) hi₀ m → HasJump f (D.lower k₀) lo₀ n →
      ∀ u ∈ Qf, ∀ v ∈ Qf,
        v ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n)

variable {T : D.Surface → D.Surface} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
  {hab : CurveFamily.Crosses D.lower b} {hac : CurveFamily.Crosses D.lower c}

open Slide (CoreGenerator SlideArrow) in
/-- **The generators at a birth** are translates and pairs that count one, and the non-negative
domains form no cycle along this matching in either order. -/
theorem IsBirth.exists_pairs (h : IsBirth D b c hc hac T)
    (hadm : (withCircles (isDiagramFamily_lower D) hb hab).IsAdmissible) :
    ∃ (E : Type) (_ : Fintype E) (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac),
      (∀ x, IsTranslateBy D.lower T x.1 (e (.inl x)).1) ∧
      (∀ A : AnalyticData (withCircles (isDiagramFamily_lower D) hc hac),
        ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
          𝓝[{J | A.IsPath J}]
            complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
          ∀ i, hatMatrix (withCircles (isDiagramFamily_lower D) hc hac) J (e (.inr (.inl i)))
            (e (.inr (.inr i))) = 1) ∧
      (∀ θ p, ¬ Relation.TransGen (SlideArrow e θ) p p) ∧
      ∀ θ p, ¬ Relation.TransGen (DeathArrow e θ) p p := by
  obtain ⟨p, p', k₀, i₀, lo₀, hi₀, Qf, Kf, circ, lo, hi, ch, qq, side, hlens, hcr, hW, hfar, hwQ,
    hcK, hK₀, hside⟩ := h.exists_data
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles (isDiagramFamily_lower D) hc hac).finite_generator
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have haf := (withCircles (isDiagramFamily_lower D) hb hab).isCurveFamily_lower
  have hbf := (withCircles (isDiagramFamily_lower D) hb hab).isCurveFamily_upper
  have hcf := (withCircles (isDiagramFamily_lower D) hc hac).isCurveFamily_upper
  refine ⟨E, Fintype.ofFinite E, e, fun x => ⟨_, fun k => ⟨_, rfl⟩, hx x, hxT x⟩, fun A => ?_,
    fun θ => ?_, fun θ => ?_⟩
  · filter_upwards [hlens A] with J hJ i
    obtain ⟨R, h₁, h₂⟩ := hpts i
    exact hJ _ _ R h₁ h₂
  · refine FarFloer.Signs.not_transGen_self_of_finger haf hbf hcf hfar (w := range D.w) hwQ hcK
      hadm hK₀ hside (sx := Sum.elim (fun x => x.1) fun m => (e (.inr (.inl m))).1)
      (tg := fun j => (e (Sum.map id Sum.inr j)).1) (par := par) (par' := par')
      (by rintro (x | m); exacts [hx x, hm m]) (by rintro (x | m); exacts [hx' x, hm' m])
      hwc hwc₀ hinj ?_
    rintro i j ⟨hne, f, hdom, hfw, hnn⟩
    refine ⟨hne, f, ?_, hfw, hnn⟩
    rcases hdom with ⟨x, rfl, hf⟩ | ⟨m, φ, rfl, hf⟩
    exacts [Or.inl ⟨θ, Or.inl hf⟩, Or.inr ⟨φ, hf⟩]
  · refine FarFloer.Signs.not_transGen_self_of_finger haf hbf hcf hfar (w := range D.w) hwQ hcK
      hadm hK₀ hside (sx := fun j => (e (Sum.map id Sum.inl j)).1)
      (tg := Sum.elim (fun x => x.1) fun m => (e (.inr (.inr m))).1)
      (par := Sum.elim (fun x => par' (.inl x)) fun m => par (.inr m))
      (par' := Sum.elim (fun x => par (.inl x)) fun m => par' (.inr m))
      (by rintro (x | m); exacts [hx' x, hm m]) (by rintro (x | m); exacts [hx x, hm' m])
      (by rintro (x | m) q hq; exacts [(hwc (.inl x) q hq).symm, hwc (.inr m) q hq])
      (by rintro (x | m); exacts [(hwc₀ (.inl x)).symm, hwc₀ (.inr m)])
      (fun i j hij => hinj i j fun q hq => by
        rcases i with x | m <;> rcases j with x' | m' <;>
          simpa only [Sum.elim_inl, Sum.elim_inr, hwc _ q hq] using hij q hq) ?_
    rintro i j ⟨hne, f, hdom, hfw, hnn⟩
    refine ⟨hne, f, ?_, hfw, hnn⟩
    rcases hdom with ⟨x, rfl, hf⟩ | ⟨m, φ, rfl, hf⟩
    exacts [Or.inl ⟨θ, Or.inr hf⟩, Or.inr ⟨φ, hf⟩]

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- **A small finger across a lower circle is a birth**, with a shift along the bands as short as
wished. -/
theorem eventually_isBirth (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsDiagramFamily D (bandCurve G (-(c * a), 0)) →
      CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)) →
      ∀ (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
        (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      ∃ T, IsBirth D (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) hY hxY T ∧
        IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T := by
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have hα : IsCircleSystem (∅ : Set D.Surface) fun j => D.lower j ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  have hexp : ∀ i u, bandCurve G 0 i (Circle.exp u) = G i (u, 0) := fun i u => by
    rw [bandCurve_exp hG]
    simp [FloerAnalysis.Isotopy.wave]
  obtain ⟨V, hV, hshort⟩ := exists_slices hG (B := circleSet (bandCurve G 0)) (fun x hx => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    exact ⟨i, u, (hexp i u).symm⟩) hδ
  have hfarev := W.eventually_farPoints hG D.isCurveFamily_lower hα.contMDiff
    (Diag.isCurveFamily_of_isSmoothEmbedding hc₀.isSmoothEmbedding hc₀.disjoint) hexp
    ((finite_range D.w).union hQ)
    (fun x hx => ⟨mem_univ x, disjoint_left.1 hwit.1 hx⟩) fun p hp => hV p hp.2
  filter_upwards [hfarev, nhdsWithin_le_nhds (W.eventually_isGraphLens hG hα),
    eventually_waves hQ hwit hG ha] with c hfar hlens hwaves hX hxX hY hxY
  obtain ⟨hc0, -, -, -, -, -, -, hwitY⟩ := hwaves
  let E := withCircles (isDiagramFamily_lower D) hY hxY
  obtain ⟨s, hs, t, ht, hqs, hqt, hne, -, hoff, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, T,
    side, hfd, hwQ, hcK, hK₀, hbirth, hshift, hside⟩ :=
    hfar _ _ (withCircles (isDiagramFamily_lower D) hX hxX).isCurveFamily_upper
      E.isCurveFamily_upper hxX (fun i => by rw [← range_bandCurve_sine hG, neg_mul])
      (range_bandCurve_sine hG a c)
  obtain ⟨lo', hi', L, hbox⟩ := hlens hc0 s hs t ht hqs hqt hne
  obtain ⟨p, p', hpp, hpair, -, hflat, hclass⟩ := L.exists_bigon_based (D := E) (hG.isBand i₀)
    (fun u hu y hy => by
      rw [← (hbox u hu y hy).1]
      exact (iff_of_eq (congrArg (G i₀ (u, y) ∈ ·) (iUnion_congr fun j =>
        Circle.exp_surjective.range_comp (D.lower j)))).symm)
    (fun u hu y hy => by
      rw [← (hbox u hu y hy).2]
      exact iff_of_eq (congrArg (G i₀ (u, y) ∈ ·)
        (iUnion_congr fun i => range_bandCurve_sine hG a c i)))
  obtain ⟨hcr, hW⟩ := hbirth p p' hpp hpair
  refine ⟨T, ⟨p, p', k₀, i₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, fun A => ?_, hcr, hW,
    hfd, subset_union_left.trans hwQ, hcK, hK₀, hside⟩, fun x hx => ?_⟩
  · have := E.finite_generator
    have hone : ∀ x y : E.Generator, ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) in 𝓝[{J | A.IsPath J}]
          complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        (∃ M : Multiset D.Surface, SymmetricProductSpace.points x.1 = p ::ₘ M ∧
          SymmetricProductSpace.points y.1 = p' ::ₘ M) → hatMatrix E J x y = 1 := by
      intro x y
      by_cases hxy : ∃ M : Multiset D.Surface, SymmetricProductSpace.points x.1 = p ::ₘ M ∧
          SymmetricProductSpace.points y.1 = p' ::ₘ M
      swap
      · exact Eventually.of_forall fun _ h' => absurd h' hxy
      obtain ⟨M, hx, hy⟩ := hxy
      obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := hclass x y M hx hy
      exact (eventually_hatMatrix_eq_one A hwitY hψ
        (fun m => indicator_of_notMem (disjoint_left.1 hoff (Or.inl ⟨m, rfl⟩)) _)
        (fun z hz => indicator_of_notMem (disjoint_left.1 hoff (Or.inr hz)) _)
        hμ hflat (Or.inl hpoly)).mono fun _ h _ => h
    exact (eventually_all.2 fun x => eventually_all.2 (hone x)).mono
      fun J hJ x y M hx hy => hJ x y ⟨M, hx, hy⟩
  · obtain ⟨_, -, hxV, hTV⟩ := hshift x hx
    exact ⟨sdiff_subset (hcr.bijOn.mapsTo hx), hshort _ x hxV (T x) hTV⟩

/-- A point of a torus has an order with its entries on the circles. -/
theorem exists_perm_of_mk_mem_torus {d : Fin D.d → Circle → D.Surface} {r : Fin D.d → D.Surface}
    (h : SymmetricProductSpace.mk r ∈ torus (range ∘ d)) :
    ∃ τ : Equiv.Perm (Fin D.d), ∀ k, r k ∈ range (d (τ k)) := by
  obtain ⟨p, hp, hpr⟩ := h
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hpr
  exact ⟨σ, fun k => hp (σ k)⟩

/-- **The finger across a lower circle.** -/
theorem eventually_isFingerBirth_of_birth
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (withCircles (isDiagramFamily_lower D) hX hxX).IsAdmissible ∧
      (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible ∧
      ∃ (E : Type) (_ : Fintype E)
        (e : Slide.CoreGenerator hX hxX ⊕ (E ⊕ E) ≃ Slide.CoreGenerator hY hxY),
        IsFingerBirth D G (-(c * a), 0) (c * a, 0) hX hY hxX hxY e := by
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  obtain ⟨δ, hδ, ε, hε, hreg⟩ := W.exists_fingerRegions hG D.isCurveFamily_lower
    (isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _)
  filter_upwards [eventually_isBirth hc₀ hQ hwit hG W hδ, hreg, eventually_waves hQ hwit hG ha]
    with c hbirth hreg hwaves hX hxX hY hxY
  obtain ⟨-, hv, hv', hsum, hsum', hne, hwitX, hwitY⟩ := hwaves
  obtain ⟨T, hB, hT⟩ := hbirth hX hxX hY hxY
  have hadX := isAdmissible_withCircles (isDiagramFamily_lower D) hX hxX hwitX
  have key := fun k i p hp => hreg rfl rfl hT k i p hp
  obtain ⟨E, hE, e, htr, hpair, hbirthA, hdeathA⟩ := hB.exists_pairs hadX
  refine ⟨hadX, isAdmissible_withCircles _ hY hxY hwitY, E, hE, e,
    fun hXY h3 => ?_, fun hYX h3 => ?_, hpair, hbirthA, hdeathA⟩
  · have hadm := FarFloer.Based.Isotopy.isAdmissible_waveTriple (v := (-(c * a), 0))
      (v' := (c * a, 0)) hG (by linarith) (isDiagramFamily_lower D) hX hY hxX hXY hxY h3 hwitX
    have hR : ∀ (x : (withCircles (isDiagramFamily_lower D) hX hxX).Generator)
        (y : (withCircles (isDiagramFamily_lower D) hY hxY).Generator),
        (∃ g, g.1 = x.1 ∧ (e (.inl g)).1 = y.1) →
        ∃ (τ : Equiv.Perm (Fin D.d)) (p p' : Fin D.d → D.Surface),
          x.1 = SymmetricProductSpace.mk p ∧ y.1 = SymmetricProductSpace.mk p' ∧
          ∀ k, HasWaveRegion G D.lower ε (-(c * a), 0) (c * a, 0) k (τ k) (p k) (p' k) := by
      rintro ⟨x, hx⟩ y ⟨g, rfl, hg⟩
      obtain ⟨r, hr, hgr, hy⟩ := hg ▸ htr g
      obtain ⟨τ, hτ⟩ := exists_perm_of_mk_mem_torus (hgr ▸ hx.2)
      exact ⟨τ, r, T ∘ r, hgr.symm, hy.symm, fun k => (key k (τ k) (r k) ⟨hr k, hτ k⟩).2.1⟩
    exact ⟨eventually_ncard_eq_one_of_waveRegions (D := D)
        (R := fun x y => ∃ g, g.1 = x ∧ (e (.inl g)).1 = y) hG hv' hsum hne hwitX hadm hε hR,
      exists_nhds_ncard_eq_one_of_waveRegions (D := D)
        (R := fun x y => ∃ g, g.1 = x ∧ (e (.inl g)).1 = y) hG hv' hsum hne hwitX hadm hε hR⟩
  · have hadm := FarFloer.Based.Isotopy.isAdmissible_waveTriple (v := (c * a, 0))
      (v' := (-(c * a), 0)) hG (by linarith) (isDiagramFamily_lower D) hY hX hxY hYX hxX h3 hwitY
    have hR : ∀ (x : (withCircles (isDiagramFamily_lower D) hY hxY).Generator)
        (y : (withCircles (isDiagramFamily_lower D) hX hxX).Generator),
        (∃ g, g.1 = y.1 ∧ (e (.inl g)).1 = x.1) →
        ∃ (τ : Equiv.Perm (Fin D.d)) (p p' : Fin D.d → D.Surface),
          x.1 = SymmetricProductSpace.mk p ∧ y.1 = SymmetricProductSpace.mk p' ∧
          ∀ k, HasWaveRegion G D.lower ε (c * a, 0) (-(c * a), 0) k (τ k) (p k) (p' k) := by
      rintro x ⟨y, hy⟩ ⟨g, rfl, hg⟩
      obtain ⟨r, hr, hgr, hx⟩ := hg ▸ htr g
      obtain ⟨τ, hτ⟩ := exists_perm_of_mk_mem_torus (hgr ▸ hy.2)
      exact ⟨τ, T ∘ r, r, hx.symm, hgr.symm, fun k => (key k (τ k) (r k) ⟨hr k, hτ k⟩).2.2⟩
    exact ⟨eventually_ncard_eq_one_of_waveRegions (D := D)
        (R := fun x y => ∃ g, g.1 = y ∧ (e (.inl g)).1 = x) hG hv hsum' hne.symm hwitY hadm hε hR,
      exists_nhds_ncard_eq_one_of_waveRegions (D := D)
        (R := fun x y => ∃ g, g.1 = y ∧ (e (.inl g)).1 = x) hG hv hsum' hne.symm hwitY hadm hε hR⟩

end FloerTheory.BorderedUniqueness.Finger

end
