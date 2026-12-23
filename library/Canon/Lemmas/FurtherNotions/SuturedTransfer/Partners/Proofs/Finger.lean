/-
Small fingers keep the groups of twisted systems.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.Proofs.Pair
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.BandModel
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.TripleGroups

/-!
# Small fingers and twisted groups

Across a small finger of the upper circles the generators before the birth have a short shift along
the bands to those after it, apart from the two new crossings.  The signed maps of the triangles
through the top of the two waves exist for twists of the systems by weights on the lower circles.
Cut down along closed sets of generators that correspond under the shift they are bijective in
homology, so the twisted groups before and after the finger are the same.

## Main results

* `FurtherNotions.SuturedTransfer.nonempty_equiv_of_birth`: the groups of systems with a near map.
* `FurtherNotions.SuturedTransfer.eventually_shiftKeepsGroups_finger`: one tangency.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based FarFloer.Sutured
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve topPoint)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (IsBirthCrossing IsBirthWindows IsWindowData IsTranslateBy exists_birthAngles
  bijective_homology_of_finger IsTangencyAt IsBandShift)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram}

/-- **A birth.**  Systems with a signed map near the complex structure have the same groups on
closed sets that correspond under the translates, apart from two new crossings. -/
theorem nonempty_equiv_of_birth {a b c : Fin D.d → Circle → D.Surface}
    {ha : IsDiagramFamily D a} {hb : IsDiagramFamily D b} {hc : IsDiagramFamily D c}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c}
    {θ : SymmetricProductSpace D.Surface D.d} {T : D.Surface → D.Surface} {p p' : D.Surface}
    {k₀ i₀ : Fin D.d} {lo₀ hi₀ : ℝ} {Q K : Set D.Surface} {circ : D.Surface → Fin D.d}
    {lo hi : D.Surface → ℝ} {ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    {qq : D.Surface → ZMod 4 → D.Surface} {side : D.Surface → ℤ}
    {S : Set (withCircles ha hc hac).Generator} {S' : Set (withCircles ha hb hab).Generator}
    (hcr : IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ c) k₀ i₀ T p p')
    (hfar : IsWindowData a b Q K circ lo hi ch qq) (hwQ : range D.w ⊆ Q)
    (hcK : Disjoint (circleSet c) K)
    (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : D.Surface → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    (hW : IsBirthWindows a b circ lo hi T p p' k₀ lo₀ hi₀)
    (hP : (withCircles ha hc hac).IsAdmissible) (hadm : (withCircles ha hb hab).IsAdmissible)
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (hcompat : ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ S' ↔ v ∈ S))
    (hpair : HasHatPairUnits (withCircles ha hc hac) p p')
    {A : AnalyticData (withCircles ha hc hac)} {A' : AnalyticData (withCircles ha hb hab)}
    {o : Systems A} {o' : Systems A'}
    (hmap : HasNearHatMaps o o' θ (IsTranslateBy a T))
    (Good Good' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop)
    (hG : A.HoldsForGenericPath Good) (hG' : A'.HoldsForGenericPath Good') :
    ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o' J' S' ≃+ hatGroupOn o J S) := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm, hm', hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have := (withCircles ha hb hab).finite_generator
  have hfinY := (withCircles ha hc hac).finite_generator
  set e' := (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans
    (e.trans (Equiv.Set.univ _).symm) with he'
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  obtain ⟨J, J', hJ, hJ', ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, F, hFsupp, hcomm, hunit⟩ :=
    hmap _ _ (holdsForGenericPath_orbitSigns_square (hasHatSquareZero hP) A hG)
      (holdsForGenericPath_orbitSigns_square (hasHatSquareZero hadm) A' hG') _ (fun _ => True)
      (hpair A) (Eventually.of_forall fun _ => trivial)
  obtain ⟨F', hcomm', hsame, hsub, hiso⟩ := exists_hatTruncation o o' hcomm hS hS'
  refine ⟨J, J', hgJ, hgJ', hiso ?_⟩
  exact bijective_homology_of_finger (withCircles ha hb hab).isCurveFamily_lower
    (withCircles ha hb hab).isCurveFamily_upper (withCircles ha hc hac).isCurveFamily_upper hfar hwQ
    hcK hadm hK₀ hside e' (pX := fun x => x.1.1) (pY := fun y => y.1.1)
    (par := fun i => par (Sum.map (·.1) id i)) (par' := fun i => par' (Sum.map (·.1) id i))
    (by rintro (x | m); exacts [hx x.1, hm m]) (by rintro (x | m); exacts [hx' x.1, hm' m])
    (fun i => hwc _) (fun i => hwc₀ _)
    (fun i j h => (Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩) (hinj _ _ h))
    (hdJ' o') (hdJ o) hcomm'
    (fun x => by
      have ht : IsTranslateBy a T x.1.1 (e (.inl x.1)).1 :=
        ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩
      rw [hsame x (e' (.inl x)) (hcompat x.1 (e (.inl x.1)) ht)]
      exact hunit x _ ht)
    (fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hnJ hsJ o _ _ R h₁ h₂)
    (fun x y h => ⟨θ, hFsupp x y (hsub x y h)⟩)
    fun y y' h => by
      obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero A hJ o h
      exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
        hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩

variable {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

/-- **Twisted groups along a small finger.**  A shift as short as wished along the bands moves every
generator before the birth to one after it and keeps the twisted groups. -/
theorem eventually_shiftKeepsGroups_finger (Λ : Type*) (hc₀ : IsDiagramFamily D (bandCurve G 0))
    (hQ : Q.Finite) (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsDiagramFamily D (bandCurve G (-(c * a), 0)) →
      CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)) →
      IsDiagramFamily D (bandCurve G (c * a, 0)) →
      CurveFamily.Crosses D.lower (bandCurve G (c * a, 0)) →
      ∃ T : D.Surface → D.Surface,
        IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T ∧
        ShiftKeepsGroups Λ (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  obtain ⟨δ₀, hδ₀, hcount⟩ := hasFingerCounts_of_isTangencyAt hQ hwit hG W
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  filter_upwards [eventually_fingerData hc₀ hQ hwit hG W (lt_min hδ hδ₀), hcount,
    eventually_fingerTriples hQ hwit hG W, hsmall, self_mem_nhdsWithin]
    with c hdata hc htri hca (hc0 : 0 < c) hX hxX hY hxY
  obtain ⟨hadX, hadY, p, p', T, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, hu, hT, hcr, hW,
    hfar, hwQ, hcK, hK₀, hside⟩ := hdata hX hxX hY hxY
  have hwQ := subset_union_left.trans hwQ
  have hmono : ∀ ε, min δ δ₀ ≤ ε →
      IsBandShift G ε D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T := by
    intro ε hε x hx
    obtain ⟨hmem, i, s, s', h₁, h₂, h₃, h₄, h₅⟩ := hT x hx
    exact ⟨hmem, i, s, s', h₁, h₂, h₃.trans_le hε, h₄, h₅⟩
  refine ⟨T, hmono δ (min_le_left _ _), fun _ _ _ _ S S' hS hS' hcompat n H => ?_⟩
  -- the triple of the finger
  obtain ⟨⟨hXY, h3, M⟩, -⟩ := htri hX hxX hY hxY
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData
    (withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3)
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e => by
    have : c * a = 0 := by linarith [congrArg Prod.fst e]
    exact mul_ne_zero hc0.ne' ha this
  have hv : |c * a| + |(0 : ℝ)| < 1 := by simpa using hca
  have hv' : |-(c * a)| + |(0 : ℝ)| < 1 := by simpa using hca
  obtain ⟨obc, hobc⟩ := Isotopy.exists_system_topCycle
    (D := (withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3).pair 1 2 (by decide))
    (G := G) ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl h)⟩
    hv' hv hne (fun _ => rfl) (fun _ => rfl) (Δ.pairData 1 2 (by decide)) ⟨⟨_, M.mem⟩, mem_univ _⟩
    rfl
  have hθ : HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) obc ⟨_, M.mem⟩ := fun O hO =>
    (hobc _ (Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num)
      (show (1 : Fin 3) ≠ 2 by decide) (M.admissible.pair (by decide))) O hO).imp
        fun J h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  refine hasTwistedGroups_iff_of_triple (Δ := Δ) (i := 0) (j := 1) (l := 2) (hij := by decide)
    (hil := by decide) M.admissible M.joined hθ
    (Or.inr ⟨FarFloer.Signs.hasLoopsIn_bandCurve hG hv' hv,
      FarFloer.Signs.hasLoopsIn_bandCurve hG hv hv'⟩) M.span M.span' hS hS'
    (fun o' o hm => ?_) n H
  exact nonempty_equiv_of_birth hcr hfar hwQ hcK hK₀ hside hW hadY hadX hS' hS hcompat hu
    (hm.hasNearHatMaps ((hc hX hxX hY hxY T (hmono δ₀ (min_le_right _ _))).1 hXY h3 M.admissible Δ))

end FurtherNotions.SuturedTransfer

end
