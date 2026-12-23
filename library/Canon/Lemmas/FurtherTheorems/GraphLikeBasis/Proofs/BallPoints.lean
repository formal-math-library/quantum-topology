/-
The graph-like basis of a ball with two or three coloured points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BallBasis
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BallColourings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BallRim
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlatSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SphereNoPoint
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SphereOnePoint
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PushedCurves

/-!
# The graph-like basis of a ball with two or three points

Two coloured points of a sphere fuse into one.  A sphere with one point has no vectors, unless its
colour is zero, and then the lattice is spanned by the empty tangle in the ball.  So two points have
vectors if their colours agree, and parallel strands in the ball span the lattice.  In the same way
three points fuse into two, and they have vectors if their colours are admissible.

## Main results

* `FurtherTheorems.GraphLikeBasis.hasFlatSpan_two`: the lattice for two points.
* `FurtherTheorems.GraphLikeBasis.hasFlatSpan_three`: the lattice for three points.
* `FurtherTheorems.GraphLikeBasis.exists_basis_ball`: the basis.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT WRT.PointStateSpace
open TuraevViro (Admissible)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

open FlatLinks

/-- Points on a wide interval stay on it when other points are left out or have other colours. -/
theorem IsWideInterval.fusedPoints {S : ExtendedSurface} {P : BandedPoints S}
    {γ : ℝ → S.surface.carrier} {n : ℕ} {e : Fin n ↪ Fin P.count} {l l' : Fin n}
    (h : IsWideInterval P (e l) (e l') γ) (j : Fin n) (c : ℕ) :
    IsWideInterval (fusedPoints P e j c) l l' γ :=
  ⟨h.contMDiff, h.mfderiv_ne_zero, h.injOn, h.left, h.right,
    fun _ hi hi' => h.off _ (e.injective.ne hi) (e.injective.ne hi')⟩

section Sphere

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {H : ExtendedBordismB E S} [ConnectedSpace H.toBordismB.carrier]
  {κ : H.toBordismB.carrier → F × ℝ} {γ : ℝ → S.surface.carrier} {p : ℕ} {A : ℂˣ}
  {P : BandedPoints S} (hp : p.Prime) (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  (hS : Surface.IsOfType S.surface.carrier 0 0 0) (hne : emptyVector p A H ≠ 0)
  (hlat : ∀ v ∈ lattice p A (BandedPoints.empty S),
    ∃ c ∈ integralRing p A, v = c • emptyVector p A H)
include hp₅ hA hS hne hlat

/-- Points of colour zero have no strands, so the empty tangle in the ball spans the lattice. -/
theorem hasFlatSpan_of_colour_eq_zero (h0 : ∀ i, P.colour i = 0) : HasFlatSpan p A P H κ := by
  have := hS.connectedSpace
  have hE : ∀ i, (BandedPoints.empty S).colour i = 0 := fun i => i.elim0
  obtain ⟨U, hU⟩ := exists_linearMap_of_colour_eq_zero (by omega) hA h0 hE
  obtain ⟨U', hU'⟩ := exists_linearMap_of_colour_eq_zero (by omega) hA hE h0
  have hT' : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar ∅ :=
    (isTangle_empty_outCollar_iff H _).2 ⟨∅, FramedLink.coe_empty⟩
  have hT : P.IsTangle H.toBordismB.outCollar ∅ := (isTangle_iff_of_colour_eq_zero hE h0).1 hT'
  have hi : IsEmpty (Fin P.strandCount) := by
    rw [show P.strandCount = 0 from Finset.sum_eq_zero fun i _ => h0 i]
    infer_instance
  have hempty := mk_eq_emptyVector (p := p) (A := A) hT' not_nonempty_empty
  refine ⟨∅, ∅, ∅, hT, ⟨⟨0, 0, Fin.elim0, Fin.elim0, 1, ⟨⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => hi.elim i⟩, by simp [bandSet, arcSet], by simp, one_pos, fun j => j.elim0⟩, by simp,
    by simp⟩, by simp, fun h => hne ?_, le_antisymm (Submodule.span_le.2 ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨_, inferInstance, rfl⟩))⟩
  · exact hempty.symm.trans ((hU _).symm.trans (h ▸ map_zero U))
  · rintro _ ⟨W, hW, rfl⟩
    have hW' := (isTangle_iff_of_colour_eq_zero h0 hE).1 W.2.2.2
    obtain ⟨c, hc, h⟩ := hlat _ (connectedLattice_le_lattice inferInstance _ (Submodule.subset_span
      ⟨⟨W.1, W.2.1, W.2.2.1, hW'⟩, hW, rfl⟩))
    refine Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, Eq.trans ?_
      ((congrArg U' h).symm.trans (hU' _))⟩
    rw [map_smul, ← hempty]
    exact congrArg (c • ·) (hU' ⟨⟨E, inferInstance⟩, H, ∅, hT'⟩).symm

variable [T2Space F] (hκ : Continuous κ) (hκ' : Injective κ) {d : ℝ} (hd : 0 < d)
  (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
  (hs : Even (∑ i, P.colour i)) (hP : ∀ i, P.colour i + 2 ≤ p)
  (hP₀ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ)
  (hγ₀ : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ)
include hp hκ hκ' hd hlev hs hP hP₀ hγ₀

/-- **The lattice of a sphere with two points** is spanned by a flat tangle, if their colours agree,
and is zero otherwise. -/
theorem hasFlatSpan_two (h2 : P.count = 2) {i₁ i₂ : Fin P.count} (hγ : IsWideInterval P i₁ i₂ γ) :
    (P.colour i₁ = P.colour i₂ → HasFlatSpan p A P H κ) ∧
      (P.colour i₁ ≠ P.colour i₂ → connectedLattice p A P = ⊥) := by
  obtain ⟨n, e, j, hn, hj, he, hsum⟩ := exists_fusedPoints P hγ.ne
  obtain rfl : n = 1 := by
    have := j.pos
    omega
  have hcol : ∀ c l, (fusedPoints P e j c).colour l = c := fun c l => by
    show update (fun l => P.colour (e l)) j c l = c
    rw [show l = j from Subsingleton.elim (α := Fin 1) l j, update_self]
  have hab : P.colour i₁ + P.colour i₂ = ∑ i, P.colour i := by
    have h := (hsum 0).2
    rw [Finset.sum_eq_zero fun l _ => hcol 0 l] at h
    omega
  have hzero : ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c → c ≠ 0 →
      connectedLattice p A (fusedPoints P e j c) = ⊥ := fun c hc h0 => by
    have := subsingleton_of_count_eq_one hp hp₅ hA hS (P := fusedPoints P e j c) rfl fun l => by
      rw [hcol]
      exact ⟨(Nat.even_add.1 hc.2.2.2.2.2.2.1).1 (hab ▸ hs), h0, hc.2.2.1⟩
    exact Submodule.eq_bot_of_subsingleton
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HasFlatSpan.of_fused hp (by omega) hA hγ hj he (hP _) (hP _) hκ hκ' hP₀ hd hlev hγ₀
      ⟨hP _, hP _, by omega, by omega, by omega, by omega, hab ▸ hs, ?_⟩
      (hasFlatSpan_of_colour_eq_zero hp₅ hA hS hne hlat (hcol 0)) hzero
    have := hP i₁
    omega
  · refine connectedLattice_eq_bot_of_fused hp (by omega) hA hγ hj he (hP _) (hP _) fun c hc =>
      hzero c hc ?_
    rintro rfl
    have := hc.2.2.2
    omega

/-- **The lattice of a sphere with three points** is spanned by a flat tangle, if their colours are
admissible, and is zero otherwise. -/
theorem hasFlatSpan_three (h3 : P.count = 3) {i₁ i₂ i₃ : Fin P.count} (h₁ : i₃ ≠ i₁) (h₂ : i₃ ≠ i₂)
    (hγ : IsWideInterval P i₁ i₂ γ) {γ' : ℝ → S.surface.carrier}
    (hγ' : IsWideInterval P i₁ i₃ γ' ∨ IsWideInterval P i₃ i₁ γ')
    (hγ'₀ : ∀ t ∈ Icc (-1 : ℝ) 1, γ' t ∈ levelZero H κ) :
    (Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) → HasFlatSpan p A P H κ) ∧
      (¬ Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) → connectedLattice p A P = ⊥) := by
  obtain ⟨n, e, j, hn, rfl, he, hsum⟩ := exists_fusedPoints P hγ.ne
  obtain ⟨l, rfl⟩ := (he i₃).2 h₂
  have hlj : l ≠ j := fun h => h₁ (h ▸ rfl)
  have hn2 : n = 2 := by
    have h1 : (l : ℕ) ≠ j := fun h => hlj (Fin.ext h)
    omega
  -- the colours of the two points that are left
  have hj : ∀ c, (fusedPoints P e j c).colour j = c := fun c =>
    update_self j c fun l => P.colour (e l)
  have hl : ∀ c, (fusedPoints P e j c).colour l = P.colour (e l) := fun c =>
    update_of_ne hlj c fun l => P.colour (e l)
  have key : ∀ c, Admissible p (P.colour (e j)) (P.colour i₂) c →
      (c = P.colour (e l) → HasFlatSpan p A (fusedPoints P e j c) H κ) ∧
        (c ≠ P.colour (e l) → connectedLattice p A (fusedPoints P e j c) = ⊥) := fun c hc => by
    have hs' : Even (∑ l, (fusedPoints P e j c).colour l) := by
      have h1 := (hsum c).2
      have h2 := hc.2.2.2.2.2.2.1
      rw [Nat.even_iff] at hs h2 ⊢
      omega
    have hP' : ∀ i, (fusedPoints P e j c).colour i + 2 ≤ p := fun i => by
      rcases (hsum c).1 i with h | ⟨i', h⟩ <;> rw [h]
      exacts [hc.2.2.1, hP i']
    rcases hγ' with hγ' | hγ'
    · have h := hasFlatSpan_two hp hp₅ hA hS hne hlat hκ hκ' hd hlev hs' hP' (fun i => hP₀ (e i))
        hγ'₀ hn2 (hγ'.fusedPoints j c)
      rwa [hj, hl] at h
    · have h := hasFlatSpan_two hp hp₅ hA hS hne hlat hκ hκ' hd hlev hs' hP' (fun i => hP₀ (e i))
        hγ'₀ hn2 (hγ'.fusedPoints j c)
      rw [hj, hl] at h
      exact ⟨fun h' => h.1 h'.symm, fun h' => h.2 h'.symm⟩
  exact ⟨fun h => HasFlatSpan.of_fused hp (by omega) hA hγ rfl he (hP _) (hP _) hκ hκ' hP₀ hd hlev
      hγ₀ h ((key _ h).1 rfl) fun c hc => (key c hc).2,
    fun h => connectedLattice_eq_bot_of_fused hp (by omega) hA hγ rfl he (hP _) (hP _) fun c hc =>
      (key c hc).2 fun h' => h (h' ▸ hc)⟩

end Sphere

/-- **The graph-like basis of a ball with two or three points.** -/
theorem exists_basis_ball (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin 0 → Fin nE)
    (hG : IsGraphLikeTree G loop)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 0))
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsFlatPresentation G o point P H κ) (h2 : 2 ≤ P.count) (h3 : P.count ≤ 3) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  have hu := hasUniqueValues (A := A) (by omega : 3 ≤ p) hA
  -- a collar which is horizontal along the rim
  obtain ⟨H', κ', hκ', ⟨f⟩, hlev, hflat⟩ := hκ.exists_levelCollar (g := 0)
  have hgl : ∀ σ (v : PointStateSpace p A P), IsFlatGraphVector G loop H κ σ v ↔
      IsFlatGraphVector G loop H' κ' σ v := fun σ v => by
    simp only [IsFlatGraphVector, hflat hu]
  simp only [hgl]
  have hH' : Nonempty (H'.toBordismB.carrier ≃ₜ Manifold3.handlebody 0) := hH.map f.trans
  have : ConnectedSpace H'.toBordismB.carrier := by
    obtain ⟨f⟩ := hH'
    have := isConnected_iff_connectedSpace.1 (Manifold3.isConnected_handlebody 0)
    exact f.symm.surjective.connectedSpace f.symm.continuous
  have hc := hκ'.contMDiff.continuous
  obtain ⟨d, hd, hlev⟩ := exists_level_eq_zero_iff hc hlev
  obtain ⟨ρ, hρ, hr, hρc, h0⟩ := hκ'.range_eq
  -- the disc and arcs of its rim
  let i₁ : Fin P.count := ⟨0, by omega⟩
  let i₂ : Fin P.count := ⟨1, by omega⟩
  have h₁₂ : i₁ ≠ i₂ := fun h => zero_ne_one (congrArg Fin.val h)
  obtain ⟨e, -⟩ := hκ'.exists_equiv_pointEnds
  obtain ⟨hF, -⟩ := hG.card_halfEdges ⟨_, (e i₁).2⟩
  obtain ⟨e, J, he, hei, hJ, hsm, hJe, hJρ, φ, hφ⟩ := hκ'.exists_rimCurve hF hρ hr (hρc 0) h0 i₁
  have harc : ∀ {i₁ i₂ i₃ : Fin P.count}, i₁ ≠ i₂ → (∀ i, i = i₁ ∨ i = i₂ ∨ i = i₃) →
      ∃ γ, (IsWideInterval P i₁ i₂ γ ∨ IsWideInterval P i₂ i₁ γ) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H' κ' := fun h h' => by
    obtain ⟨γ, hγ, hγ₀⟩ := hκ'.exists_isWideInterval hρ hr h0 hd hlev he hei hJ hsm hJe hJρ h h'
    exact ⟨γ, hγ, fun t _ => hγ₀ t⟩
  -- the lattice
  obtain ⟨ι, -, ⟨hι, hι', hιo, hιr⟩, -⟩ :=
    exists_innerMap hκ'.contMDiff hκ'.injective hκ'.preserves hρ hr hρc h0
  obtain ⟨hne, hlat⟩ := exists_eq_smul_emptyVector (A := A) hp hp₅ hA hF hH' hι hι' hιo hιr
  have hS := isOfType_of_handlebody H'.toBordismB hH'
  have hP₀ := hκ'.interval_mem_levelZero
  suffices key : (Nonempty (lollipopColourings G loop p point) → HasFlatSpan p A P H' κ') ∧
      (¬ Nonempty (lollipopColourings G loop p point) → connectedLattice p A P = ⊥) by
    refine hκ'.exists_basis_of_flat hu hρ hr h0 hφ hG h2 h3 (fun h => ?_)
      fun h => key.2 (not_nonempty_iff.2 h)
    obtain ⟨C, T, K, hT, hflat, hC, hne, hspan⟩ := key.1 h
    obtain ⟨hKC, hKi, hK⟩ := hflat.image_fst hκ'.injective
    have hKT := hflat.framing.isRelFramingOf
    refine ⟨T, K, hT, hKT, by simpa using hflat.levels, fun x hx => ?_, hne, hspan⟩
    obtain ⟨_, hy, z, hz, rfl⟩ := hC (κ' x).1 (hKC ▸ mem_image_of_mem _ hx)
    rw [← hKC, ← image_connectedComponentIn_of_isCompact (g := fun x => (κ' x).1)
      (isCompact_of_isRelFramingOf hKT) (continuous_fst.comp hc).continuousOn hKi subset_rfl hx]
      at hy
    obtain ⟨w, hw, hwz⟩ := hy
    refine ⟨w, hw, ?_⟩
    have hw0 := (hK.subset (mem_image_of_mem κ' (connectedComponentIn_subset _ _ hw))).2
    rw [hκ'.injective (Prod.ext hwz (Eq.trans hw0 hz.symm) :
      κ' w = κ' (H'.toBordismB.outCollar (halfLineMk 0, z)))]
    exact (H'.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl)
  rcases (by omega : P.count = 2 ∨ P.count = 3) with h | h
  · rw [hκ'.nonempty_colourings_two hG h h₁₂]
    obtain ⟨γ, hγ | hγ, hγ₀⟩ := harc (i₃ := i₁) h₁₂ fun i => by
      have := i.2
      simp only [i₁, i₂, Fin.ext_iff]
      omega
    · exact hasFlatSpan_two hp hp₅ hA hS hne hlat hc hκ'.injective hd hlev hs hP hP₀ hγ₀ h hγ
    · have h := hasFlatSpan_two hp hp₅ hA hS hne hlat hc hκ'.injective hd hlev hs hP hP₀ hγ₀ h hγ
      exact ⟨fun h' => h.1 h'.symm, fun h' => h.2 (Ne.symm h')⟩
  · let i₃ : Fin P.count := ⟨2, by omega⟩
    have h₃₁ : i₃ ≠ i₁ := fun h => two_ne_zero (congrArg Fin.val h)
    have h₃₂ : i₃ ≠ i₂ := fun h => absurd (congrArg Fin.val h) (by simp [i₂, i₃])
    have hall : ∀ i, i = i₁ ∨ i = i₂ ∨ i = i₃ := fun i => by
      have := i.2
      simp only [i₁, i₂, i₃, Fin.ext_iff]
      omega
    rw [hκ'.nonempty_colourings_three hG h h₁₂ h₃₂.symm h₃₁]
    obtain ⟨γ, hγ | hγ, hγ₀⟩ := harc h₁₂ hall
    · obtain ⟨γ', hγ', hγ'₀⟩ := harc (i₃ := i₂) h₃₁.symm fun i => (hall i).imp_right Or.symm
      exact hasFlatSpan_three hp hp₅ hA hS hne hlat hc hκ'.injective hd hlev hs hP hP₀ hγ₀ h h₃₁
        h₃₂ hγ hγ' hγ'₀
    · obtain ⟨γ', hγ', hγ'₀⟩ := harc (i₃ := i₁) h₃₂.symm fun i => by
        rcases hall i with h | h | h <;> simp [h]
      have h := hasFlatSpan_three hp hp₅ hA hS hne hlat hc hκ'.injective hd hlev hs hP hP₀ hγ₀ h h₃₂
        h₃₁ hγ hγ' hγ'₀
      have hadm : Admissible p (P.colour i₁) (P.colour i₂) (P.colour i₃) ↔
          Admissible p (P.colour i₂) (P.colour i₁) (P.colour i₃) :=
        ⟨fun h => (admissible_of_perm h).2.2.2.1, fun h => (admissible_of_perm h).2.2.2.1⟩
      rwa [← hadm] at h

end FurtherTheorems.GraphLikeBasis
