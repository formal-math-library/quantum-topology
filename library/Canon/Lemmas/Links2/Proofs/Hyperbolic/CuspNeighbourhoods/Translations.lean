/-
The translations that keep the horoballs of embedded cusp neighbourhoods.
-/
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Stabiliser
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ParabolicCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SlopeLengthUnique
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspCover
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Examples

/-!
# Translations in embedded cusp neighbourhoods

Let a compact 3-manifold with boundary tori have a complete hyperbolic structure on its interior,
with embedded neighbourhoods of the cusps given by horoballs, in the sense of
`Canon.IsEmbeddedCuspNeighborhoods`. The elements of the group that keep a horoball are
translations, since a deep part of the horoball lies over a collar of the torus, which is
orientable, and these translations are cocompact.

## Main results

* `Published2.Links.CuspNeighbourhoods.exists_isCompact_cover`: the horoballs and a compact set meet
  every orbit.
* `Published2.Links.CuspNeighbourhoods.exists_eq_frameTranslation`: the elements that keep a
  horoball are translations.
* `Published2.Links.CuspNeighbourhoods.exists_isCompact_translation`: these are cocompact.
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups ComplexConjugate

namespace Published2.Links.CuspNeighbourhoods

open Canon Canon.UpperHalfSpace3

/-- An isometry that keeps the region above a horizontal plane keeps every height and acts on the
horizontal coordinate alone. -/
theorem exists_apply_eq {f : UpperHalfSpace3 → UpperHalfSpace3} (hf : Isometry f) {h : ℝ}
    (hh : 0 < h) (hB : ∀ p, h < (f p).height ↔ h < p.height) :
    ∃ s : ℂ → ℂ, ∀ p, f p = ⟨s p.base, p.height, p.height_pos⟩ := by
  have hplane : ∀ z, (f ⟨z, h, hh⟩).height = h := fun z => by
    refine le_antisymm (not_lt.1 fun hlt => lt_irrefl h ((hB _).1 hlt)) ?_
    let φ : ℝ → ℝ := fun t => (f ⟨z, max t h, lt_max_of_lt_right hh⟩).height
    have hφ : Continuous φ := continuous_height.comp (hf.continuous.comp
      (continuous_mk continuous_const (continuous_id.max continuous_const) _))
    have hz : (f ⟨z, h, hh⟩).height = φ h := by simp [φ]
    rw [hz]
    exact ge_of_tendsto ((hφ.tendsto h).mono_left (nhdsWithin_le_nhds (s := Ioi h)))
      (eventually_nhdsWithin_of_forall fun t (ht : h < t) =>
        ((hB _).2 (lt_max_of_lt_left ht)).le)
  obtain ⟨A, hA | hA⟩ := exists_eq_smul_or_eq_smul_conjugation hf
  · obtain ⟨hc, hd⟩ := upper_of_height_eq hh fun z => (congrArg height (hA _)).symm.trans (hplane z)
    exact ⟨fun z => (A 0 0 * z + A 0 1) * conj (A 1 1), fun p => (hA p).trans
      (UpperHalfSpace3.ext (smul_of_upper hc hd p).2 (smul_of_upper hc hd p).1)⟩
  · have hz : ∀ z, conjugation ⟨conj z, h, hh⟩ = ⟨z, h, hh⟩ := fun z =>
      UpperHalfSpace3.ext (show conj (conj z) = z from Complex.conj_conj z) rfl
    obtain ⟨hc, hd⟩ := upper_of_height_eq hh fun z => by rw [← hz, ← hA, hplane]
    exact ⟨fun z => (A 0 0 * conj z + A 0 1) * conj (A 1 1), fun p => (hA p).trans
      (UpperHalfSpace3.ext (smul_of_upper hc hd _).2 (smul_of_upper hc hd _).1)⟩

variable {ι M : Type*} [TopologicalSpace M] {U : Set M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {e : ι → Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {B : ι → Set UpperHalfSpace3}

/-- The point of a hyperbolic manifold under a point of hyperbolic space. -/
private def under (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (p : UpperHalfSpace3) :
    U :=
  φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p)

/-- Two points lie over the same one exactly when the group carries one to the other. -/
private theorem under_eq_iff {p q : UpperHalfSpace3} :
    under φ p = under φ q ↔ ∃ δ : Γ, δ • q = p :=
  φ.symm.injective.eq_iff.trans (Quotient.eq''.trans MulAction.orbitRel_apply)

/-- Over a closed set without boundary points of a compact manifold all points are near a compact
set, up to the group. -/
private theorem exists_isCompact_lift [CompactSpace M] {C : Set M} (hC : IsClosed C) (hCU : C ⊆ U) :
    ∃ L : Set UpperHalfSpace3, IsCompact L ∧ ∀ p, (under φ p : M) ∈ C → ∃ δ : Γ, δ • p ∈ L := by
  have hK : IsCompact ((↑) ⁻¹' C : Set U) :=
    IsInducing.subtypeVal.isCompact_preimage' hC.isCompact (by rwa [Subtype.range_coe])
  obtain ⟨L, hL, hcov⟩ := exists_isCompact_image_mk (hK.image φ.continuous)
  refine ⟨L, hL, fun p hp => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hcov ⟨_, hp, φ.apply_symm_apply _⟩
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hqp)
  exact ⟨δ, (show δ • p = q from hδ) ▸ hq⟩

variable (h : IsEmbeddedCuspNeighborhoods e φ B)

include h in
/-- The points over the neighbourhood of a torus are those of the translates of its horoball. -/
private theorem under_mem_cuspRegion_iff {i : ι} {p : UpperHalfSpace3} :
    (under φ p : M) ∈ cuspRegion e φ B i ↔ ∃ δ : Γ, δ • p ∈ B i := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨y, ⟨b, hb, hy⟩, hyp⟩)
    · exact absurd (h.eq_manifoldInterior ▸ (under φ p).2)
        (h.iUnion_range.subset (mem_iUnion.2 ⟨i, x, hx⟩))
    · obtain ⟨δ, hδ⟩ := under_eq_iff.1 (show under φ b = under φ p from
        (φ.symm_apply_eq.2 hy).trans (Subtype.ext hyp))
      exact ⟨δ, hδ ▸ hb⟩
  · rintro ⟨δ, hδ⟩
    exact Or.inr ⟨under φ (δ • p), ⟨_, hδ, (φ.apply_symm_apply _).symm⟩,
      congrArg Subtype.val (under_eq_iff.2 ⟨δ, rfl⟩)⟩

include h in
/-- The horoballs and a compact set meet every orbit. -/
theorem exists_isCompact_cover [CompactSpace M] : ∃ L : Set UpperHalfSpace3, IsCompact L ∧
    ∀ p, ∃ δ : Γ, δ • p ∈ L ∨ ∃ i, δ • p ∈ B i := by
  obtain ⟨L, hL, hcov⟩ := exists_isCompact_lift (φ := φ)
    (isOpen_iUnion h.isOpen_cuspRegion).isClosed_compl fun x hx => by
      rw [h.eq_manifoldInterior]
      refine not_not.1 fun hb => hx ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_range.superset hb)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
  refine ⟨L, hL, fun p => ?_⟩
  by_cases hp : (under φ p : M) ∈ ⋃ i, cuspRegion e φ B i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨δ, hδ⟩ := (under_mem_cuspRegion_iff h).1 hi
    exact ⟨δ, Or.inr ⟨i, hδ⟩⟩
  · exact (hcov p hp).imp fun δ => Or.inl

variable {i : ι} {g : SL(2, ℂ)} {r : ℝ}

/-- An element that keeps a horoball keeps the heights in its coordinate and acts on the horizontal
coordinate alone. -/
private theorem exists_inv_smul_eq (hr : 0 < r) (hB : ∀ p, p ∈ B i ↔ r < (g⁻¹ • p).height) {γ : Γ}
    (hγ : (fun p => γ • p) '' B i = B i) :
    ∃ s : ℂ → ℂ, ∀ p : UpperHalfSpace3,
      g⁻¹ • γ • g • p = ⟨s p.base, p.height, p.height_pos⟩ := by
  refine exists_apply_eq (f := fun p => g⁻¹ • γ • g • p)
    ((isometry_smul _ g⁻¹).comp (γ.1.isometry.comp (isometry_smul _ g))) hr fun p => ?_
  rw [← hB, ← hγ]
  refine (MulAction.injective γ).mem_set_image.trans ((hB _).trans ?_)
  rw [inv_smul_smul]

include h in
/-- Deep in the horoball one is near the torus. -/
private theorem exists_forall_under_mem [CompactSpace M] (hr : 0 < r)
    (hB : ∀ p, p ∈ B i ↔ r < (g⁻¹ • p).height) {V : Set M} (hV : IsOpen V)
    (hi : range (e i) ⊆ V) :
    ∃ T, r ≤ T ∧ ∀ p, T < (g⁻¹ • p).height → (under φ p : M) ∈ V := by
  obtain ⟨L, hL, hcov⟩ := exists_isCompact_lift (φ := φ) (C := (V ∪ ⋃ j : {j // j ≠ i},
    cuspRegion e φ B j)ᶜ) (hV.union (isOpen_iUnion fun j => h.isOpen_cuspRegion _)).isClosed_compl
    fun x hx => by
      rw [h.eq_manifoldInterior]
      refine not_not.1 fun hb => hx ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h.iUnion_range.superset hb)
      by_cases hji : j = i
      · exact Or.inl (hi (hji ▸ hj))
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, Or.inl hj⟩)
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (default : UpperHalfSpace3)
  -- the points of one orbit have the same height in the horoball
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ δ : Γ, δ • (default : UpperHalfSpace3) ∈ B i →
      (g⁻¹ • δ • (default : UpperHalfSpace3)).height ≤ τ := by
    by_cases hne : ∃ δ : Γ, δ • (default : UpperHalfSpace3) ∈ B i
    · obtain ⟨δ₀, h₀⟩ := hne
      refine ⟨(g⁻¹ • δ₀ • (default : UpperHalfSpace3)).height, fun δ hδ => ?_⟩
      obtain ⟨s, hs⟩ := exists_inv_smul_eq hr hB (h.eq_of_inter_nonempty i i (δ * δ₀⁻¹)
        ⟨_, ⟨_, h₀, rfl⟩, by simpa only [mul_smul, inv_smul_smul] using hδ⟩).2
      have h1 := congrArg height (hs (g⁻¹ • δ₀ • default))
      rw [smul_inv_smul, mul_smul, inv_smul_smul] at h1
      exact h1.le
    · exact ⟨0, fun δ hδ => absurd ⟨δ, hδ⟩ hne⟩
  refine ⟨Real.exp (max R 0) * max r τ, ?_, fun p hp => ?_⟩
  · exact (le_max_left r τ).trans (le_mul_of_one_le_left (hr.le.trans (le_max_left r τ))
      (Real.one_le_exp (le_max_right R 0)))
  · have hT : Real.exp (max R 0) * r < (g⁻¹ • p).height :=
      (mul_le_mul_of_nonneg_left (le_max_left r τ) (Real.exp_pos _).le).trans_lt hp
    have hpB : p ∈ B i := (hB p).2
      ((le_mul_of_one_le_left hr.le (Real.one_le_exp (le_max_right R 0))).trans_lt hT)
    by_contra hV
    obtain ⟨δ, hδ⟩ := hcov p fun hx => hx.elim hV fun hx => by
      obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 hx
      obtain ⟨δ, hδ⟩ := (under_mem_cuspRegion_iff h).1 hj
      exact hji (h.eq_of_inter_nonempty i j δ ⟨_, ⟨p, hpB, rfl⟩, hδ⟩).1.symm
    have hd : dist (g⁻¹ • δ⁻¹ • (default : UpperHalfSpace3)) (g⁻¹ • p) ≤ max R 0 := by
      have h1 : dist (δ⁻¹ • default) p = dist (default : UpperHalfSpace3) (δ • p) := by
        rw [← δ.1.isometry.dist_eq (δ⁻¹ • default) p]
        exact congrArg (dist · _) (smul_inv_smul δ _)
      rw [dist_smul, h1, dist_comm]
      exact (hR hδ).trans (le_max_left R 0)
    have h1 : max r τ < (g⁻¹ • δ⁻¹ • (default : UpperHalfSpace3)).height := by
      refine lt_of_mul_lt_mul_left (hp.trans_le ((height_le_exp_dist _ _).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hd) (height_pos _).le)))
        (Real.exp_pos (max R 0)).le
    exact ((le_max_right r τ).trans_lt h1).not_ge
      (hτ δ⁻¹ ((hB _).2 ((le_max_left r τ).trans_lt h1)))

/-- Raising all points by a number is an open embedding of the upper half-space. -/
private theorem isOpenEmbedding_raise {T : ℝ} (hT : 0 ≤ T) : IsOpenEmbedding
    fun p : UpperHalfSpace3 => (⟨p.base, p.height + T, add_pos_of_pos_of_nonneg p.height_pos hT⟩ :
      UpperHalfSpace3) := by
  refine IsOpenEmbedding.of_comp _ isOpenEmbedding_toEuclidean ?_
  convert (Homeomorph.addRight (EuclideanSpace.single 2 T)).isOpenEmbedding.comp
    isOpenEmbedding_toEuclidean using 1
  funext p
  ext k
  fin_cases k <;> simp [UpperHalfSpace3.toEuclidean]

include h in
/-- The elements that keep a horoball are translations in its coordinate. -/
theorem exists_eq_frameTranslation [CompactSpace M] (hr : 0 < r)
    (hB : ∀ p, p ∈ B i ↔ r < (g⁻¹ • p).height) {γ : Γ} (hγ : (fun p => γ • p) '' B i = B i) :
    ∃ w, γ.1 = frameTranslation g w := by
  have hM := TopManifold.IsTopologicalManifold.ofOther h.isManifold
  have hb := TopManifold.boundary_eq_other_of_other h.isManifold
  have := h.isManifold.t2Space
  have hpd := h.isUniformizingGroup.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 h.isUniformizingGroup.eq_one_of_smul_eq
  -- the torus has an end of the form torus times line
  obtain ⟨c, hc, hc0, hcb⟩ := Manifold3.exists_collar_of_torus hM (τ := e i)
    (h.isEmbedding.comp (IsEmbedding.sigmaMk (σ := fun _ : ι => Torus) (i := i)))
    (hb ▸ (subset_iUnion (fun i => range (e i)) i).trans h.iUnion_range.subset)
  obtain ⟨E, hE, hEc⟩ := Manifold3.exists_isTorusEnd_of_collar (ι := ((↑) : U → M))
    IsEmbedding.subtypeVal (by rw [Subtype.range_coe, hb, h.eq_manifoldInterior, manifoldBoundary,
      compl_compl]) hc hcb
  obtain ⟨T, hT, hdeep⟩ := exists_forall_under_mem h hr hB hc.isOpen_range
    (range_subset_iff.2 fun x => ⟨_, hc0 x⟩)
  have hT0 : 0 ≤ T := hr.le.trans hT
  let up : UpperHalfSpace3 → UpperHalfSpace3 := fun p =>
    ⟨p.base, p.height + T, add_pos_of_pos_of_nonneg p.height_pos hT0⟩
  -- hyperbolic space covers a part of this end
  have hmem : ∀ p, ∃ x, E x = under φ (g • up p) := fun p => by
    obtain ⟨x, hx⟩ := hdeep (g • up p)
      (by rw [inv_smul_smul]; exact lt_add_of_pos_left T p.height_pos)
    have hx0 : 0 < (x.2 : ℝ) := lt_of_le_of_ne x.2.2.1 fun h0 => by
      have h1 := (hcb x).2 h0.symm
      rw [hx, hb] at h1
      exact h1 (h.eq_manifoldInterior ▸ (under φ (g • up p)).2)
    refine ⟨(x.1, Real.log ((x.2 : ℝ)⁻¹ - 1)), Subtype.ext ?_⟩
    rw [hEc, Manifold3.collarHeight_log hx0]
    exact hx
  choose q hq using hmem
  have hproj : IsLocalHomeomorph fun p => under φ (g • up p) :=
    φ.symm.isLocalHomeomorph.comp
      ((isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
        (E := UpperHalfSpace3)).isCoveringMap.isLocalHomeomorph.comp
        ((Homeomorph.smul g).isLocalHomeomorph.comp
          (isOpenEmbedding_raise hT0).isLocalHomeomorph))
  have hEq : E ∘ q = fun p => under φ (g • up p) := funext hq
  have hql : IsLocalHomeomorph q := IsLocalHomeomorph.of_comp (hEq ▸ hproj)
    hE.isOpenEmbedding.isLocalHomeomorph
    (hE.isOpenEmbedding.isEmbedding.continuous_iff.2 (hEq ▸ hproj.continuous))
  -- so the element preserves orientation
  obtain ⟨s, hs⟩ := exists_inv_smul_eq hr hB hγ
  let f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := (toIsometryEquiv g)⁻¹ * γ.1 * toIsometryEquiv g
  have hf : ∀ p, f p = ⟨s p.base, p.height, p.height_pos⟩ := hs
  obtain ⟨A, hA⟩ := exists_eq_smul_of_isOrientableManifold hql isOrientableManifold_torusLine f
    fun p => hE.isOpenEmbedding.injective (by
      rw [hq, hq, hf]
      exact under_eq_iff.2 ⟨γ, by rw [← inv_smul_eq_iff, hs]⟩)
  obtain ⟨hA0, hd⟩ := upper_of_height_eq one_pos fun z =>
    congrArg height ((hA ⟨z, 1, one_pos⟩).symm.trans (hf _))
  have hfb : ∀ p, (f p).base = A 0 0 * conj (A 1 1) * p.base + A 0 1 * conj (A 1 1) := fun p => by
    rw [hA, (smul_of_upper hA0 hd p).2]
    ring
  -- and has no fixed points, so it is a translation
  have hu : A 0 0 * conj (A 1 1) = 1 := by
    by_contra hne
    set u := A 0 0 * conj (A 1 1)
    set w := A 0 1 * conj (A 1 1)
    have h1 : f ⟨w / (1 - u), 1, one_pos⟩ = ⟨w / (1 - u), 1, one_pos⟩ := by
      refine UpperHalfSpace3.ext ?_ (by rw [hf])
      have : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      rw [hfb]
      field_simp
      ring
    have h2 : γ = 1 := h.isUniformizingGroup.eq_one_of_smul_eq γ _
      (inv_smul_eq_iff.1 (show g⁻¹ • γ • g • _ = _ from h1))
    have h3 : f = 1 := by simp [f, h2]
    have h4 := hfb ⟨0, 1, one_pos⟩
    have h5 := hfb ⟨1, 1, one_pos⟩
    rw [h3] at h4 h5
    refine hne ?_
    simp only [IsometryEquiv.coe_one, id, mul_zero, zero_add, mul_one] at h4 h5
    rw [← h4, add_zero] at h5
    exact h5.symm
  refine ⟨A 0 1 * conj (A 1 1), IsometryEquiv.ext fun p => ?_⟩
  have h1 : f (g⁻¹ • p) = translationMatrix (A 0 1 * conj (A 1 1)) • g⁻¹ • p := by
    refine UpperHalfSpace3.ext ?_ ?_
    · rw [hfb, hu, one_mul, translationMatrix_smul_base]
    · rw [hf, translationMatrix_smul_height]
  rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, ← h1]
  show _ = g • g⁻¹ • γ.1 (g • g⁻¹ • p)
  rw [smul_inv_smul, smul_inv_smul]

include h in
/-- The translations that keep a horoball are cocompact. -/
theorem exists_isCompact_translation [CompactSpace M] (hr : 0 < r)
    (hB : ∀ p, p ∈ B i ↔ r < (g⁻¹ • p).height) :
    ∃ D : Set ℂ, IsCompact D ∧ ∀ z, ∃ w, frameTranslation g w ∈ Γ ∧ z + w ∈ D := by
  obtain ⟨L, hL, hcov⟩ := exists_isCompact_cover h
  have hBi : B i = (fun p => g • p) '' {p | r < p.height} := by
    ext p
    rw [hB]
    exact ⟨fun hp => ⟨_, hp, smul_inv_smul g p⟩, by rintro ⟨q, hq, rfl⟩; rwa [inv_smul_smul]⟩
  -- the points at twice the height of the horosphere are near the compact set
  let a : ℂ → UpperHalfSpace3 := fun z => g • ⟨z, 2 * r, mul_pos two_pos hr⟩
  have ha : ∀ z, ∃ δ : Γ, δ • a z ∈ Metric.cthickening 1 L := fun z => by
    obtain ⟨δ, hδ⟩ := hcov (g • ⟨z, r, hr⟩)
    refine ⟨δ, Metric.mem_cthickening_of_dist_le _ (δ • g • ⟨z, r, hr⟩) 1 L
      (hδ.resolve_right fun ⟨j, hj⟩ => smul_horosphere_notMem h.isHoroball h.eq_of_inter_nonempty
        hr hBi z j δ hj) ?_⟩
    refine (δ.1.isometry.dist_eq _ _).trans_le ?_
    rw [dist_smul]
    exact dist_vertical_le hr (by simp only; linarith)
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hr.le)
  choose δ hδ using ha
  obtain ⟨t, ht, htf, hcov'⟩ := Metric.finite_approx_of_totallyBounded
    (hL.cthickening.totallyBounded.subset (range_subset_iff.2 hδ)) (Real.log 2)
    (Real.log_pos one_lt_two)
  choose! σ hσ using show ∀ y ∈ t, ∃ z, δ z • a z = y from fun y hy => ht hy
  have hc : Continuous fun p : UpperHalfSpace3 => (g⁻¹ • p).base :=
    continuous_base.comp (continuous_const_smul g⁻¹)
  have hD : IsCompact (⋃ y ∈ t, (fun p : UpperHalfSpace3 => (g⁻¹ • p).base) ''
      Metric.closedBall (a (σ y)) (Real.log 2)) :=
    htf.isCompact_biUnion fun y _ => (isCompact_closedBall _ _).image hc
  refine ⟨_, hD, fun z => ?_⟩
  obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.1 (hcov' (mem_range_self z))
  obtain ⟨γ, hd⟩ : ∃ γ : Γ, dist (γ • a z) (a (σ y)) < Real.log 2 := by
    rw [← hσ y hy, Metric.mem_ball] at hyz
    refine ⟨(δ (σ y))⁻¹ * δ z, lt_of_eq_of_lt ?_ hyz⟩
    rw [← (δ (σ y)).1.isometry.dist_eq, mul_smul]
    exact congrArg (dist · _) (smul_inv_smul (δ (σ y)) _)
  have hmem : γ • a z ∈ B i := by
    rw [hB]
    have h1 := height_le_exp_dist (g⁻¹ • γ • a z) (g⁻¹ • a (σ y))
    rw [dist_smul, inv_smul_smul] at h1
    have h2 := Real.exp_lt_exp.2 hd
    rw [Real.exp_log two_pos] at h2
    exact lt_of_mul_lt_mul_left (h1.trans_lt (mul_lt_mul_of_pos_right h2 (height_pos _)))
      two_pos.le
  have haz : a z ∈ B i := (hB _).2 (by
    rw [inv_smul_smul]
    exact lt_mul_of_one_lt_left hr one_lt_two)
  obtain ⟨w, hw⟩ := exists_eq_frameTranslation h hr hB
    (h.eq_of_inter_nonempty i i γ ⟨_, ⟨a z, haz, rfl⟩, hmem⟩).2
  refine ⟨w, hw ▸ γ.2, mem_iUnion₂.2 ⟨y, hy, γ • a z, hd.le, ?_⟩⟩
  have h3 := inv_smul_frameTranslation g w (a z)
  rw [← hw, inv_smul_smul] at h3
  exact (congrArg base h3).trans (translationMatrix_smul_base _ w)

end Published2.Links.CuspNeighbourhoods

end
