/-
Uniform bounds of the one-forms of a bundle over a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Readings

/-!
# Bounds of one-forms

Let the components of a family of one-forms with values in the adjoint bundle be bounded on each
compact set of each chart by multiples of one function of the parameter.  Then the norms of the
one-forms are bounded by a multiple of this function on the whole closed bifold.

## Main result

* `FurtherProofs.Orbifold.Official.exists_norm_toForm_le_mul`: the bounds.
-/

open scoped Manifold Topology Quaternion
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [CompactSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

include ho in
/-- **Uniform bounds of one-forms** which are bounded on the compact sets of the charts. -/
theorem exists_norm_toForm_le_mul (hB : P.IsConnection B) {ι : Type*} {b : ι → FrameOneForm A}
    (hb : ∀ t, P.IsOneForm (b t)) {e : ι → ℝ} (he : ∀ t, 0 ≤ e t)
    (h : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ c, ∀ t, ∀ x ∈ C, ∀ μ, ‖b t i x μ‖ ≤ c * e t) :
    ∃ c, ∀ t p, ‖toForm g hA (b t) p‖ ≤ c * e t := by
  suffices h1 : ∃ c, 0 ≤ c ∧ ∀ t, ∀ p ∈ (univ : Set (Bifold A)), ‖toForm g hA (b t) p‖ ≤ c * e t
    from h1.imp fun c hc t p => hc.2 t p (mem_univ p)
  refine isCompact_univ.induction_on ⟨0, le_rfl, fun t p hp => hp.elim⟩
    (fun s s' hs ⟨c, hc, h1⟩ => ⟨c, hc, fun t p hp => h1 t p (hs hp)⟩)
    (fun s s' ⟨c, hc, h1⟩ ⟨c', hc', h2⟩ => ⟨c + c', add_nonneg hc hc', fun t p hp => ?_⟩)
    fun p _ => ?_
  · rw [add_mul]
    rcases hp with hp | hp
    · exact (h1 t p hp).trans (le_add_of_nonneg_right (mul_nonneg hc' (he t)))
    · exact (h2 t p hp).trans (le_add_of_nonneg_left (mul_nonneg hc (he t)))
  set y : Over A := lift p
  obtain ⟨W, L, hW, hyW, -, hL, hread⟩ := exists_read_toForm g ho hA hB (P := P)
    ((metricFrame g ho hA).cover.mem_source_index y)
  have hm := Over.contMDiffOn_mk y.index
  have hO := hm.continuousOn.isOpen_inter_preimage (A.isOpen_domain _) hW
  obtain ⟨C, hC, hyC, hCO⟩ := exists_compact_subset hO
    ⟨y.coord_mem, mem_preimage.2 (y.mk_coord.symm ▸ hyW)⟩
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn
    (E := (Fin n → End3) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ])
    ((hL.comp (hm.mono inter_subset_left) fun x hx => hx.2).contDiffOn.continuousOn.mono hCO)
  obtain ⟨c, hc⟩ := h y.index C hC fun x hx => (hCO hx).1
  refine ⟨proj '' (Over.mk y.index '' C), mem_nhdsWithin_of_mem_nhds ?_, |D| * |c|,
    mul_nonneg (abs_nonneg D) (abs_nonneg c), ?_⟩
  · have h1 : Over.mk y.index '' C ∈ 𝓝 y := by
      rw [Over.nhds_eq]
      exact image_mem_map (mem_interior_iff_mem_nhds.1 hyC)
    exact (proj_lift (I := 𝓘(ℝ, Coord n)) p) ▸
      (isOpenMap_proj (I := 𝓘(ℝ, Coord n)) (X := Bifold A)).image_mem_nhds h1
  · rintro t _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h1 := hread (b t) (hb t) _ (hCO hx).2
    rw [Over.index_mk, Over.coord_mk (hCO hx).1] at h1
    refine (LinearIsometryEquiv.norm_map _ _).symm.trans_le ((congrArg norm h1).trans_le ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul ((hD x hx).trans (le_abs_self D)) ((pi_norm_le_iff_of_nonneg
      (mul_nonneg (abs_nonneg c) (he t))).2 fun μ => (hc t x hx μ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self c) (he t))) (norm_nonneg _) (abs_nonneg D)

end FurtherProofs.Orbifold.Official
