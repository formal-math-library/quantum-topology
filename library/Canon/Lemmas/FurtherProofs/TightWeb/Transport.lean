import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spheres, balls and crossings under partial diffeomorphisms

A diffeomorphism between open sets of two 3-manifolds carries level spheres, smooth balls and
crossings along.

## Main results

* `FurtherProofs.TightWeb.isLevelSphere_image`
* `FurtherProofs.TightWeb.boundsSmoothBallIn_image`
* `FurtherProofs.TightWeb.CrossesAt.image`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N']

/-- A chart onto space is made smaller, with the same unit ball. -/
theorem exists_chart_source_subset {Φ : OpenPartialHomeomorph N Space}
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source) (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target)
    (ht : Φ.target = univ) {O : Set N} (hO : IsOpen O) (h : Φ.symm '' closedBall 0 1 ⊆ O) :
    ∃ Ψ : OpenPartialHomeomorph N Space, ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ Ψ.target = univ ∧ Ψ.source ⊆ O ∧
      Ψ.symm '' closedBall 0 1 = Φ.symm '' closedBall 0 1 ∧
      Ψ.symm '' sphere 0 1 = Φ.symm '' sphere 0 1 := by
  have hc : Continuous Φ.symm := continuousOn_univ.1 (ht ▸ Φ.continuousOn_symm)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : Space) 1).exists_thickening_subset_open
    (hO.preimage hc) (image_subset_iff.1 h)
  rw [thickening_closedBall hδ zero_le_one] at hδO
  have hR : 0 < δ + 1 := by linarith
  have hs : 0 < (δ + 1) ^ 2 - 1 := by nlinarith
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = (δ + 1) ^ 2 - 1 :=
    ⟨√((δ + 1) ^ 2 - 1), Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
  let B := OpenPartialHomeomorph.univBall (0 : Space) (δ + 1)
  have hBt : B.target = ball 0 (δ + 1) := OpenPartialHomeomorph.univBall_target _ hR
  let G : OpenPartialHomeomorph Space Space :=
    (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs0.ne')).toOpenPartialHomeomorph.trans B
  have hG : ∀ y, ‖G y‖ ^ 2 * (s ^ 2 + ‖y‖ ^ 2) = (δ + 1) ^ 2 * ‖y‖ ^ 2 := fun y => by
    have e : G y = (δ + 1) • ((√(1 + ‖s⁻¹ • y‖ ^ 2))⁻¹ • s⁻¹ • y) + 0 := by
      change B (s⁻¹ • y) = _
      simp only [B, OpenPartialHomeomorph.univBall, hR, dite_true]
      rfl
    rw [e, add_zero, norm_smul, norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hR.le,
      Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hG1 : ∀ y, s ^ 2 * (1 - ‖y‖ ^ 2) = (1 - ‖G y‖ ^ 2) * (s ^ 2 + ‖y‖ ^ 2) := fun y => by
    linear_combination hG y - hs1 * ‖y‖ ^ 2
  have hpos : ∀ y : Space, 0 < s ^ 2 + ‖y‖ ^ 2 := fun y => by positivity
  have hle : ∀ y, G y ∈ closedBall 0 1 ↔ y ∈ closedBall 0 1 := fun y => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
      ← sq_le_one_iff₀ (norm_nonneg y), ← sub_nonneg, ← mul_nonneg_iff_of_pos_right (hpos y), ← hG1,
      mul_nonneg_iff_of_pos_left (pow_pos hs0 2), sub_nonneg]
  have heq : ∀ y, G y ∈ sphere 0 1 ↔ y ∈ sphere 0 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero, eq_comm, ← sub_eq_zero,
      ← mul_eq_zero_iff_right (hpos y).ne', ← hG1, mul_eq_zero_iff_left (pow_pos hs0 2).ne',
      sub_eq_zero, eq_comm]
  have hGs : G.source = univ := by ext; simp [G, B]
  have hGt : G.target = ball 0 (δ + 1) := by ext; simp [G, hBt]
  have him : ∀ P ⊆ closedBall (0 : Space) 1, (∀ y, G y ∈ P ↔ y ∈ P) → G '' P = P := fun P hP h =>
    (image_subset_iff.2 fun y hy => (h y).2 hy).antisymm fun y hy => by
      have hy' : y ∈ G.target := hGt ▸ closedBall_subset_ball (by linarith) (hP hy)
      exact ⟨G.symm y, (h _).1 (by rwa [G.right_inv hy']), G.right_inv hy'⟩
  have hGc : ContDiff ℝ ∞ G :=
    OpenPartialHomeomorph.contDiff_univBall.comp (f := (s⁻¹ • ·)) (contDiff_const_smul _)
  have hGc' : ContDiffOn ℝ ∞ G.symm (ball 0 (δ + 1)) :=
    (contDiff_const_smul (s⁻¹)⁻¹).comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm
  refine ⟨Φ.trans G.symm, ?_, ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hGc'.contMDiffOn.comp (hΦ.mono fun x hx => hx.1) fun x hx => hGt.subset hx.2
  · exact hΦ'.comp hGc.contMDiff.contMDiffOn fun x _ => ht.superset (mem_univ _)
  · ext; simp [hGs, ht]
  · rw [← Φ.left_inv hx.1]
    exact hδO (hGt.subset hx.2)
  · change (Φ.symm ∘ G) '' _ = _
    rw [image_comp, him _ subset_rfl hle]
  · change (Φ.symm ∘ G) '' _ = _
    rw [image_comp, him _ sphere_subset_closedBall heq]

section Image

variable {e : OpenPartialHomeomorph N N'} (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
  (he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) {Z : Set N}

include he he'

/-- A partial diffeomorphism carries level spheres to level spheres. -/
theorem isLevelSphere_image (hZ : Port.IsLevelSphere Z) (hZe : Z ⊆ e.source) :
    Port.IsLevelSphere (e '' Z) := by
  obtain ⟨⟨h⟩, U, f, hU, hf, hr, hZU⟩ := hZ
  refine ⟨⟨(e.homeomorphOfImageSubsetSource hZe rfl).symm.trans h⟩, e.target ∩ e.symm ⁻¹' U,
    f ∘ e.symm, e.isOpen_inter_preimage_symm hU,
    hf.comp (he'.mono inter_subset_left) fun y hy => hy.2, fun y hy h0 => ?_, ?_⟩
  · exact Port.mfderiv_comp_ne_zero (e := e.symm) he' he hy.1 EventuallyEq.rfl
      ((hf.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp)) (hr _ hy.2 h0)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h' := hZU.subset hx
      rw [← e.left_inv (hZe hx)] at h'
      exact ⟨⟨e.map_source (hZe hx), h'.1⟩, h'.2⟩
    · rintro ⟨hy, h0⟩
      exact ⟨e.symm y, hZU.superset ⟨hy.2, h0⟩, e.right_inv hy.1⟩

/-- A partial diffeomorphism carries smooth balls to smooth balls. -/
theorem boundsSmoothBallIn_image {O : Set N} (hO : O ⊆ e.source) (h : Port.BoundsSmoothBallIn O Z) :
    Port.BoundsSmoothBallIn (e '' O) (e '' Z) := by
  obtain ⟨Φ, h₁, h₂, h₃, rfl, h₅⟩ := h
  obtain ⟨Ψ, k₁, k₂, k₃, k₄, k₅, k₆⟩ := exists_chart_source_subset h₁ h₂ h₃ e.open_source
    (h₅.trans hO)
  refine ⟨e.symm.trans Ψ, k₁.comp (he'.mono fun y hy => hy.1) fun y hy => hy.2,
    he.comp (k₂.mono fun y hy => hy.1) fun y hy => hy.2, ?_, ?_, ?_⟩
  · ext y
    simpa [k₃] using k₄ (Ψ.map_target (k₃.superset (mem_univ y)))
  · change _ = (e ∘ Ψ.symm) '' _
    rw [image_comp, k₆]
  · change (e ∘ Ψ.symm) '' _ ⊆ _
    rw [image_comp, k₅]
    exact image_mono h₅

/-- A partial diffeomorphism carries crossings to crossings. -/
theorem CrossesAt.image {K : Set N} {K' Z' : Set N'} {x : N} (h : CrossesAt K Z x)
    (hx : x ∈ e.source) (hK : ∀ y ∈ e.source, e y ∈ K' ↔ y ∈ K)
    (hZ : ∀ y ∈ e.source, e y ∈ Z' ↔ y ∈ Z) : CrossesAt K' Z' (e x) := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨e.symm.trans φ, ⟨e.map_source hx, ?_⟩, ?_,
    h₃.comp (he'.mono fun y hy => hy.1) fun y hy => hy.2,
    he.comp (h₄.mono fun y hy => hy.1) fun y hy => hy.2, fun y hy => ?_⟩
  · change e.symm (e x) ∈ φ.source
    rwa [e.left_inv hx]
  · change φ (e.symm (e x)) = 0
    rwa [e.left_inv hx]
  · have h := h₅ (e.symm y) hy.2
    rw [← hK _ (e.map_target hy.1), ← hZ _ (e.map_target hy.1), e.right_inv hy.1] at h
    exact h

end Image

end FurtherProofs.TightWeb
