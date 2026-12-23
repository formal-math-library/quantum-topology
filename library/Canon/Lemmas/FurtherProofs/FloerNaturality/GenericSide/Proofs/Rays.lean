/-
The spines near a minimum.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.SpineOrbits

/-!
# The spines near a minimum

In a linear chart at a minimum the orbits are rays, so finitely many orbits are finitely many rays.

## Main results

* `FurtherProofs.FloerNaturality.eq_smul_of_flow_eq`: the orbits are rays;
* `FurtherProofs.FloerNaturality.exists_finite_rays`: finitely many orbits.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Multiples of a point in a box. -/
theorem smul_mem_coordBox {a c r : ℝ} {y : E3} (hy : y ∈ coordBox a) (hc : |c| * a ≤ r) :
    c • y ∈ coordBox r := fun l => by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hy l) (abs_nonneg c)).trans hc

/-- The radial flow keeps a box in negative time. -/
theorem exp_smul_mem_coordBox {r t : ℝ} {y : E3} (hy : y ∈ coordBox r) (ht : t ≤ 0) :
    exp t • y ∈ coordBox r := smul_mem_coordBox hy (by
  rw [abs_exp]
  exact mul_le_of_le_one_left ((abs_nonneg _).trans (hy 0)) (exp_le_one_iff.2 ht))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {X : M → E3} {φ : ℝ → M → M} {p : M} {e : OpenPartialHomeomorph M E3} {r : ℝ}

/-- In a linear chart at a source the flow is radial. -/
theorem flow_eq_smul (he : IsLinearChart X p 0 e) (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))) (hφ : IsFlowOf φ X) (hr : coordBox r ⊆ e.target)
    {y : E3} {t : ℝ} (hy : y ∈ coordBox r) (hty : exp t • y ∈ coordBox r) :
    φ t (e.symm y) = e.symm (exp t • y) := by
  have h : linFlow 0 t y = exp t • y := by
    ext l
    simp [linFlow, morseSign]
  have h1 := he.flow_eq hφ hX (t := t) hr (e.map_target (hr hy)) (by rwa [e.right_inv (hr hy)])
    (by rwa [e.right_inv (hr hy), h])
  rwa [e.right_inv (hr hy), h] at h1

/-- In a linear chart at a source the points of one orbit lie on one ray. -/
theorem eq_smul_of_flow_eq (he : IsLinearChart X p 0 e) (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))) (hφ : IsFlowOf φ X) (hr : coordBox r ⊆ e.target)
    {y z : E3} {t : ℝ} (hy : y ∈ coordBox r) (hz : z ∈ coordBox r)
    (h : φ t (e.symm z) = e.symm y) : y = exp t • z := by
  rcases le_total 0 t with ht | ht
  · have h1 := exp_smul_mem_coordBox hy (neg_nonpos.2 ht)
    have h2 := flow_eq_smul he hX hφ hr hy h1
    rw [← h, hφ.neg_apply] at h2
    rw [e.symm.injOn (hr hz) (hr h1) h2, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  · have h1 := exp_smul_mem_coordBox hz ht
    exact e.symm.injOn (hr hy) (hr h1) (h.symm.trans (flow_eq_smul he hX hφ hr hz h1))

/-- **In a linear chart at a source finitely many orbits are finitely many rays.** -/
theorem exists_finite_rays (he : IsLinearChart X p 0 e) (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))) (hφ : IsFlowOf φ X) (hr : coordBox r ⊆ e.target)
    {S F : Set M} (hF : F.Finite) (hSF : ∀ x ∈ S, ∃ a ∈ F, ∃ t, φ t a = x)
    (hS : ∀ x ∈ S, ∀ t, φ t x ∈ S) :
    ∃ D : Set E3, D.Finite ∧ (∀ u ∈ D, u ≠ 0 ∧ u ∈ coordBox (r / 4) ∧
      ∀ c ∈ Ioc (0 : ℝ) 2, e.symm (c • u) ∈ S) ∧
      ∀ y ∈ coordBox r, y ≠ 0 → e.symm y ∈ S → ∃ u ∈ D, ∃ c > (0 : ℝ), y = c • u := by
  choose! g hg using fun (a : M)
    (h : ∃ y ∈ coordBox r, y ≠ 0 ∧ e.symm y ∈ S ∧ ∃ t, φ t a = e.symm y) => h
  refine ⟨(fun a => (4⁻¹ : ℝ) • g a) ''
    {a ∈ F | ∃ y ∈ coordBox r, y ≠ 0 ∧ e.symm y ∈ S ∧ ∃ t, φ t a = e.symm y},
    (hF.subset fun a ha => ha.1).image _, ?_, fun y hy hy0 hyS => ?_⟩
  · rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := hg a ha
    refine ⟨smul_ne_zero (by norm_num) h2, smul_mem_coordBox h1 (by
      rw [abs_of_pos (by norm_num)]
      linarith), fun c hc => ?_⟩
    have hc0 : 0 < c * 4⁻¹ := by linarith [hc.1]
    have h4 := exp_smul_mem_coordBox h1 (t := log (c * 4⁻¹))
      (log_nonpos hc0.le (by linarith [hc.2]))
    have h5 := flow_eq_smul he hX hφ hr h1 h4
    rw [exp_log hc0] at h5
    rw [smul_smul, ← h5]
    exact hS _ h3 _
  · obtain ⟨a, ha, t, hat⟩ := hSF _ hyS
    obtain ⟨h1, h2, h3, s, has⟩ := hg a ⟨y, hy, hy0, hyS, t, hat⟩
    refine ⟨_, ⟨a, ⟨ha, y, hy, hy0, hyS, t, hat⟩, rfl⟩, 4 * exp (t - s), by positivity, ?_⟩
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (by norm_num), one_mul]
    refine eq_smul_of_flow_eq he hX hφ hr hy h1 ?_
    rw [← has, ← hφ.map_add, sub_add_cancel, hat]

end FurtherProofs.FloerNaturality

end
