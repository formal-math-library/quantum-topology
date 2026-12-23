/-
The values of the cone on a singular simplex.
-/
import Canon.Published2.SingularSimplex.Cone

/-!
# Values of cones on singular simplices

Every point of a simplex is of the form `t₀ v₀ + (1 - t₀) x` for a point `x` of the face opposite
the vertex `v₀`, and the cone with apex `b` on `σ` maps it to `t₀ b + (1 - t₀) σ(x)`.
-/

namespace Published2.SingularSimplex

variable {n : ℕ}

/-- Every point of a simplex lies on a segment from the vertex `0` to a point `x` of the opposite
face. -/
theorem exists_eq_mul (t : stdSimplex ℝ (Fin (n + 2))) :
    ∃ x : stdSimplex ℝ (Fin (n + 1)), ∀ i, t i.succ = (1 - t 0) * x i := by
  have h := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq'] at h
  by_cases ht : 1 - t 0 = 0
  · rw [ht, Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le t _] at h
    exact ⟨stdSimplex.vertex 0, fun i => by rw [h i (Finset.mem_univ i), ht, zero_mul]⟩
  · refine ⟨⟨fun i => t i.succ * (1 - t 0)⁻¹, fun i => ?_, ?_⟩, fun i => ?_⟩
    · exact mul_nonneg (stdSimplex.zero_le t _)
        (inv_nonneg.2 (sub_nonneg.2 (stdSimplex.le_one t 0)))
    · rw [← Finset.sum_mul, h, mul_inv_cancel₀ ht]
    · exact (mul_div_cancel₀ (t i.succ) ht).symm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The cone with apex `b` on `σ` maps the point `t₀ v₀ + (1 - t₀) x` to `t₀ b + (1 - t₀) σ(x)`. -/
theorem cone_apply {b : Y} (hb : StarConvex ℝ (b : E) Y) (σ : C(stdSimplex ℝ (Fin (n + 1)), Y))
    (t : stdSimplex ℝ (Fin (n + 2))) (x : stdSimplex ℝ (Fin (n + 1)))
    (h : ∀ i, t i.succ = (1 - t 0) * x i) :
    (cone b hb σ t : E) = t 0 • (b : E) + (1 - t 0) • (σ x : E) := by
  have key {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
      (hf : Topology.IsQuotientMap f) (g : C(A, Y)) (hg) (a : A) (c : B) (hc : f a = c) :
      hf.lift g hg c = g a := by
    rw [← hc, ← ContinuousMap.comp_apply, Topology.IsQuotientMap.lift_comp]
  refine congrArg Subtype.val (key _ _ _
    ((⟨t 0, stdSimplex.zero_le t 0, stdSimplex.le_one t 0⟩, x) : unitInterval × _) t ?_)
  exact stdSimplex.ext (funext (Fin.cases rfl fun i => (h i).symm))

end Published2.SingularSimplex
