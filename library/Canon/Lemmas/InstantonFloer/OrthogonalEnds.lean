/-
The orthogonal almost complex structure of a cobordism far out on its ends.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Mathlib.Analysis.Matrix.Order

/-!
# The orthogonal almost complex structure of a cobordism on its ends

Far out on the two ends of a cobordism the orthogonal almost complex structure that belongs to an
almost complex structure is that of the vector field of the end, for each almost complex structure.

## Main results

* `SingularInstanton.orthogonalPart_timeTo`: the orthogonal structure of a vector.
* `SingularInstanton.AlmostComplexStructure.orthogonal_incoming`,
  `SingularInstanton.AlmostComplexStructure.orthogonal_outgoing`: the two ends.
-/

open scoped Manifold MatrixOrder Quaternion
open Matrix Metric FurtherProofs.SingularCube

noncomputable section

namespace SingularInstanton

/-- For a metric `dt² + g` there is an orthogonal almost complex structure that induces the
orientation and carries `∂/∂t` to a positive multiple of a given vector of the slice. -/
theorem exists_orthogonal_of_ne_zero {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : (productGram g).PosDef)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) : ∃ J : Matrix (Fin 4) (Fin 4) ℝ, J * J = -1 ∧ IsPositive J ∧
      Jᵀ * productGram g * J = productGram g ∧ ∃ r > 0, ∀ k : Fin 3, J k.succ 0 = r * v k := by
  have hg' : g.PosDef := hg.submatrix (Fin.succ_injective 3)
  obtain ⟨A, hA, rfl⟩ : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det ∧ g = Aᵀ * A := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hg'.posSemidef.nonneg
    replace hB : g = Bᵀ * B := by simpa [star_eq_conjTranspose] using hB
    have h0 : B.det ≠ 0 := fun h => hg'.det_pos.ne' (by rw [hB, det_mul, h, mul_zero])
    rcases h0.lt_or_gt with h | h
    · exact ⟨-B, by simpa [det_neg, Odd.neg_one_pow (show Odd 3 by decide)] using h,
        by simpa using hB⟩
    · exact ⟨B, h, hB⟩
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA.ne'
  have hw : A.mulVec v ≠ 0 := fun h => hv (by
    simpa [mulVec_mulVec, nonsing_inv_mul A hu] using congrArg A⁻¹.mulVec h)
  have hw' : 0 < A.mulVec v ⬝ᵥ A.mulVec v := by
    simpa using dotProduct_star_self_pos_iff.2 hw
  set r := (Real.sqrt (A.mulVec v ⬝ᵥ A.mulVec v))⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hw')
  have hn : r • A.mulVec v ⬝ᵥ r • A.mulVec v = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hr, ← mul_inv,
      Real.mul_self_sqrt hw'.le, inv_mul_cancel₀ hw'.ne']
  refine ⟨frameStructure A (r • A.mulVec v), frameStructure_mul_self hA.ne' hn,
    isPositive_frameStructure hA hn, transpose_mul_frameStructure hA.ne' hn, r, hr0, fun k => ?_⟩
  have h := congrFun (frameStructure_mulVec (A := A) (n := r • A.mulVec v) (Pi.single 0 1)) k.succ
  have h0 : (fun k : Fin 3 => (Pi.single 0 1 : Fin 4 → ℝ) k.succ) = 0 := funext fun k => by
    simp [Fin.succ_ne_zero]
  rw [h0, mulVec_zero, map_zero, add_zero, Pi.single_eq_same, one_smul, cons_val_succ, mulVec_smul,
    mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec, mulVec_single_one] at h
  simpa using h

/-- **The orthogonal structure of a vector** `v` of a slice: it carries `∂/∂t` to a positive
multiple of `v`. -/
theorem orthogonalPart_timeTo {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : (productGram g).PosDef)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) {J : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : J = orthogonalPart (productGram g) (timeTo v)) : J * J = -1 ∧ IsPositive J ∧
      Jᵀ * productGram g * J = productGram g ∧ ∃ r > 0, ∀ k : Fin 3, J k.succ 0 = r * v k := by
  obtain ⟨J', h1, h2, h3, r, hr, h4⟩ := exists_orthogonal_of_ne_zero hg hv
  obtain rfl : J = J' := hJ.trans (orthogonalPart_eq_of_selfDualEnd (inv_pos.2 hr) h1
    (selfDualEnd_timeTo hg h1 h2 h3 hr h4))
  exact ⟨h1, h2, h3, r, hr, h4⟩

namespace AlmostComplexStructure

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData S a₁ a₀)
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} (j : AlmostComplexStructure S J₁ J₀)
  {t : ℝ} {x : ℍ[ℝ]}

/-- **The structure far out on the incoming end** has the square `-1`, and it is that of the vector
field. -/
theorem orthogonal_incoming (ht : t ≤ -1) (hx : ‖x‖ = 1)
    (hK : ∀ i θ, x ≠ toQuaternion (Γ₁.link i θ)) :
    j.orthogonal c.metric t x * j.orthogonal c.metric t x = -1 ∧
      ∀ u : Pair, (applyMatrix (fun y => -(j.orthogonal c.metric t y)ᵀ) u).1 x =
          (complexStructure a₁.metric (unitField a₁.metric J₁.toFun) u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(j.orthogonal c.metric t y)ᵀ) u).2 k x =
          (complexStructure a₁.metric (unitField a₁.metric J₁.toFun) u).2 k x := by
  have hS : (t, x) ∉ S := fun h => by
    obtain ⟨i, θ, e⟩ := (c.mem_iff_of_nonpos t (by linarith) x).1 h
    exact hK i θ e
  have hG := c.isOrbifoldMetricAlong.posDef hx hS
  rw [c.metric_ends.1 t (by linarith) x hx hK] at hG
  obtain ⟨h1, h2, h3, r, hr, h4⟩ := orthogonalPart_timeTo (J := j.orthogonal c.metric t x) hG
    (v := fun k => J₁.toFun k x) (fun h => (J₁.exists_ne_zero x hx).elim fun k hk =>
      hk (congrFun h k)) (by
        rw [orthogonal, orthogonalStructure, c.metric_ends.1 t (by linarith) x hx hK,
          Real.smoothTransition.one_of_one_le (show 1 ≤ 0 - t by linarith),
          Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
        simp)
  exact ⟨h1, applyMatrix_eq_complexStructure hG h1 h2 h3 hr h4⟩

/-- **The structure far out on the outgoing end** has the square `-1`, and it is that of the vector
field. -/
theorem orthogonal_outgoing (ht : 2 ≤ t) (hx : ‖x‖ = 1)
    (hK : ∀ i θ, x ≠ toQuaternion (Γ₀.link i θ)) :
    j.orthogonal c.metric t x * j.orthogonal c.metric t x = -1 ∧
      ∀ u : Pair, (applyMatrix (fun y => -(j.orthogonal c.metric t y)ᵀ) u).1 x =
          (complexStructure a₀.metric (unitField a₀.metric J₀.toFun) u).1 x ∧
        ∀ k, (applyMatrix (fun y => -(j.orthogonal c.metric t y)ᵀ) u).2 k x =
          (complexStructure a₀.metric (unitField a₀.metric J₀.toFun) u).2 k x := by
  have hS : (t, x) ∉ S := fun h => by
    obtain ⟨i, θ, e⟩ := (c.mem_iff_of_one_le t (by linarith) x).1 h
    exact hK i θ e
  have hG := c.isOrbifoldMetricAlong.posDef hx hS
  rw [c.metric_ends.2 t (by linarith) x hx hK] at hG
  obtain ⟨h1, h2, h3, r, hr, h4⟩ := orthogonalPart_timeTo (J := j.orthogonal c.metric t x) hG
    (v := fun k => J₀.toFun k x) (fun h => (J₀.exists_ne_zero x hx).elim fun k hk =>
      hk (congrFun h k)) (by
        rw [orthogonal, orthogonalStructure, c.metric_ends.2 t (by linarith) x hx hK,
          Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
          Real.smoothTransition.zero_of_nonpos (show 0 - t ≤ 0 by linarith)]
        simp)
  exact ⟨h1, applyMatrix_eq_complexStructure hG h1 h2 h3 hr h4⟩

end AlmostComplexStructure

end SingularInstanton
