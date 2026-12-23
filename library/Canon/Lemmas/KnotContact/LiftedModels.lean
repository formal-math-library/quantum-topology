/-
Cylindrical structures lifted from the cotangent bundle of the sphere.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical

/-!
# Models of lifted structures

A covector of the sphere at the unit vector `p` is a point `(q, p)` with `q` normal to `p`, and the
Reeb flow moves `q` along `p`.  The Levi-Civita connection splits the tangent spaces of `T*S²` into
two planes, and `(v, w) ↦ (g w, -v / g)` exchanges them.  This is the structure that
`liftedStructure g` lifts to the contact planes.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {a b : Phase → ℝ} {g : ℝ} {x v : Phase}

/-- The structure given by a matrix, on a contact plane. -/
theorem planarStructure_contact (hx : x.2 ≠ 0) (hv : v ∈ contactSpace x) :
    planarStructure a b x v = (a x • v.1 + (b x * ‖x.2‖⁻¹) • v.2,
      -((‖x.2‖ * ((1 + a x ^ 2) / b x)) • v.1 + a x • v.2)) := by
  obtain ⟨v, w, h1, h2, rfl⟩ := (mem_contactSpace_iff_frameVector hx).1 hv
  rw [planarStructure_frameVector hx _ _ h1 h2]
  have h0 := norm_ne_zero_iff.2 hx
  simp only [frameVector, zero_smul, zero_add, neg_zero, smul_neg, smul_add, smul_smul, mul_assoc,
    inv_mul_cancel₀ h0, mul_one, mul_comm ‖x.2‖ (a x)]

/-- The cylindrical structure whose contact part is the lift of `(v, w) ↦ (g w, -v / g)`. -/
def liftedStructure (g : ℝ) : Phase → Phase →L[ℝ] Phase :=
  planarStructure (fun x => -(level x / g)) fun x => g + level x ^ 2 / g

theorem isCylindrical_liftedStructure (hg : 0 < g) : IsCylindrical (liftedStructure g) := by
  refine isCylindrical_planarStructure (contDiffOn_level.div_const g).neg
    (contDiffOn_const.add ((contDiffOn_level.pow 2).div_const g)) (fun x _ => by positivity)
    (fun x c _ hc => ?_) fun x c _ hc => ?_ <;> simp only [level_scale x hc]

/-- On the contact planes the structure is invariant under the Reeb flow. -/
theorem liftedStructure_reebFlow (hg : 0 < g) (τ : ℝ) (hx : ‖x.2‖ = 1) (hv : v ∈ contactSpace x) :
    liftedStructure g (reebFlow τ x) (reebFlow τ v) = reebFlow τ (liftedStructure g x v) := by
  have h0 : x.2 ≠ 0 := fun h => by simp [h] at hx
  have hl : level (reebFlow τ x) = level x + τ := by
    simp [level, direction, reebFlow, inner_add_left, real_inner_smul_left, hx]
  have hv' : reebFlow τ v ∈ contactSpace (reebFlow τ x) :=
    ⟨by simp [reebFlow, inner_add_right, real_inner_smul_right, hv.1, hv.2], hv.2⟩
  have e (z : ℝ) : (1 + (-(z / g)) ^ 2) / (g + z ^ 2 / g) = g⁻¹ := by
    have : 0 < g ^ 2 + z ^ 2 := by positivity
    field_simp
  rw [liftedStructure, planarStructure_contact h0 hv,
    planarStructure_contact (x := reebFlow τ x) h0 hv', hl, e, e]
  simp only [reebFlow, hx, inv_one, mul_one, one_mul]
  refine Prod.ext ?_ ?_
  · match_scalars <;> field_simp <;> ring
  · match_scalars <;> field_simp
    ring

/-- At the covectors of the sphere it is the structure on `T*S²`. -/
theorem liftedStructure_contact (hx : x.2 ≠ 0) (h : ⟪x.1, x.2⟫ = 0) (hv : v ∈ contactSpace x) :
    liftedStructure g x v = ((g * ‖x.2‖⁻¹) • v.2, -((‖x.2‖ / g) • v.1)) := by
  have hl : level x = 0 := by simp [level, direction, real_inner_smul_right, h]
  rw [liftedStructure, planarStructure_contact hx hv]
  simp [hl, div_eq_mul_inv]

/-- For `g = 1` that is the standard structure of three-space. -/
theorem liftedStructure_one_apply (hx : x.2 ≠ 0) (h : ⟪x.1, x.2⟫ = 0) (v : Phase) :
    liftedStructure 1 x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := by
  have hl : level x = 0 := by simp [level, direction, real_inner_smul_right, h]
  obtain ⟨σ, τ, v, w, hv, hw, rfl⟩ := exists_frameVector_eq hx v
  rw [liftedStructure, planarStructure_frameVector hx _ _ hv hw]
  simp [frameVector, hl, norm_ne_zero_iff.2 hx, add_comm]

end KnotContact

end
