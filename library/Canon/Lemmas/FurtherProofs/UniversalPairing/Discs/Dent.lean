/-
Pushing the boundary plane of a half space over the unit half ball.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Coordinates

/-!
# A dent in a half space

The half space is embedded in itself onto the complement of the open unit half ball, by a map which
is the identity off a compact set.  A map of this kind on an open subset of a space is extended by
the identity.

## Main definitions and results

* `UniversalPairing.dent`: the embedding, with its properties.
* `UniversalPairing.exists_continuous_extend_id`: the extension.
-/

open Set Function Topology

noncomputable section

namespace UniversalPairing

/-- The root that belongs to the point of the unit half sphere over a point of the plane. -/
private def root (x : EuclideanSpace ℝ (Fin 3)) : ℝ := √(1 - ‖lastTwo x‖ ^ 2)

private theorem root_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ root x := Real.sqrt_nonneg _

private theorem root_le_one (x : EuclideanSpace ℝ (Fin 3)) : root x ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ‖lastTwo x‖])

/-- The half space is pushed off the open unit half ball. -/
def dent (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  ⟨!₂[x.1 0 + root x.1 * max 0 (1 - x.1 0 / 2), x.1 1, x.1 2],
    add_nonneg x.2 (mul_nonneg (root_nonneg _) (le_max_left _ _))⟩

private theorem dent_zero (x : EuclideanHalfSpace 3) :
    (dent x).1 0 = x.1 0 + root x.1 * max 0 (1 - x.1 0 / 2) := rfl

private theorem lastTwo_dent (x : EuclideanHalfSpace 3) : lastTwo (dent x).1 = lastTwo x.1 := rfl

private theorem root_dent (x : EuclideanHalfSpace 3) : root (dent x).1 = root x.1 := rfl

private theorem ext_halfSpace {x y : EuclideanHalfSpace 3} (h0 : x.1 0 = y.1 0)
    (h : lastTwo x.1 = lastTwo y.1) : x = y := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem continuous_dent : Continuous dent := by
  have hv : Continuous (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val
  have hl : Continuous lastTwo := by
    have : lastTwo = fun x => (x 1 : ℂ) + x 2 * Complex.I := funext fun x =>
      Complex.ext (by simp [lastTwo]) (by simp [lastTwo])
    rw [this]
    fun_prop
  have hr : Continuous fun x : EuclideanHalfSpace 3 => root x.1 :=
    (continuous_const.sub ((hl.comp hv).norm.pow 2)).sqrt
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact (by fun_prop : Continuous fun x : EuclideanHalfSpace 3 => x.1 0).add
      (hr.mul (by fun_prop))
  · exact (by fun_prop : Continuous fun x : EuclideanHalfSpace 3 => x.1 1)
  · exact (by fun_prop : Continuous fun x : EuclideanHalfSpace 3 => x.1 2)

theorem dent_injective : Injective dent := by
  intro x y h
  have h1 : lastTwo x.1 = lastTwo y.1 := by rw [← lastTwo_dent, h, lastTwo_dent]
  refine ext_halfSpace ?_ h1
  have h2 : x.1 0 + root x.1 * max 0 (1 - x.1 0 / 2) =
      y.1 0 + root x.1 * max 0 (1 - y.1 0 / 2) := by
    rw [← dent_zero, h, dent_zero, ← root_dent y, ← h, root_dent]
  have h3 := root_nonneg x.1
  have h4 := root_le_one x.1
  rcases max_cases 0 (1 - x.1 0 / 2) with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
    rcases max_cases 0 (1 - y.1 0 / 2) with ⟨h6, h6'⟩ | ⟨h6, h6'⟩ <;> rw [h5, h6] at h2 <;>
      nlinarith

private theorem le_root_sq (x : EuclideanSpace ℝ (Fin 3)) : 1 - ‖lastTwo x‖ ^ 2 ≤ root x ^ 2 := by
  rcases le_total 0 (1 - ‖lastTwo x‖ ^ 2) with h | h
  · rw [root, Real.sq_sqrt h]
  · exact h.trans (sq_nonneg _)

theorem one_le_norm_dent (x : EuclideanHalfSpace 3) : 1 ≤ ‖(dent x).1‖ := by
  have h0 := root_nonneg x.1
  have h1 := root_le_one x.1
  have hx : 0 ≤ x.1 0 := x.2
  have h2 : root x.1 ≤ (dent x).1 0 := by
    rw [dent_zero]
    rcases max_cases 0 (1 - x.1 0 / 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  have h3 := le_root_sq x.1
  rw [← one_le_sq_iff₀ (norm_nonneg _), norm_sq_eq_add, lastTwo_dent]
  nlinarith

/-- Outside the open unit half ball the height is at least the root. -/
private theorem root_le {y : EuclideanHalfSpace 3} (hy : 1 ≤ ‖y.1‖) : root y.1 ≤ y.1 0 := by
  refine Real.sqrt_le_iff.2 ⟨y.2, ?_⟩
  have := (one_le_sq_iff₀ (norm_nonneg _)).2 hy
  rw [norm_sq_eq_add] at this
  linarith

theorem exists_dent_eq {y : EuclideanHalfSpace 3} (hy : 1 ≤ ‖y.1‖) : ∃ x, dent x = y := by
  have h0 := root_nonneg y.1
  have h1 := root_le_one y.1
  have h2 := root_le hy
  rcases le_total 2 (y.1 0) with h | h
  · refine ⟨y, ext_halfSpace ?_ rfl⟩
    rw [dent_zero, max_eq_left (by linarith), mul_zero, add_zero]
  · have hpos : 0 < 1 - root y.1 / 2 := by linarith
    set a := (y.1 0 - root y.1) / (1 - root y.1 / 2) with ha
    have ha' : a * (1 - root y.1 / 2) = y.1 0 - root y.1 := div_mul_cancel₀ _ hpos.ne'
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hpos.le
    have ha2 : a ≤ 2 := by
      rw [ha, div_le_iff₀ hpos]
      linarith
    let x : EuclideanHalfSpace 3 := ⟨!₂[a, y.1 1, y.1 2], ha0⟩
    refine ⟨x, ext_halfSpace ?_ rfl⟩
    have hr : root x.1 = root y.1 := rfl
    have hx : x.1 0 = a := rfl
    rw [dent_zero, hr, hx, max_eq_right (by linarith)]
    linarith

theorem dent_eq_self {x : EuclideanHalfSpace 3} (hx : 3 ≤ ‖x.1‖) : dent x = x := by
  refine ext_halfSpace ?_ rfl
  have h0 : 0 ≤ x.1 0 := x.2
  rw [dent_zero]
  rcases le_total 1 ‖lastTwo x.1‖ with h | h
  · rw [root, Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_mul, add_zero]
  · have h1 := norm_sq_eq_add x.1
    have h2 : 2 ≤ x.1 0 := by
      by_contra hlt
      nlinarith [norm_nonneg (lastTwo x.1)]
    rw [max_eq_left (by linarith), mul_zero, add_zero]

private theorem norm_lastTwo_floor (v : EuclideanSpace ℝ (Fin 2)) :
    ‖lastTwo (floor v).1‖ = ‖v‖ := norm_planeNumber v

theorem dent_floor {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 ≤ ‖v‖) : dent (floor v) = floor v := by
  refine ext_halfSpace ?_ rfl
  rw [dent_zero, root, norm_lastTwo_floor, Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_mul,
    add_zero]

/-- The unit half sphere comes from the boundary plane. -/
theorem exists_dent_floor_eq {y : EuclideanHalfSpace 3} (hy : ‖y.1‖ = 1) :
    ∃ v, dent (floor v) = y := by
  refine ⟨!₂[y.1 1, y.1 2], ext_halfSpace ?_ rfl⟩
  have h := norm_sq_eq_add y.1
  have hr : root (floor !₂[y.1 1, y.1 2]).1 = root y.1 := rfl
  rw [dent_zero, hr, show (floor !₂[y.1 1, y.1 2]).1 0 = 0 from rfl, zero_div, sub_zero,
    max_eq_right zero_le_one, zero_add, mul_one, root,
    show 1 - ‖lastTwo y.1‖ ^ 2 = y.1 0 ^ 2 by rw [hy] at h; linarith]
  exact Real.sqrt_sq y.2

/-- **Extension by the identity.**  A self-map of an open part of a space which is the identity off
a compact set is extended to the space. -/
theorem exists_continuous_extend_id {C X : Type*} [TopologicalSpace C] [TopologicalSpace X]
    [T2Space X] {j : C → X} (hj : IsOpenEmbedding j) {P : C → C} (hP : Continuous P) {N : Set C}
    (hN : IsCompact N) (hPN : ∀ x ∉ N, P x = x) :
    ∃ Q : X → X, Continuous Q ∧ (∀ x, Q (j x) = j (P x)) ∧ ∀ y ∉ range j, Q y = y := by
  classical
  let Q : X → X := fun y => if h : ∃ x, j x = y then j (P h.choose) else y
  have hQ : ∀ x, Q (j x) = j (P x) := fun x => by
    have h : ∃ x', j x' = j x := ⟨x, rfl⟩
    simp only [Q, dif_pos h, hj.injective h.choose_spec]
  have hQ' : ∀ y ∉ range j, Q y = y := fun y hy => dif_neg hy
  refine ⟨Q, continuous_iff_continuousAt.2 fun y => ?_, hQ, hQ'⟩
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    rw [← hj.continuousAt_iff]
    exact (hj.continuous.comp hP).continuousAt.congr (.of_forall fun x => (hQ x).symm)
  · have hy' : y ∈ (j '' N)ᶜ := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
    refine continuousAt_id.congr ?_
    filter_upwards [(hN.image hj.continuous).isClosed.isOpen_compl.mem_nhds hy'] with z hz
    by_cases h : z ∈ range j
    · obtain ⟨x, rfl⟩ := h
      rw [hQ, hPN x fun hx => hz ⟨x, hx, rfl⟩]
      rfl
    · exact (hQ' z h).symm

end UniversalPairing
