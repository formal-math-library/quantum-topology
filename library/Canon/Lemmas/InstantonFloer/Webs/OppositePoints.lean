/-
Four points of the sphere, two of them opposite, joined by six arcs.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere

/-!
# An arc between opposite points

Two opposite points of the sphere and two points on the great circle half way between them are
joined by six arcs, one of them half of a great circle.  The cone on the arcs is the model of a
tetrahedral point of a foam at which two seams form one smooth curve.

## Main statement

* `InstantonWeb.Tetrahedron.isTetrahedralData_bent`: the arcs meet only at common ends.
-/

noncomputable section

namespace InstantonWeb.Tetrahedron

open Set FoamSphere

/-- Two opposite points of the sphere and two orthogonal ones, perpendicular to them. -/
def bentVertex : Fin 4 → Space := ![vec 0 0 1, vec 0 0 (-1), vec 1 0 0, vec 0 1 0]

/-- The middles of the arcs between them: that between the opposite points leads round the back. -/
def bentMiddle (j k : Fin 4) : Space :=
  if bentVertex j + bentVertex k = 0 then vec (-1) 0 0
  else ‖bentVertex j + bentVertex k‖⁻¹ • (bentVertex j + bentVertex k)

/-- The half-planes or quadrants which contain the arcs. -/
def bentSide (j k : Fin 4) : Set Space :=
  {x | (j = 0 ∧ k = 1 ∧ x 1 = 0 ∧ x 0 ≤ 0) ∨ (j = 0 ∧ k = 2 ∧ x 1 = 0 ∧ 0 ≤ x 0 ∧ 0 ≤ x 2) ∨
    (j = 0 ∧ k = 3 ∧ x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2) ∨
    (j = 1 ∧ k = 2 ∧ x 1 = 0 ∧ 0 ≤ x 0 ∧ x 2 ≤ 0) ∨
    (j = 1 ∧ k = 3 ∧ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 2 ≤ 0) ∨ (j = 2 ∧ k = 3 ∧ x 2 = 0 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1)}

/-- Only the first two points are opposite. -/
theorem bentVertex_add_eq_zero {j k : Fin 4} (h : j < k) (h0 : bentVertex j + bentVertex k = 0) :
    j = 0 ∧ k = 1 := by
  have e0 := congrArg (fun y : Space => y 0) h0
  have e1 := congrArg (fun y : Space => y 1) h0
  fin_cases j <;> fin_cases k <;> simp [bentVertex] at e0 e1 h ⊢

/-- Each arc lies in its half-plane or quadrant. -/
theorem arcSector_subset_bentSide {j k : Fin 4} (hjk : j < k) :
    arcSector (bentVertex j) (bentVertex k) (bentMiddle j k) ⊆ bentSide j k := by
  rintro x ⟨s, t, u, hs, ht, hu, rfl⟩
  by_cases h0 : bentVertex j + bentVertex k = 0
  · obtain ⟨rfl, rfl⟩ := bentVertex_add_eq_zero hjk h0
    rw [show bentMiddle 0 1 = vec (-1) 0 0 from if_pos h0]
    exact .inl ⟨rfl, rfl, by simp [bentVertex], by simpa [bentVertex] using hu⟩
  · have hc : 0 ≤ u * ‖bentVertex j + bentVertex k‖⁻¹ := by positivity
    have e : s • bentVertex j + t • bentVertex k + u • bentMiddle j k =
        (s + u * ‖bentVertex j + bentVertex k‖⁻¹) • bentVertex j +
          (t + u * ‖bentVertex j + bentVertex k‖⁻¹) • bentVertex k := by
      rw [bentMiddle, if_neg h0]
      module
    rw [e]
    generalize u * ‖bentVertex j + bentVertex k‖⁻¹ = c at hc
    clear e
    fin_cases j <;> fin_cases k <;> simp [bentVertex, bentSide] at hjk h0 ⊢
    all_goals constructor <;> linarith

/-- Two of the half-planes and quadrants have only an end of their arcs in common on the sphere. -/
theorem mem_of_bentSide {x : Space} (h : ‖x‖ = 1) {j k l m : Fin 4} (hne : (j, k) ≠ (l, m))
    (hx : x ∈ bentSide j k) (hx' : x ∈ bentSide l m) :
    x ∈ ({bentVertex j, bentVertex k} : Set Space) ∩ {bentVertex l, bentVertex m} := by
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simpa using h
  have ext {y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y :=
    PiLp.ext fun i => by fin_cases i <;> assumption
  have e0 (h1 : x 0 = 0) (h2 : x 1 = 0) (h3 : 0 ≤ x 2) : x = bentVertex 0 :=
    ext h1 h2 (by simp [bentVertex]; nlinarith)
  have e1 (h1 : x 0 = 0) (h2 : x 1 = 0) (h3 : x 2 ≤ 0) : x = bentVertex 1 :=
    ext h1 h2 (by simp [bentVertex]; nlinarith)
  have e2 (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : 0 ≤ x 0) : x = bentVertex 2 :=
    ext (by simp [bentVertex]; nlinarith) h1 h2
  have e3 (h1 : x 0 = 0) (h2 : x 2 = 0) (h3 : 0 ≤ x 1) : x = bentVertex 3 :=
    ext h1 (by simp [bentVertex]; nlinarith) h2
  have e4 (h1 : x 0 = 0) (h2 : x 1 = 0) (h3 : x 2 = 0) : False := by simp [h1, h2, h3] at hn
  clear h hn ext
  rcases hx with ⟨rfl, rfl, a1, a2⟩ | ⟨rfl, rfl, a1, a2, a3⟩ | ⟨rfl, rfl, a1, a2, a3⟩ |
    ⟨rfl, rfl, a1, a2, a3⟩ | ⟨rfl, rfl, a1, a2, a3⟩ | ⟨rfl, rfl, a1, a2, a3⟩ <;>
  rcases hx' with ⟨rfl, rfl, b1, b2⟩ | ⟨rfl, rfl, b1, b2, b3⟩ | ⟨rfl, rfl, b1, b2, b3⟩ |
    ⟨rfl, rfl, b1, b2, b3⟩ | ⟨rfl, rfl, b1, b2, b3⟩ | ⟨rfl, rfl, b1, b2, b3⟩ <;>
  first
  | exact absurd rfl hne
  | exact (e4 (by linarith) (by linarith) (by linarith)).elim
  | rw [e0 (by linarith) (by linarith) (by linarith)]; constructor <;> simp
  | rw [e1 (by linarith) (by linarith) (by linarith)]; constructor <;> simp
  | rw [e2 (by linarith) (by linarith) (by linarith)]; constructor <;> simp
  | rw [e3 (by linarith) (by linarith) (by linarith)]; constructor <;> simp

/-- **The six arcs meet only at common ends.** -/
theorem isTetrahedralData_bent : IsTetrahedralData bentVertex bentMiddle := by
  have h1 (i) : ‖bentVertex i‖ = 1 := by
    fin_cases i <;> simp [bentVertex, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨h1, fun i j h => ?_, fun j k hjk => ?_, fun j k l m hjk hlm hne x ⟨hx, hx'⟩ h =>
    mem_of_bentSide h hne (arcSector_subset_bentSide hjk hx) (arcSector_subset_bentSide hlm hx')⟩
  · have e0 := congrArg (fun y : Space => y 0 + 2 * y 1 + 4 * y 2) h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [bentVertex] at e0
  · rw [bentMiddle]
    split_ifs with h0
    · obtain ⟨rfl, rfl⟩ := bentVertex_add_eq_zero hjk h0
      refine ⟨?_, ?_, by simp [h0]⟩ <;>
        simp [bentVertex, EuclideanSpace.norm_eq, Fin.sum_univ_three, PiLp.inner_apply]
    · refine ⟨norm_smul_inv_norm h0, ?_, (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _).symm⟩
      rw [real_inner_smul_right, real_inner_comm, real_inner_add_sub_eq_zero_iff _ _ |>.2
        ((h1 j).trans (h1 k).symm), mul_zero]

end InstantonWeb.Tetrahedron

end
