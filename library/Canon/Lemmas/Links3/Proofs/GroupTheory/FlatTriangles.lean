/-
Triangles of generators of Coxeter groups.
-/
import Canon.Coxeter.ArtinTypes
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Cells
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Triangle
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteType

/-!
# Coxeter matrices of two-dimensional type

A Coxeter matrix is of two-dimensional type when any three generators span an infinite group. A
proof on Artin groups uses the condition `1 / p + 1 / q + 1 / r ≤ 1` on the finite entries of three
generators instead. The two are equivalent: the Cartan form of three generators with this
inequality takes a value at most zero on the sides of a flat triangle.

## Main results

* `Published3.Links.FlatTriangles.hasFlatTriangles_iff`
-/

open Real

namespace Published3.Links.FlatTriangles

variable {B : Type*} (M : CoxeterMatrix B)

/-- Three generators whose form is not positive on some vector span an infinite subgroup. -/
theorem infinite_of_form_nonpos [Finite B] {s t u : B} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    {x y z : ℝ} (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : x ^ 2 + y ^ 2 + z ^ 2 + M.geometricCartanMatrix s t * (x * y) +
      M.geometricCartanMatrix s u * (x * z) + M.geometricCartanMatrix t u * (y * z) ≤ 0) :
    Infinite (M.toCoxeterSystem.parabolicSubgroup {s, t, u}) := by
  classical
  let := Fintype.ofFinite B
  rw [← not_finite_iff_infinite, M.finite_parabolicSubgroup_iff]
  intro hfin
  let S : ({s, t, u} : Set B) := ⟨s, by simp⟩
  let T : ({s, t, u} : Set B) := ⟨t, by simp⟩
  let U : ({s, t, u} : Set B) := ⟨u, by simp⟩
  have hu : (Finset.univ : Finset ({s, t, u} : Set B)) = {S, T, U} := by
    ext r; obtain ⟨r, hr⟩ := r; simpa [S, T, U] using hr
  have hST : S ∉ ({T, U} : Finset _) := by simp [S, T, U, hst, hsu]
  have hTU : T ≠ U := fun h => htu (congrArg Subtype.val h)
  have hST' : S ≠ T := fun h => hst (congrArg Subtype.val h)
  have hSU : S ≠ U := fun h => hsu (congrArg Subtype.val h)
  let v : ({s, t, u} : Set B) → ℝ := fun r => if r = S then x else if r = T then y else z
  have hS : v S = x := if_pos rfl
  have hT : v T = y := by simp [v, hST'.symm]
  have hU : v U = z := by simp [v, hSU.symm, hTU.symm]
  have hv : v ≠ 0 := fun h0 => by
    have h1 := congrFun h0 S
    have h2 := congrFun h0 T
    have h3 := congrFun h0 U
    rw [hS] at h1; rw [hT] at h2; rw [hU] at h3
    rcases hx with h | h | h <;> exact h (by assumption)
  have hpos := GarsideBaxter.cartanForm_self_pos (M.restrict {s, t, u}) hv
  rw [GarsideBaxter.cartanForm, Matrix.toBilin'_apply] at hpos
  simp only [hu, Finset.sum_insert hST, Finset.sum_pair hTU, hS, hT, hU,
    CoxeterMatrix.geometricCartanMatrix_restrict, CoxeterMatrix.geometricCartanMatrix_self] at hpos
  simp only [S, T, U] at hpos
  rw [M.geometricCartanMatrix_comm t s, M.geometricCartanMatrix_comm u s,
    M.geometricCartanMatrix_comm u t] at hpos h
  nlinarith

/-- The form on the vector of the sides of a flat triangle with larger angles. -/
theorem form_nonpos {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ ≤ π) :
    sin γ ^ 2 + sin β ^ 2 + sin (β + γ) ^ 2 + -2 * cos α * (sin γ * sin β) +
      -2 * cos β * (sin γ * sin (β + γ)) + -2 * cos γ * (sin β * sin (β + γ)) ≤ 0 := by
  have h1 : -cos (β + γ) ≤ cos α := by
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hα (by linarith) (by linarith)
  have h2 : 0 ≤ sin γ * sin β :=
    mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hγ (by linarith))
      (sin_nonneg_of_nonneg_of_le_pi hβ (by linarith))
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have e : sin γ ^ 2 + sin β ^ 2 + sin (β + γ) ^ 2 + 2 * cos (β + γ) * (sin γ * sin β) +
      -2 * cos β * (sin γ * sin (β + γ)) + -2 * cos γ * (sin β * sin (β + γ)) = 0 := by
    rw [sin_add, cos_add]
    have hb := sin_sq_add_cos_sq β
    have hg := sin_sq_add_cos_sq γ
    linear_combination (-(sin γ ^ 2)) * hb - (sin β ^ 2) * hg
  linarith

/-- **Flat triangles.** For finitely many generators the condition on the entries of three
generators in the proof is the official condition that three generators span an infinite group. -/
theorem hasFlatTriangles_iff [Finite B] : M.HasFlatTriangles ↔ M.IsTwoDimensional := by
  refine ⟨fun h T hT => ?_, fun h s t u hst htu hus h1 h2 h3 =>
    h.sum_inv_le_one hst htu hus h1 h2 h3⟩
  obtain ⟨s, t, u, hst, hsu, htu, rfl⟩ := Set.ncard_eq_three.1 hT
  by_cases h1 : M s t = 0
  · refine infinite_of_form_nonpos M hst hsu htu (x := 1) (y := 1) (z := 0) (by simp) ?_
    simp [CoxeterMatrix.geometricCartanMatrix, h1]
    norm_num
  by_cases h2 : M s u = 0
  · refine infinite_of_form_nonpos M hst hsu htu (x := 1) (y := 0) (z := 1) (by simp) ?_
    simp [CoxeterMatrix.geometricCartanMatrix, h2]
    norm_num
  by_cases h3 : M t u = 0
  · refine infinite_of_form_nonpos M hst hsu htu (x := 0) (y := 1) (z := 1) (by simp) ?_
    simp [CoxeterMatrix.geometricCartanMatrix, h3]
    norm_num
  have h2' : M u s ≠ 0 := by rwa [M.symmetric u s]
  have hsum := h s t u hst htu hsu.symm h1 h3 h2'
  rw [M.symmetric u s] at hsum
  have htwo : (2 : ℝ) ≤ M t u := by
    have := M.off_diagonal t u htu
    exact_mod_cast (show 2 ≤ M t u by omega)
  have hγ : 0 < sin (π / M t u) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  refine infinite_of_form_nonpos M hst hsu htu (x := sin (π / M t u)) (y := sin (π / M s u))
    (z := sin (π / M s u + π / M t u)) (Or.inl hγ.ne') ?_
  have := form_nonpos (α := π / M s t) (β := π / M s u) (γ := π / M t u) (by positivity)
    (by positivity) (by positivity) (by
      have := mul_le_mul_of_nonneg_left hsum pi_pos.le
      simp only [div_eq_mul_one_div π]
      linarith)
  simpa [CoxeterMatrix.geometricCartanMatrix, h1, h2, h3] using this

end Published3.Links.FlatTriangles
