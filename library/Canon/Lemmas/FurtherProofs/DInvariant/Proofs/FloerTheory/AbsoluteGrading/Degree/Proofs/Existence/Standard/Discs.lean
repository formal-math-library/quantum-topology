import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SideWords
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The discs of the standard layout

For `i < n` let `mid n i = 4 (n - i)`.  The unit discs about `-mid n i` and `mid n i` lie on the
real line in the order of a layout, far apart.  The map `glue n i` carries the outside of the first
near its rim to the inside of the second near its rim, upper points to upper points, and is
holomorphic.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.glue n i`: the gluing map, with inverse `unglue n i`.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.IsPlanePoint`: the plane less the
  closed discs, with the rims of the left ones.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.openPlane`, `collar`: the open
  pieces. -/

noncomputable section

open Set Metric

open scoped Topology ContDiff

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

variable {n : ℕ} {i j : Fin n} {v w : ℂ}

/-- The distance from the origin of the centres of the two discs of a circle. -/
def mid (n : ℕ) (i : Fin n) : ℝ := 4 * ((n : ℝ) - (i : ℕ))

/-- It is at least four. -/
theorem four_le_mid (i : Fin n) : 4 ≤ mid n i := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  simp only [mid]
  linarith

/-- It is at most four times their number. -/
theorem mid_le (i : Fin n) : mid n i ≤ 4 * n := by
  have h : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [mid]
  linarith

/-- Later circles have nearer centres. -/
theorem mid_gap (h : i < j) : mid n j + 4 ≤ mid n i := by
  have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
  simp only [mid]
  linarith

/-- Different circles have centres four apart. -/
theorem four_le_abs_sub (h : i ≠ j) : 4 ≤ |mid n i - mid n j| := by
  rcases h.lt_or_gt with h | h <;> have := mid_gap h
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

/-- The map that glues the rim of the left disc to that of the right one. -/
def glue (n : ℕ) (i : Fin n) (v : ℂ) : ℂ := mid n i - (v + mid n i)⁻¹

/-- Its inverse. -/
def unglue (n : ℕ) (i : Fin n) (w : ℂ) : ℂ := -mid n i - (w - mid n i)⁻¹

/-- The two are inverse. -/
theorem glue_unglue (i : Fin n) (w : ℂ) : glue n i (unglue n i w) = w := by
  simp only [glue, unglue]
  rw [show -(mid n i : ℂ) - (w - mid n i)⁻¹ + mid n i = -(w - mid n i)⁻¹ by ring, inv_neg, inv_inv]
  ring

/-- The two are inverse. -/
theorem unglue_glue (i : Fin n) (v : ℂ) : unglue n i (glue n i v) = v := by
  simp only [glue, unglue]
  rw [show (mid n i : ℂ) - (v + mid n i)⁻¹ - mid n i = -(v + mid n i)⁻¹ by ring, inv_neg, inv_inv]
  ring

/-- Gluing inverts the distance from the centre. -/
theorem norm_glue_sub (i : Fin n) (v : ℂ) : ‖glue n i v - mid n i‖ = ‖v + mid n i‖⁻¹ := by
  rw [glue, sub_sub_cancel_left, norm_neg, norm_inv]

/-- So does its inverse. -/
theorem norm_unglue_add (i : Fin n) (w : ℂ) : ‖unglue n i w + mid n i‖ = ‖w - mid n i‖⁻¹ := by
  have h : unglue n i w + mid n i = -(w - mid n i)⁻¹ := by rw [unglue]; ring
  rw [h, norm_neg, norm_inv]

/-- Gluing is analytic off the centre. -/
theorem contDiffAt_glue {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (h : v + mid n i ≠ 0) {m : WithTop ℕ∞} : ContDiffAt 𝕜 m (glue n i) v :=
  contDiffAt_const.sub ((contDiffAt_id.add contDiffAt_const).inv h)

/-- So is its inverse. -/
theorem contDiffAt_unglue {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (h : w - mid n i ≠ 0) {m : WithTop ℕ∞} : ContDiffAt 𝕜 m (unglue n i) w :=
  contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).inv h)

/-- The derivative of gluing. -/
theorem hasDerivAt_glue (h : v + mid n i ≠ 0) :
    HasDerivAt (glue n i) ((v + mid n i) ^ 2)⁻¹ v := by
  refine ((((hasDerivAt_id v).add_const (mid n i : ℂ)).inv h).const_sub (mid n i : ℂ)).congr_deriv ?_
  simp [neg_div]

/-- A point nearer than two to the left centre of a circle is farther from the others. -/
theorem two_lt_of_add (h : ‖v + mid n i‖ < 2) :
    (∀ j, j ≠ i → 2 < ‖v + mid n j‖) ∧ ∀ j, 2 < ‖v - mid n j‖ := by
  refine ⟨fun j hj => ?_, fun j => ?_⟩
  · have h4 := four_le_abs_sub hj.symm
    have e : ‖(v + mid n i) - (v + mid n j)‖ = |mid n i - mid n j| := by
      rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le (v + (mid n i : ℂ)) (v + mid n j)]
  · have e : ‖(v + mid n i) - (v - mid n j)‖ = |mid n i + mid n j| := by
      rw [show (v + mid n i) - (v - mid n j) = ((mid n i + mid n j : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le (v + (mid n i : ℂ)) (v - mid n j), le_abs_self (mid n i + mid n j),
      four_le_mid i, four_le_mid j]

/-- A point nearer than two to the right centre of a circle is farther from the others. -/
theorem two_lt_of_sub (h : ‖v - mid n i‖ < 2) :
    (∀ j, j ≠ i → 2 < ‖v - mid n j‖) ∧ ∀ j, 2 < ‖v + mid n j‖ := by
  have e : ∀ j, ‖-v + mid n j‖ = ‖v - mid n j‖ ∧ ‖-v - mid n j‖ = ‖v + mid n j‖ := fun j =>
    ⟨by rw [← norm_neg]; congr 1; ring, by rw [← norm_neg]; congr 1; ring⟩
  obtain ⟨h1, h2⟩ := two_lt_of_add (v := -v) (i := i) (by rwa [(e i).1])
  exact ⟨fun j hj => by simpa only [(e j).1] using h1 j hj,
    fun j => by simpa only [(e j).2] using h2 j⟩

/-- The plane less the closed discs, with the rims of the left ones. -/
def IsPlanePoint (n : ℕ) (w : ℂ) : Prop := ∀ i : Fin n, 1 ≤ ‖w + mid n i‖ ∧ 1 < ‖w - mid n i‖

/-- The plane less the closed discs. -/
def openPlane (n : ℕ) : Set ℂ := {w | ∀ i : Fin n, 1 < ‖w + mid n i‖ ∧ 1 < ‖w - mid n i‖}

/-- An annulus round the rim of a left disc. -/
def collar (n : ℕ) (i : Fin n) : Set ℂ := {v | 1 / 2 < ‖v + mid n i‖ ∧ ‖v + mid n i‖ < 2}

/-- The plane less the discs is open. -/
theorem isOpen_openPlane : IsOpen (openPlane n) := by
  simp only [openPlane, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [ofPred_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-- The annuli are open. -/
theorem isOpen_collar (i : Fin n) : IsOpen (collar n i) :=
  (isOpen_lt (f := fun _ : ℂ => (1 / 2 : ℝ)) (g := fun v => ‖v + mid n i‖) (by fun_prop)
    (by fun_prop)).inter
      (isOpen_lt (f := fun v : ℂ => ‖v + mid n i‖) (g := fun _ => (2 : ℝ)) (by fun_prop) (by fun_prop))

/-- Its points are plane points. -/
theorem isPlanePoint_of_mem_openPlane (h : w ∈ openPlane n) : IsPlanePoint n w :=
  fun i => ⟨(h i).1.le, (h i).2⟩

/-- The centre of an annulus is off it. -/
theorem add_mid_ne_zero (h : v ∈ collar n i) : v + mid n i ≠ 0 := fun e => by
  have := h.1
  rw [e, norm_zero] at this
  linarith

/-- In an annulus, the points outside the disc. -/
theorem mem_openPlane_of_collar (h : v ∈ collar n i) (h1 : 1 < ‖v + mid n i‖) :
    v ∈ openPlane n := fun j => by
  obtain ⟨ha, hb⟩ := two_lt_of_add h.2
  refine ⟨?_, by linarith [hb j]⟩
  rcases eq_or_ne j i with rfl | hj
  · exact h1
  · linarith [ha j hj]

/-- In an annulus, the points not inside the disc. -/
theorem isPlanePoint_of_collar (h : v ∈ collar n i) (h1 : 1 ≤ ‖v + mid n i‖) :
    IsPlanePoint n v := fun j => by
  obtain ⟨ha, hb⟩ := two_lt_of_add h.2
  refine ⟨?_, by linarith [hb j]⟩
  rcases eq_or_ne j i with rfl | hj
  · exact h1
  · linarith [ha j hj]

/-- A glued point lies near the rim of the right disc. -/
theorem glue_mem (h : v ∈ collar n i) :
    1 / 2 < ‖glue n i v - mid n i‖ ∧ ‖glue n i v - mid n i‖ < 2 := by
  have hp : 0 < ‖v + mid n i‖ := by linarith [h.1]
  rw [norm_glue_sub, inv_eq_one_div, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [h.1, h.2]

/-- In an annulus, the points inside the disc are glued to the open plane. -/
theorem glue_mem_openPlane (h : v ∈ collar n i) (h1 : ‖v + mid n i‖ < 1) :
    glue n i v ∈ openPlane n := fun j => by
  obtain ⟨hb, ha⟩ := two_lt_of_sub (glue_mem h).2
  refine ⟨by linarith [ha j], ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · rw [norm_glue_sub]
    exact one_lt_inv₀ (by linarith [h.1]) |>.2 h1
  · linarith [hb j hj]

/-- The centres of the discs of a layout. -/
def centre (n : ℕ) (q : Fin (n * 2)) : ℂ :=
  if (finProdFinEquiv.symm q).2 = 0 then -(mid n (finProdFinEquiv.symm q).1 : ℂ)
  else mid n (finProdFinEquiv.symm q).1

/-- The centre of a left disc. -/
theorem centre_sideA (i : Fin n) : centre n (sideA i) = -(mid n i : ℂ) := by
  simp [centre, sideA]

/-- The centre of a right disc. -/
theorem centre_sideB (i : Fin n) : centre n (sideB i) = mid n i := by
  simp [centre, sideB]

/-- Every side is a left or a right one. -/
theorem forall_side {P : Fin (n * 2) → Prop} (hA : ∀ i, P (sideA i)) (hB : ∀ i, P (sideB i))
    (q : Fin (n * 2)) : P q := by
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases s
  · exact hA i
  · exact hB i

/-- The open plane is the outside of all discs. -/
theorem openPlane_eq : openPlane n = {w | ∀ q, 1 < ‖w - centre n q‖} := by
  ext w
  refine ⟨fun h => forall_side (fun i => ?_) fun i => ?_, fun h i =>
    ⟨by simpa [centre_sideA] using h (sideA i), by simpa [centre_sideB] using h (sideB i)⟩⟩
  · simpa [centre_sideA] using (h i).1
  · simpa [centre_sideB] using (h i).2

/-- The discs are apart. -/
theorem separated_centre :
    Pairwise fun p q : Fin (n * 2) => (1 : ℝ) + 1 < ‖centre n p - centre n q‖ := by
  intro p q hpq
  revert hpq
  refine forall_side (P := fun p => p ≠ q → (1 : ℝ) + 1 < ‖centre n p - centre n q‖)
    (fun i => forall_side (P := fun q => sideA i ≠ q →
      (1 : ℝ) + 1 < ‖centre n (sideA i) - centre n q‖) (fun j h => ?_) (fun j h => ?_) q)
    (fun i => forall_side (P := fun q => sideB i ≠ q →
      (1 : ℝ) + 1 < ‖centre n (sideB i) - centre n q‖) (fun j h => ?_) (fun j h => ?_) q) p <;>
    simp only [centre_sideA, centre_sideB, sub_neg_eq_add, neg_add_eq_sub] <;>
    have := four_le_mid i <;> have := four_le_mid j
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [four_le_abs_sub (show j ≠ i from fun e => h (by rw [e]))]
  · rw [← neg_add', norm_neg, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    linarith [le_abs_self (mid n i + mid n j)]
  · rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    linarith [le_abs_self (mid n i + mid n j)]
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [four_le_abs_sub (show i ≠ j from fun e => h (by rw [e]))]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
