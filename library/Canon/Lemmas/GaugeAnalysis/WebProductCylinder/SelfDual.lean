/-
Self-dual 2-forms on a product of the line with space.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel

/-!
# Self-dual 2-forms at a point of a product

Where the metric is `dt²` plus a metric `G` of space, the star carries the time components of a
2-form to its space components by the adjugate of `G` and back by `G`, both divided by `√det G`.
So a self-dual form is determined by its time components, and these may be prescribed.  A change
of oriented coordinates of space carries the one relation to the other.

## Main results

* `GaugeAnalysis.WebProductCylinder.starFour_time`, `GaugeAnalysis.WebProductCylinder.starFour_space`:
  the star in components.
* `GaugeAnalysis.WebProductCylinder.selfDual_ext`: a self-dual form has one extension from time.
* `GaugeAnalysis.WebProductCylinder.spaceFromTime_natural`: changes of coordinates keep the relation.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

/-- The space component `(d + 1, d + 2)` of the self-dual form with the time components `e`, in
the metric `G` of space. -/
def spaceFromTime (G : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → End3) (d : Fin 3) : End3 :=
  (Real.sqrt G.det)⁻¹ • ∑ c, G.adjugate d c • e c

/-- The sign of an arrangement of three coordinates of space, behind time. -/
def spaceSign (κ l c : Fin 3) : ℝ := (arrangementSign 0 κ.succ l.succ c.succ : ℝ)

/-- The arrangements that begin with two coordinates of space, against an alternating form. -/
theorem sum_arrangement {b : Fin 4 → Fin 4 → End3} (hb : ∀ μ ν, b ν μ = -b μ ν) (κ l : Fin 3) :
    ∑ r, ∑ σ, (arrangementSign κ.succ l.succ r σ : ℝ) • b r σ =
      (2 : ℝ) • ∑ c, spaceSign κ l c • b 0 c.succ := by
  fin_cases κ <;> fin_cases l <;>
    norm_num [spaceSign, arrangementSign, Fin.sum_univ_four, Fin.sum_univ_three,
      hb (0 : Fin 4) 1, hb (0 : Fin 4) 2, hb (0 : Fin 4) 3, zero_smul_end,
      show Fin.succ (2 : Fin 3) = 3 from rfl] <;>
    module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {g : BifoldMetric B}
  {i : B.Index} {z : Coord 4}
  {G : Matrix (Fin 3) (Fin 3) ℝ} {β : FrameTwoForm B}

/-- An endomorphism equal to its negative is zero. -/
theorem end_eq_zero_of_eq_neg {a : End3} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by rw [two_smul ℝ a]; exact add_eq_zero_iff_eq_neg.2 h
  simpa [smul_smul, smul_zero_end] using congrArg (fun b : End3 => (2⁻¹ : ℝ) • b) h2

/-- A sum of numbers times an endomorphism. -/
theorem sum_smul_end {ι : Type*} (t : Finset ι) (f : ι → ℝ) (a : End3) :
    (∑ k ∈ t, f k) • a = ∑ k ∈ t, f k • a :=
  ContinuousLinearMap.ext fun v => by simp [Finset.sum_smul]

/-- A multiple of a negative endomorphism. -/
theorem smul_neg_end (c : ℝ) (a : End3) : c • -a = -(c • a) :=
  ContinuousLinearMap.ext fun v => by simp

/-- A negative multiple of an endomorphism. -/
theorem neg_smul_end (c : ℝ) (a : End3) : (-c) • a = -(c • a) :=
  ContinuousLinearMap.ext fun v => by simp

/-- An alternating family on the four coordinates is zero when its time components and three
of space are. -/
theorem alternating_eq_zero {b : Fin 4 → Fin 4 → End3} (hb : ∀ μ ν, b ν μ = -b μ ν)
    (ht : ∀ k : Fin 3, b 0 k.succ = 0) (hs : ∀ d : Fin 3, b (d + 1).succ (d + 2).succ = 0)
    (μ ν : Fin 4) : b μ ν = 0 := by
  have hz : ∀ a, b a a = 0 := fun a => end_eq_zero_of_eq_neg (hb a a)
  have h' : ∀ d : Fin 3, b (d + 2).succ (d + 1).succ = 0 := fun d => by
    rw [hb (d + 1).succ, hs, neg_zero]
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact hz 0
    | succ k => exact ht k
  | succ k =>
    cases ν using Fin.cases with
    | zero => rw [hb 0 k.succ, ht, neg_zero]
    | succ l =>
      fin_cases k <;> fin_cases l <;> first
        | exact hz _ | exact hs 0 | exact hs 1 | exact hs 2 | exact h' 0 | exact h' 1 | exact h' 2

/-- The time components of the star. -/
theorem starFour_time (hg : g.gram i z = blockOne G) (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν)
    (μ : Fin 3) : starFour g β i z 0 μ.succ =
      (Real.sqrt G.det)⁻¹ • ∑ d, G μ d • β i z (d + 1).succ (d + 2).succ := by
  simp only [starFour, hg, det_blockOne]
  simp only [Fin.sum_univ_succ (n := 3), blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, Finset.sum_const_zero, det_arrangement, zero_mul, mul_zero, zero_smul_end,
    add_zero, one_mul, zero_add]
  norm_num [arrangementSign, Fin.sum_univ_three, hβ (3 : Fin 4) 2, hβ (1 : Fin 4) 3,
    hβ (2 : Fin 4) 1, smul_add, smul_smul, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, show Fin.succ (2 : Fin 3) = 3 from rfl]
  module

/-- The adjugate of a symmetric matrix by arrangements. -/
theorem sum_spaceSign (hsym : ∀ a b, G a b = G b a) (d c : Fin 3) :
    ∑ κ, ∑ l, G (d + 1) κ * G (d + 2) l * spaceSign κ l c = G.adjugate d c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases d <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    norm_num [spaceSign, arrangementSign, Fin.sum_univ_three, hsym 1 0, hsym 2 0, hsym 2 1,
      show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
      show Fin.succ (2 : Fin 3) = 3 from rfl, Matrix.cons_val_two, Matrix.vecTail,
      Matrix.vecHead] <;>
    ring_nf

/-- The space components of the star. -/
theorem starFour_space (hg : g.gram i z = blockOne G) (hs : G.IsHermitian)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) (d : Fin 3) :
    starFour g β i z (d + 1).succ (d + 2).succ =
      spaceFromTime G (fun c => β i z 0 c.succ) d := by
  have hsym : ∀ a b, G a b = G b a := fun a b => by simpa using congrFun (congrFun hs b) a
  have e : starFour g β i z (d + 1).succ (d + 2).succ = (2 * Real.sqrt G.det)⁻¹ •
      ∑ κ, ∑ l, (G (d + 1) κ * G (d + 2) l) •
        ∑ r, ∑ σ, (arrangementSign κ.succ l.succ r σ : ℝ) • β i z r σ := by
    simp only [starFour, hg, det_blockOne, det_arrangement, Finset.smul_sum, smul_smul]
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero,
      zero_smul_end, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Fin.sum_univ_succ (n := 3)]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, zero_smul_end,
      Finset.sum_const_zero, zero_add]
  simp only [e, sum_arrangement hβ, spaceFromTime, ← sum_spaceSign hsym, Fin.sum_univ_three,
    mul_inv]
  module

/-- The space components made from the time components made from space components are these. -/
theorem spaceFromTime_star (hG : 0 < G.det) (s : Fin 3 → End3) (d : Fin 3) :
    spaceFromTime G (fun μ => (Real.sqrt G.det)⁻¹ • ∑ c, G μ c • s c) d = s d := by
  have h0 : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.2 hG).ne'
  have hi : (Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹ * G.det = 1 := by
    field_simp
    exact (Real.sq_sqrt hG.le).symm
  calc spaceFromTime G (fun μ => (Real.sqrt G.det)⁻¹ • ∑ c, G μ c • s c) d
      = ((Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹) • ∑ c, (G.adjugate * G) d c • s c := by
        simp only [spaceFromTime, Finset.smul_sum, smul_smul, Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, sum_smul_end]
        refine Finset.sum_congr rfl fun μ _ => ?_
        congr 1
        ring
    _ = s d := by
        simp [Matrix.adjugate_mul, Matrix.one_apply, smul_smul, hi, zero_smul_end]

/-- A self-dual alternating form has its space components from its time components. -/
theorem space_of_selfDual (hg : g.gram i z = blockOne G) (hs : G.IsHermitian)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν)
    (hsd : ∀ μ ν, selfDualPart g β i z μ ν = β i z μ ν) (d : Fin 3) :
    β i z (d + 1).succ (d + 2).succ = spaceFromTime G (fun c => β i z 0 c.succ) d := by
  have h := congrArg (fun a : End3 => (2 : ℝ) • a) (hsd (d + 1).succ (d + 2).succ)
  simp only [selfDualPart, smul_smul, starFour_space hg hs hβ] at h
  norm_num at h
  linear_combination (norm := module) -h

/-- The star is alternating. -/
theorem starFour_antisymm (β : FrameTwoForm B) (a b : Fin 4) :
    starFour g β i z b a = -starFour g β i z a b := by
  simp only [starFour]
  refine (congrArg _ ?_).trans (smul_neg_end _ _)
  rw [← Finset.sum_neg_distrib]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ κ l r σ : Fin 4, arrangementSign l κ r σ = -arrangementSign κ l r σ := by decide
  rw [det_arrangement, det_arrangement, e κ l r σ, Int.cast_neg, ← neg_smul_end]
  congr 1
  ring

/-- A form whose space components come from its time components is self-dual. -/
theorem selfDual_of_space (hg : g.gram i z = blockOne G) (hs : G.IsHermitian) (hG : 0 < G.det)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν)
    (hsp : ∀ d : Fin 3,
      β i z (d + 1).succ (d + 2).succ = spaceFromTime G (fun c => β i z 0 c.succ) d)
    (μ ν : Fin 4) : selfDualPart g β i z μ ν = β i z μ ν := by
  have hspace : ∀ d : Fin 3,
      starFour g β i z (d + 1).succ (d + 2).succ = β i z (d + 1).succ (d + 2).succ :=
    fun d => (starFour_space hg hs hβ d).trans (hsp d).symm
  have htime : ∀ k : Fin 3, starFour g β i z 0 k.succ = β i z 0 k.succ := by
    intro k
    have hi : (Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹ * G.det = 1 := by
      have h0 : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.2 hG).ne'
      field_simp
      exact (Real.sq_sqrt hG.le).symm
    rw [starFour_time hg hβ]
    simp only [hsp, spaceFromTime, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc (∑ c, ∑ d, ((Real.sqrt G.det)⁻¹ * (G k d * ((Real.sqrt G.det)⁻¹ * G.adjugate d c))) •
          β i z 0 c.succ)
        = ∑ c, ((Real.sqrt G.det)⁻¹ * (Real.sqrt G.det)⁻¹ * (G * G.adjugate) k c) •
            β i z 0 c.succ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum, sum_smul_end]
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1
          ring
      _ = β i z 0 k.succ := by
          simp [Matrix.mul_adjugate, Matrix.one_apply, hi, mul_ite, ite_smul, zero_smul_end]
  have hanti := fun a b => starFour_antisymm (g := g) (i := i) (z := z) β a b
  suffices starFour g β i z μ ν = β i z μ ν by
    rw [selfDualPart, this, ← two_smul ℝ, smul_smul]
    norm_num
  have z0 : starFour g β i z 0 0 = β i z 0 0 ∧ ∀ k : Fin 3,
      starFour g β i z k.succ k.succ = β i z k.succ k.succ := by
    have zero : ∀ a : End3, a = -a → a = 0 := fun _ => end_eq_zero_of_eq_neg
    exact ⟨(zero _ (hanti 0 0)).trans (zero _ (hβ 0 0)).symm,
      fun k => (zero _ (hanti _ _)).trans (zero _ (hβ _ _)).symm⟩
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact z0.1
    | succ k => exact htime k
  | succ k =>
    cases ν using Fin.cases with
    | zero => rw [hanti 0 k.succ, hβ 0 k.succ, htime]
    | succ l =>
      have h := fun d : Fin 3 => hspace d
      have h' : ∀ d : Fin 3, starFour g β i z (d + 2).succ (d + 1).succ =
          β i z (d + 2).succ (d + 1).succ := fun d => by rw [hanti, hβ (d + 1).succ, h d]
      fin_cases k <;> fin_cases l <;> first
        | exact z0.2 0 | exact z0.2 1 | exact z0.2 2
        | exact h 0 | exact h 1 | exact h 2 | exact h' 0 | exact h' 1 | exact h' 2

/-- Two alternating self-dual forms with the same time components are equal. -/
theorem selfDual_ext {β' : FrameTwoForm B} (hg : g.gram i z = blockOne G) (hs : G.IsHermitian)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) (hβ' : ∀ μ ν, β' i z ν μ = -β' i z μ ν)
    (hsd : ∀ μ ν, selfDualPart g β i z μ ν = β i z μ ν)
    (hsd' : ∀ μ ν, selfDualPart g β' i z μ ν = β' i z μ ν)
    (h : ∀ c : Fin 3, β i z 0 c.succ = β' i z 0 c.succ) (μ ν : Fin 4) :
    β i z μ ν = β' i z μ ν := by
  have hd : ∀ d : Fin 3,
      β i z (d + 1).succ (d + 2).succ = β' i z (d + 1).succ (d + 2).succ := fun d => by
    rw [space_of_selfDual hg hs hβ hsd, space_of_selfDual hg hs hβ' hsd', funext h]
  have hd' : ∀ d : Fin 3,
      β i z (d + 2).succ (d + 1).succ = β' i z (d + 2).succ (d + 1).succ := fun d => by
    rw [hβ (d + 1).succ, hβ' (d + 1).succ, hd]
  have hz : ∀ a : Fin 4, β i z a a = β' i z a a := fun a => by
    have zero : ∀ b : End3, b = -b → b = 0 := fun _ => end_eq_zero_of_eq_neg
    rw [zero _ (hβ a a), zero _ (hβ' a a)]
  cases μ using Fin.cases with
  | zero =>
    cases ν using Fin.cases with
    | zero => exact hz 0
    | succ k => exact h k
  | succ k =>
    cases ν using Fin.cases with
    | zero => rw [hβ 0 k.succ, hβ' 0 k.succ, h]
    | succ l =>
      fin_cases k <;> fin_cases l <;> first
        | exact hz _ | exact hd 0 | exact hd 1 | exact hd 2
        | exact hd' 0 | exact hd' 1 | exact hd' 2

/-- The pull-back of a 2-form of space in components is by the adjugate of the Jacobian. -/
theorem pullback_space (J : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → Fin 3 → End3)
    (hs : ∀ a b, s b a = -s a b) (d : Fin 3) :
    ∑ a, ∑ b, (J a (d + 1) * J b (d + 2)) • s a b =
      ∑ c, J.adjugate d c • s (c + 1) (c + 2) := by
  have zero : ∀ a, s a a = 0 := fun a => end_eq_zero_of_eq_neg (hs a a)
  rw [Matrix.adjugate_fin_three]
  fin_cases d <;>
    simp [Fin.sum_univ_three, zero, hs 0 1, hs 1 2, hs 0 2, smul_zero_end,
      show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl] <;>
    module

/-- A change of oriented coordinates keeps the relation of space components to time components. -/
theorem spaceFromTime_natural {J G' : Matrix (Fin 3) (Fin 3) ℝ} (hJ : 0 < J.det)
    (hG' : 0 < G'.det) (h : Jᵀ * G' * J = G) (e : Fin 3 → End3) (d : Fin 3) :
    ∑ c, J.adjugate d c • spaceFromTime G' e c =
      spaceFromTime G (fun k => ∑ a, J a k • e a) d := by
  have hdet : G.det = J.det ^ 2 * G'.det := by
    rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hroot : Real.sqrt G.det = J.det * Real.sqrt G'.det := by
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ.le]
  have hkey : G.adjugate * Jᵀ = J.det • (J.adjugate * G'.adjugate) := by
    rw [← h, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_adjugate,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one]
  have e1 : ∑ c, J.adjugate d c • spaceFromTime G' e c =
      ∑ a, ((Real.sqrt G'.det)⁻¹ * (J.adjugate * G'.adjugate) d a) • e a := by
    simp only [spaceFromTime, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.mul_sum,
      sum_smul_end]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring
  have e2 : spaceFromTime G (fun k => ∑ a, J a k • e a) d =
      ∑ a, ((Real.sqrt G.det)⁻¹ * (G.adjugate * Jᵀ) d a) • e a := by
    simp only [spaceFromTime, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.mul_sum,
      sum_smul_end, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [e1, e2, hkey, hroot]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [Matrix.smul_apply, smul_eq_mul, mul_inv]
  field_simp

/-- The space components are linear in the time components. -/
theorem spaceFromTime_add_smul (G : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (e e' : Fin 3 → End3)
    (d : Fin 3) : spaceFromTime G (fun c => r • (e c + e' c)) d =
      r • (spaceFromTime G e d + spaceFromTime G e' d) := by
  simp only [spaceFromTime, Fin.sum_univ_three]
  module

/-- The self-dual part of an alternating form is self-dual and alternating. -/
theorem selfDualPart_spec (hg : g.gram i z = blockOne G) (hs : G.IsHermitian) (hG : 0 < G.det)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) :
    (∀ μ ν, selfDualPart g β i z ν μ = -selfDualPart g β i z μ ν) ∧
      ∀ μ ν, selfDualPart g (selfDualPart g β) i z μ ν = selfDualPart g β i z μ ν := by
  have hanti : ∀ μ ν, selfDualPart g β i z ν μ = -selfDualPart g β i z μ ν := fun μ ν => by
    simp only [selfDualPart, hβ μ ν, starFour_antisymm (g := g) (i := i) (z := z) β μ ν]
    module
  refine ⟨hanti, selfDual_of_space hg hs hG hanti fun d => ?_⟩
  simp only [selfDualPart, starFour_time hg hβ, starFour_space hg hs hβ, spaceFromTime_add_smul,
    spaceFromTime_star hG fun d => β i z (d + 1).succ (d + 2).succ]
  rw [add_comm]

end GaugeAnalysis.WebProductCylinder

end
