/-
Homogeneous polynomials in a vector with coefficients depending smoothly on a parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Polynomial symbols

A polynomial symbol of degree `d` on an open set `U` of parameters is a map
`(y, z) ↦ h y z` that is a homogeneous polynomial of degree `d` in `z`, with coefficients in a
normed space that depend smoothly on `y ∈ U`.  They are the numerators of the homogeneous symbols
in the expansion of the inverse of an elliptic operator at the diagonal.

## Main definitions

* `Gauge.Symbol.IsPolySymbol U d h`: `h` is a polynomial symbol of degree `d` on `U`.

## Main results

* `Gauge.Symbol.IsPolySymbol.fderiv_apply_self`: Euler's identity.
* `Gauge.Symbol.IsPolySymbol.deriv_snd`, `Gauge.Symbol.IsPolySymbol.deriv_fst`: the derivatives
  in both variables are polynomial symbols.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The map `h` is, for `y ∈ U`, a homogeneous polynomial of degree `d` in `z` with coefficients
that are smooth on `U`. -/
inductive IsPolySymbol (U : Set Y) : ℕ → (Y → EuclideanSpace ℝ (Fin n) → W) → Prop
  /-- The zero map has every degree. -/
  | zero (d : ℕ) : IsPolySymbol U d (fun _ _ => 0)
  /-- A smooth coefficient has degree zero. -/
  | const {c : Y → W} (hc : ContDiffOn ℝ ∞ c U) : IsPolySymbol U 0 (fun y _ => c y)
  /-- A coordinate raises the degree by one. -/
  | coord {d : ℕ} {h : Y → EuclideanSpace ℝ (Fin n) → W} (i : Fin n) (hh : IsPolySymbol U d h) :
      IsPolySymbol U (d + 1) (fun y z => z i • h y z)
  /-- Sums keep the degree. -/
  | add {d : ℕ} {h h' : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h)
      (hh' : IsPolySymbol U d h') : IsPolySymbol U d (fun y z => h y z + h' y z)
  /-- Only the values over `U` matter. -/
  | congr {d : ℕ} {h h' : Y → EuclideanSpace ℝ (Fin n) → W} (hh : IsPolySymbol U d h)
      (he : ∀ y ∈ U, ∀ z, h y z = h' y z) : IsPolySymbol U d h'

/-- The derivative of a coordinate times a map. -/
theorem fderiv_coord_smul (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → W}
    {z : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f z) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w => w i • f w) z v = z i • fderiv ℝ f z v + v i • f z := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w i • f w) _ z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul hf.hasFDerivAt
  rw [h.fderiv]
  simp

namespace IsPolySymbol

variable {U : Set Y} {d : ℕ} {h h' : Y → EuclideanSpace ℝ (Fin n) → W}

/-- A polynomial symbol is smooth in both variables. -/
theorem contDiffOn (hh : IsPolySymbol U d h) :
    ContDiffOn ℝ ∞ (fun p : Y × EuclideanSpace ℝ (Fin n) => h p.1 p.2) (U ×ˢ univ) := by
  induction hh with
  | zero d => exact contDiffOn_const
  | const hc => exact hc.comp contDiff_fst.contDiffOn fun p hp => hp.1
  | coord i _ ih =>
    exact ((EuclideanSpace.proj i).contDiff.comp contDiff_snd).contDiffOn.smul ih
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr fun p hp => (he p.1 hp.1 p.2).symm

/-- A polynomial symbol is smooth in the vector variable. -/
theorem contDiff_snd' (hh : IsPolySymbol U d h) {y : Y} (hy : y ∈ U) : ContDiff ℝ ∞ (h y) :=
  contDiffOn_univ.1 <| hh.contDiffOn.comp
    (contDiff_prodMk_right y).contDiffOn fun z _ => ⟨hy, mem_univ z⟩

/-- A polynomial symbol is differentiable in the vector variable. -/
theorem differentiableAt_snd (hh : IsPolySymbol U d h) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (h y) z :=
  ((hh.contDiff_snd' hy).differentiable (by simp)).differentiableAt

/-- A polynomial symbol is differentiable in the parameter. -/
theorem differentiableAt_fst (hh : IsPolySymbol U d h) (hU : IsOpen U) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : DifferentiableAt ℝ (fun y => h y z) y :=
  ((hh.contDiffOn.comp (contDiff_prodMk_left z).contDiffOn fun x hx => ⟨hx, mem_univ z⟩)
    |>.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

/-- A polynomial symbol is homogeneous. -/
theorem map_smul (hh : IsPolySymbol U d h) {y : Y} (hy : y ∈ U) (r : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : h y (r • z) = r ^ d • h y z := by
  induction hh with
  | zero d => simp
  | const hc => simp
  | @coord d h i _ ih =>
    show (r • z) i • h y (r • z) = r ^ (d + 1) • (z i • h y z)
    rw [ih, PiLp.smul_apply, smul_eq_mul, smul_smul, smul_smul]
    ring_nf
  | add _ _ ih ih' => simp only [ih, ih', smul_add]
  | congr _ he ih => rw [← he y hy, ← he y hy, ih]

/-- A symbol of degree zero does not depend on the vector. -/
theorem apply_eq_apply_zero (hh : IsPolySymbol U 0 h) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : h y z = h y 0 := by
  have := hh.map_smul hy 0 z
  simpa using this.symm

/-- A smooth family of linear maps keeps polynomial symbols. -/
theorem mapL {A : Y → W →L[ℝ] W'} (hA : ContDiffOn ℝ ∞ A U) (hh : IsPolySymbol U d h) :
    IsPolySymbol U d (fun y z => A y (h y z)) := by
  induction hh with
  | zero d => exact (IsPolySymbol.zero d).congr fun y _ z => by simp
  | const hc => exact .const (hA.clm_apply hc)
  | coord i _ ih => exact (ih.coord i).congr fun y _ z => by simp
  | add _ _ ih ih' => exact (ih.add ih').congr fun y _ z => by simp
  | congr _ he ih => exact ih.congr fun y hy z => by simp [he y hy z]

/-- A smooth coefficient keeps the degree. -/
theorem smul {a : Y → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hh : IsPolySymbol U d h) :
    IsPolySymbol U d (fun y z => a y • h y z) :=
  (hh.mapL (A := fun y => a y • ContinuousLinearMap.id ℝ W) (ha.smul contDiffOn_const)).congr
    fun y _ z => by simp

/-- The negative of a polynomial symbol. -/
theorem neg (hh : IsPolySymbol U d h) : IsPolySymbol U d (fun y z => -h y z) :=
  (hh.smul (contDiffOn_const (c := (-1 : ℝ)))).congr fun y _ z => by simp

/-- A finite sum of polynomial symbols of one degree. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Y → EuclideanSpace ℝ (Fin n) → W}
    (hF : ∀ i ∈ s, IsPolySymbol U d (F i)) :
    IsPolySymbol U d (fun y z => ∑ i ∈ s, F i y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (IsPolySymbol.zero d).congr fun y _ z => by simp
  | insert a t ha ih =>
    exact ((hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).congr fun y _ z => by
        simp [Finset.sum_insert ha]

/-- A linear functional of the vector with smooth coefficients raises the degree by one. -/
theorem linear_smul {a : Fin n → Y → ℝ} (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hh : IsPolySymbol U d h) :
    IsPolySymbol U (d + 1) (fun y z => (∑ i, a i y * z i) • h y z) :=
  (IsPolySymbol.sum Finset.univ fun i _ => ((hh.coord i).smul (ha i))).congr
    fun y _ z => by simp [Finset.sum_smul, smul_smul]

/-- A quadratic form of the vector with smooth coefficients raises the degree by two. -/
theorem quadratic_smul {a : Fin n → Fin n → Y → ℝ} (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hh : IsPolySymbol U d h) :
    IsPolySymbol U (d + 2) (fun y z => (∑ i, ∑ j, a i j y * z i * z j) • h y z) :=
  (IsPolySymbol.sum Finset.univ fun i _ => ((hh.linear_smul (ha i)).coord i)).congr
    fun y _ z => by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf

/-- **Euler's identity** for a polynomial symbol. -/
theorem fderiv_apply_self (hh : IsPolySymbol U d h) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (h y) z z = (d : ℝ) • h y z := by
  induction hh generalizing z with
  | zero d => simp
  | const hc => simp
  | @coord d h i hh ih =>
    show fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) => w i • h y w) z z =
      ((d + 1 : ℕ) : ℝ) • (z i • h y z)
    rw [fderiv_coord_smul i (hh.differentiableAt_snd hy z), ih z, smul_smul, smul_smul,
      ← add_smul]
    push_cast
    ring_nf
  | @add d h h' hh hh' ih ih' =>
    rw [fderiv_fun_add (hh.differentiableAt_snd hy z) (hh'.differentiableAt_snd hy z)]
    simp [ih, ih']
  | @congr d h h' hh he ih =>
    rw [← he y hy z, ← ih z, show h' y = h y from funext fun w => (he y hy w).symm]

/-- The derivative in the vector vanishes in degree zero. -/
theorem fderiv_snd_eq_zero (hh : IsPolySymbol U 0 h) {y : Y} (hy : y ∈ U)
    (z : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (h y) z = 0 := by
  rw [show h y = fun _ => h y 0 from funext fun w => hh.apply_eq_apply_zero hy w]
  simp

/-- The derivative in the vector lowers the degree by one. -/
theorem deriv_snd (hh : IsPolySymbol U d h) (v : EuclideanSpace ℝ (Fin n)) :
    IsPolySymbol U (d - 1) (fun y z => fderiv ℝ (h y) z v) := by
  induction hh with
  | zero d => exact (IsPolySymbol.zero _).congr fun y _ z => by simp
  | const hc => exact (IsPolySymbol.zero _).congr fun y _ z => by simp
  | @coord d h i hh ih =>
    rw [Nat.add_sub_cancel]
    have key : ∀ y ∈ U, ∀ z, fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) => w i • h y w) z v =
        z i • fderiv ℝ (h y) z v + v i • h y z := fun y hy z => by
      exact fderiv_coord_smul i (hh.differentiableAt_snd hy z) v
    cases d with
    | zero =>
      exact (hh.smul (contDiffOn_const (c := v i))).congr fun y hy z => by
        rw [key y hy z, hh.fderiv_snd_eq_zero hy]
        simp
    | succ e =>
      exact ((ih.coord i).add (hh.smul (contDiffOn_const (c := v i)))).congr fun y hy z =>
        (key y hy z).symm
  | @add d h h' hh hh' ih ih' =>
    exact (ih.add ih').congr fun y hy z => by
      rw [fderiv_fun_add (hh.differentiableAt_snd hy z) (hh'.differentiableAt_snd hy z)]
      rfl
  | @congr d h h' _ he ih =>
    exact ih.congr fun y hy z => by rw [show h' y = h y from funext fun w => (he y hy w).symm]

/-- The derivative in the parameter keeps the degree. -/
theorem deriv_fst (hU : IsOpen U) (hh : IsPolySymbol U d h) (u : Y) :
    IsPolySymbol U d (fun y z => fderiv ℝ (fun x => h x z) y u) := by
  induction hh with
  | zero d => exact (IsPolySymbol.zero _).congr fun y _ z => by simp
  | @const c hc =>
    exact .const ((hc.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  | @coord d h i hh ih =>
    exact (ih.coord i).congr fun y hy z => by
      rw [fderiv_fun_const_smul (hh.differentiableAt_fst hU hy z)]
      rfl
  | @add d h h' hh hh' ih ih' =>
    exact (ih.add ih').congr fun y hy z => by
      rw [fderiv_fun_add (hh.differentiableAt_fst hU hy z) (hh'.differentiableAt_fst hU hy z)]
      rfl
  | @congr d h h' _ he ih =>
    exact ih.congr fun y hy z => by
      rw [Filter.EventuallyEq.fderiv_eq
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun x hx => he x hx z)]

end IsPolySymbol

end Gauge.Symbol
