import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Wirtinger
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive line bundles in charts

A complex structure on a manifold `M` with a positive holomorphic line bundle `L` is given by
holomorphic charts and by frames of `L`, one of each near every point. The frames are functions on a
set `P` over `M`, such as the circle bundle of `L`, and a section of the `k`-th power of `L` is a
function on `P` that is over each chart the product of a function of the coordinates and of the
`k`-th power of the frame.

## Main definitions

* `FurtherTheory.Faithful.levi`: the Levi form in coordinates.
* `FurtherTheory.Faithful.PositiveLine`: the charts and frames.
* `FurtherTheory.Faithful.PositiveLine.smoothSections`,
  `FurtherTheory.Faithful.PositiveLine.holomorphicSections`: the sections of the powers.
* `FurtherTheory.Faithful.PositiveLine.Density`: a smooth measure on `M`.
-/

open MeasureTheory
open scoped Manifold ContDiff ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful

variable {n m : ℕ}

/-- The Levi form `∂²φ / ∂z_a ∂z̄_c` of a function of `m` complex variables. -/
def levi (φ : (Fin m → ℂ) → ℝ) (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a c => dBar (Pi.single c 1) (dHol (Pi.single a 1) fun y => (φ y : ℂ)) z

/-- The vector `W` with `∑ W_a φ_{a c̄} = ∂v / ∂z̄_c`: the gradient of `v` of type `(1, 0)` for the Kähler
metric with potential `φ`. -/
def dbarGrad (φ : (Fin m → ℂ) → ℝ) (v : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : Fin m → ℂ :=
  ((levi φ z).transpose)⁻¹.mulVec fun c => dBar (Pi.single c 1) v z

/-- The pairing of `∂̄v` and `∂̄w` in the Kähler metric with potential `φ`. -/
def dbarPairing (φ : (Fin m → ℂ) → ℝ) (v w : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  ∑ a, dbarGrad φ v z a * conj (dBar (Pi.single a 1) w z)

/-- A complex structure on the manifold `M`, given by holomorphic charts, with a positive line
bundle, given by frames near every point: functions on a set `P` over `M`. -/
structure PositiveLine (n m : ℕ) (M P : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The projection. -/
  proj : P → M
  surjective_proj : Function.Surjective proj
  /-- A holomorphic chart near every point. -/
  chart : M → OpenPartialHomeomorph M (Fin m → ℂ)
  mem_source : ∀ x, x ∈ (chart x).source
  contMDiffOn_chart : ∀ x, ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin m → ℂ) ∞ (chart x) (chart x).source
  contMDiffOn_symm : ∀ x, ContMDiffOn 𝓘(ℝ, Fin m → ℂ) (𝓡 n) ∞ (chart x).symm (chart x).target
  differentiableOn_change : ∀ x y,
    DifferentiableOn ℂ (chart y ∘ (chart x).symm) ((chart x).symm.trans (chart y)).source
  /-- A holomorphic frame over every chart. -/
  frame : M → P → ℂ
  frame_ne_zero : ∀ x p, proj p ∈ (chart x).source → frame x p ≠ 0
  exists_frame_change : ∀ x y, ∃ G : (Fin m → ℂ) → ℂ,
    DifferentiableOn ℂ G ((chart x).symm.trans (chart y)).source ∧
      ∀ p, proj p ∈ (chart x).source → proj p ∈ (chart y).source →
        frame y p = G (chart x (proj p)) * frame x p
  /-- The potential: minus the logarithm of the square norm of the frame. -/
  weight : M → (Fin m → ℂ) → ℝ
  contDiffOn_weight : ∀ x, ContDiffOn ℝ ∞ (weight x) (chart x).target
  norm_frame : ∀ x p, proj p ∈ (chart x).source →
    ‖frame x p‖ ^ 2 = Real.exp (-weight x (chart x (proj p)))
  posDef_levi : ∀ x, ∀ z ∈ (chart x).target, (levi (weight x) z).PosDef

namespace PositiveLine

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P) (k : ℕ)

/-- A point of `P` over a point of `M`. -/
def lift (x : M) : P :=
  Function.surjInv L.surjective_proj x

@[simp]
theorem proj_lift (x : M) : L.proj (L.lift x) = x :=
  Function.surjInv_eq L.surjective_proj x

/-- The coefficient of a section of the `k`-th power in the frame at `x`, in the chart at `x`. -/
def coeff (f : P → ℂ) (x : M) (z : Fin m → ℂ) : ℂ :=
  f (L.lift ((L.chart x).symm z)) / L.frame x (L.lift ((L.chart x).symm z)) ^ k

/-- The smooth sections of the `k`-th power. -/
def smoothSections : Submodule ℂ (P → ℂ) where
  carrier := {f | (∀ x p, L.proj p ∈ (L.chart x).source →
    f p = L.coeff k f x (L.chart x (L.proj p)) * L.frame x p ^ k) ∧
      ∀ x, ContDiffOn ℝ ∞ (L.coeff k f x) (L.chart x).target}
  zero_mem' := ⟨fun x p _ => by simp [coeff], fun x => by
    have h : L.coeff k 0 x = fun _ => 0 := funext fun z => by simp [coeff]
    exact h ▸ contDiffOn_const⟩
  add_mem' {f f'} hf hf' := by
    have h : ∀ x, L.coeff k (f + f') x = fun z => L.coeff k f x z + L.coeff k f' x z := fun x =>
      funext fun z => by simp [coeff, add_div]
    exact ⟨fun x p hp => by rw [h, add_mul, ← hf.1 x p hp, ← hf'.1 x p hp, Pi.add_apply],
      fun x => h x ▸ (hf.2 x).add (hf'.2 x)⟩
  smul_mem' a f hf := by
    have h : ∀ x, L.coeff k (a • f) x = fun z => a * L.coeff k f x z := fun x =>
      funext fun z => by simp [coeff, mul_div_assoc]
    exact ⟨fun x p hp => by rw [h, mul_assoc, ← hf.1 x p hp, Pi.smul_apply, smul_eq_mul],
      fun x => h x ▸ contDiffOn_const.mul (hf.2 x)⟩

/-- The holomorphic sections of the `k`-th power. -/
def holomorphicSections : Submodule ℂ (P → ℂ) where
  carrier := {f | f ∈ L.smoothSections k ∧
    ∀ x, DifferentiableOn ℂ (L.coeff k f x) (L.chart x).target}
  zero_mem' := ⟨zero_mem _, fun x => by
    have h : L.coeff k 0 x = fun _ => 0 := funext fun z => by simp [coeff]
    exact h ▸ differentiableOn_const 0⟩
  add_mem' {f f'} hf hf' := ⟨add_mem hf.1 hf'.1, fun x => by
    have h : L.coeff k (f + f') x = fun z => L.coeff k f x z + L.coeff k f' x z :=
      funext fun z => by simp [coeff, add_div]
    exact h ▸ (hf.2 x).fun_add (hf'.2 x)⟩
  smul_mem' a f hf := ⟨Submodule.smul_mem _ a hf.1, fun x => by
    have h : L.coeff k (a • f) x = fun z => a * L.coeff k f x z :=
      funext fun z => by simp [coeff, mul_div_assoc]
    exact h ▸ (hf.2 x).const_mul a⟩

/-- The pointwise Hermitian product `f ḡ` of two sections. -/
def inner (f g : P → ℂ) (x : M) : ℂ :=
  f (L.lift x) * conj (g (L.lift x))

/-- The pointwise Hermitian product of `∂̄f` and `∂̄g` for two sections of the `k`-th power, in the
Kähler metric of the line bundle; it is read in the chart at the point. -/
def dbarInner (f g : P → ℂ) (x : M) : ℂ :=
  Real.exp (-(k * L.weight x (L.chart x x))) *
    dbarPairing (L.weight x) (L.coeff k f x) (L.coeff k g x) (L.chart x x)

/-- A smooth measure on `M`, with the logarithms of its densities in the charts. -/
structure Density [MeasurableSpace M] where
  /-- The measure. -/
  measure : Measure M
  /-- The logarithm of the density in the chart at a point. -/
  log : M → (Fin m → ℂ) → ℝ
  contDiffOn_log : ∀ x, ContDiffOn ℝ ∞ (log x) (L.chart x).target
  restrict_source : ∀ x, measure.restrict (L.chart x).source =
    ((volume.restrict (L.chart x).target).withDensity fun z =>
      ENNReal.ofReal (Real.exp (log x z))).map (L.chart x).symm

end PositiveLine

end FurtherTheory.Faithful
