/-
A three-manifold with a metric and an adjoint bundle, described by finitely many coordinate boxes.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
# A closed three-manifold with an adjoint bundle in finitely many coordinate systems

The proof of the exponential decay of anti-self-dual connections on cylinders works in a finite
family of coordinate systems `Q γ` of a closed oriented three-manifold, each of which trivialises
the adjoint bundle.  A Riemannian metric `G` enters through the matrix `N = √(det G) G⁻¹`, which
gives the pairing `∫ Σ N i j ⟪u i, v j⟫` of one-forms.  Every coordinate system comes with a box
`W` and a larger box `U` around it; the partition of unity is subordinate to the boxes `W`, and a
box `W` that meets another one lies in the larger box of that one.

## Main definitions

* `Gauge.CylinderDecay.openBox`: an open coordinate box.
* `Gauge.CylinderDecay.Model`: the coordinate systems with their data.
* `Gauge.CylinderDecay.Model.IsSection`, `Gauge.CylinderDecay.Model.IsForm`,
  `Gauge.CylinderDecay.Model.IsConn`: sections, one-forms with values in the adjoint bundle and
  connections, given by components in the coordinate systems.
* `Gauge.CylinderDecay.Model.IsConstCocycle`, `Gauge.CylinderDecay.Model.Presents`,
  `Gauge.CylinderDecay.Model.HasAcyclicFlat`: flat structures on the bundle and the vanishing of
  their first cohomology.
* `Gauge.CylinderDecay.Model.pairing`: the `L²` pairing of one-forms.
* `Gauge.CylinderDecay.Model.energy`: the squared `L²` norm of a one-form.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory

noncomputable section

namespace Gauge.CylinderDecay

/-- The open box with the corners `lo` and `hi`. -/
def openBox (lo hi : Coord) : Set Coord :=
  univ.pi fun i => Ioo (lo i) (hi i)

/-- An open box is open. -/
theorem isOpen_openBox (lo hi : Coord) : IsOpen (openBox lo hi) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- An open box lies in the closed box with the same corners. -/
theorem openBox_subset_Icc (lo hi : Coord) : openBox lo hi ⊆ Icc lo hi :=
  fun _ hx => ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

/-- A closed box whose sides lie inside those of an open box lies in it. -/
theorem Icc_subset_openBox {lo hi lo' hi' : Coord} (h : ∀ i, lo' i < lo i)
    (h' : ∀ i, hi i < hi' i) : Icc lo hi ⊆ openBox lo' hi' :=
  fun _ hx i _ => ⟨(h i).trans_le (hx.1 i), (hx.2 i).trans_lt (h' i)⟩

/-- The matrix of the partial derivatives of a map of coordinates, the entry `i j` being the
derivative in the direction `i` of the coordinate `j`. -/
def jac (f : Coord → Coord) (x : Coord) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => pd i f x j

/-- A closed oriented three-manifold with a metric and a bundle of Lie algebras `so(3)`, described
in finitely many coordinate systems indexed by `ι`. -/
structure Model (ι : Type*) [Fintype ι] where
  /-- The domain of a coordinate system. -/
  Q : ι → Set Coord
  /-- The part of the domain of one system that lies in the domain of another. -/
  O : ι → ι → Set Coord
  /-- The change of coordinates. -/
  τ : ι → ι → Coord → Coord
  /-- The lower corner of the inner box. -/
  lo : ι → Coord
  /-- The upper corner of the inner box. -/
  hi : ι → Coord
  /-- The lower corner of the outer box. -/
  lo' : ι → Coord
  /-- The upper corner of the outer box. -/
  hi' : ι → Coord
  /-- The function `δ` of the partition of unity, in the coordinates `γ`. -/
  φ : ι → ι → Coord → ℝ
  /-- The matrix `√(det G) G⁻¹` of the metric `G`. -/
  N : ι → Coord → Matrix (Fin 3) (Fin 3) ℝ
  /-- The change of trivialisation of the bundle, from the system `δ` to the system `γ`. -/
  g : ι → ι → Coord → (Fib →L[ℝ] Fib)
  /-- The domains are open. -/
  isOpen_Q : ∀ γ, IsOpen (Q γ)
  /-- The overlaps are open. -/
  isOpen_O : ∀ γ δ, IsOpen (O γ δ)
  /-- The overlaps lie in the domains. -/
  O_subset : ∀ γ δ, O γ δ ⊆ Q γ
  /-- A system overlaps itself in its whole domain. -/
  O_self : ∀ γ, O γ γ = Q γ
  /-- A system changes to itself by the identity. -/
  τ_self : ∀ γ, ∀ x ∈ Q γ, τ γ γ x = x
  /-- The changes of coordinates carry overlaps to overlaps. -/
  τ_mem : ∀ γ δ, MapsTo (τ γ δ) (O γ δ) (O δ γ)
  /-- The changes of coordinates compose. -/
  τ_trans : ∀ γ δ ε, ∀ x ∈ O γ δ, τ γ δ x ∈ O δ ε →
    x ∈ O γ ε ∧ τ γ ε x = τ δ ε (τ γ δ x)
  /-- The changes of coordinates are smooth. -/
  τ_smooth : ∀ γ δ, ContDiffOn ℝ ∞ (τ γ δ) (O γ δ)
  /-- The changes of coordinates preserve the orientation. -/
  det_pos : ∀ γ δ, ∀ x ∈ O γ δ, 0 < (jac (τ γ δ) x).det
  /-- The outer box contains the closed inner box: lower corners. -/
  lo'_lt : ∀ γ i, lo' γ i < lo γ i
  /-- The inner box is not empty. -/
  lo_lt_hi : ∀ γ i, lo γ i < hi γ i
  /-- The outer box contains the closed inner box: upper corners. -/
  hi_lt : ∀ γ i, hi γ i < hi' γ i
  /-- The closed outer box lies in the domain. -/
  outer_subset : ∀ γ, Icc (lo' γ) (hi' γ) ⊆ Q γ
  /-- A closed inner box that meets another one lies in the outer box of that one. -/
  near : ∀ γ δ, (∃ x ∈ openBox (lo γ) (hi γ), x ∈ O γ δ ∧ τ γ δ x ∈ openBox (lo δ) (hi δ)) →
    Icc (lo δ) (hi δ) ⊆ O δ γ ∧ MapsTo (τ δ γ) (Icc (lo δ) (hi δ)) (openBox (lo' γ) (hi' γ))
  /-- The partition of unity is smooth. -/
  φ_smooth : ∀ γ, ContDiff ℝ ∞ (φ γ γ)
  /-- The partition of unity is smooth in all coordinates. -/
  φ_smoothOn : ∀ γ δ, ContDiffOn ℝ ∞ (φ γ δ) (Q γ)
  /-- The partition of unity is not negative. -/
  φ_nonneg : ∀ γ δ x, 0 ≤ φ γ δ x
  /-- Each function of the partition has its support in its inner box. -/
  φ_support : ∀ γ, tsupport (φ γ γ) ⊆ openBox (lo γ) (hi γ)
  /-- The coordinates of the functions of the partition agree. -/
  φ_trans : ∀ γ δ ε, ∀ x ∈ O γ δ, φ γ ε x = φ δ ε (τ γ δ x)
  /-- The functions of the partition vanish off their coordinate systems. -/
  φ_eq_zero : ∀ γ δ, ∀ x ∈ Q γ, x ∉ O γ δ → φ γ δ x = 0
  /-- The functions of the partition add up to one. -/
  φ_sum : ∀ γ, ∀ x ∈ Q γ, ∑ δ, φ γ δ x = 1
  /-- The metric is smooth. -/
  N_smooth : ∀ γ i j, ContDiffOn ℝ ∞ (fun x => N γ x i j) (Q γ)
  /-- The matrices of the metric are symmetric. -/
  N_symm : ∀ γ x i j, N γ x i j = N γ x j i
  /-- The matrices of the metric are positive. -/
  N_pos : ∀ γ, ∀ x ∈ Q γ, ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, N γ x i j * ξ i * ξ j
  /-- The matrices of the metric change as densities of the dual metric. -/
  N_trans : ∀ γ δ, ∀ x ∈ O γ δ,
    (jac (τ γ δ) x).det • N δ (τ γ δ x) =
      (jac (τ γ δ) x).transpose * N γ x * jac (τ γ δ) x
  /-- The changes of trivialisation are smooth. -/
  g_smooth : ∀ γ δ, ContDiffOn ℝ ∞ (g γ δ) (O γ δ)
  /-- The changes of trivialisation are rotations. -/
  g_isRot : ∀ γ δ, ∀ x ∈ O γ δ, IsRot (g γ δ x)
  /-- A system changes to itself by the identity of the fibre. -/
  g_self : ∀ γ, ∀ x ∈ Q γ, g γ γ x = ContinuousLinearMap.id ℝ Fib
  /-- The changes of trivialisation compose. -/
  g_trans : ∀ γ δ ε, ∀ x ∈ O γ δ, τ γ δ x ∈ O δ ε →
    g γ ε x = g γ δ x ∘L g δ ε (τ γ δ x)

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- The inner box of a coordinate system. -/
def innerBox (γ : ι) : Set Coord :=
  openBox (Y.lo γ) (Y.hi γ)

/-- The outer box of a coordinate system. -/
def outerBox (γ : ι) : Set Coord :=
  openBox (Y.lo' γ) (Y.hi' γ)

/-- The closed inner box lies in the outer box. -/
theorem Icc_subset_outerBox (γ : ι) : Icc (Y.lo γ) (Y.hi γ) ⊆ Y.outerBox γ :=
  Icc_subset_openBox (Y.lo'_lt γ) (Y.hi_lt γ)

/-- The outer box lies in the domain. -/
theorem outerBox_subset_Q (γ : ι) : Y.outerBox γ ⊆ Y.Q γ :=
  (openBox_subset_Icc _ _).trans (Y.outer_subset γ)

/-- The inner box lies in the domain. -/
theorem innerBox_subset_Q (γ : ι) : Y.innerBox γ ⊆ Y.Q γ :=
  ((openBox_subset_Icc _ _).trans (Y.Icc_subset_outerBox γ)).trans (Y.outerBox_subset_Q γ)

/-- A component tuple is a smooth section of the adjoint bundle. -/
structure IsSection (s : ι → Coord → Fib) : Prop where
  /-- The components are smooth. -/
  smooth : ∀ γ, ContDiffOn ℝ ∞ (s γ) (Y.Q γ)
  /-- The components agree on overlaps. -/
  trans : ∀ γ δ, ∀ x ∈ Y.O γ δ, s γ x = Y.g γ δ x (s δ (Y.τ γ δ x))

/-- A component tuple is a smooth one-form with values in the adjoint bundle. -/
structure IsForm (u : ι → Fin 3 → Coord → Fib) : Prop where
  /-- The components are smooth. -/
  smooth : ∀ γ i, ContDiffOn ℝ ∞ (u γ i) (Y.Q γ)
  /-- The components agree on overlaps. -/
  trans : ∀ γ δ, ∀ x ∈ Y.O γ δ, ∀ i,
    u γ i x = Y.g γ δ x (∑ j, jac (Y.τ γ δ) x i j • u δ j (Y.τ γ δ x))

/-- A component tuple is a smooth connection of the adjoint bundle: the covariant derivatives
that it defines agree on overlaps. -/
structure IsConn (a : ι → Fin 3 → Coord → Fib) : Prop where
  /-- The components are smooth. -/
  smooth : ∀ γ i, ContDiffOn ℝ ∞ (a γ i) (Y.Q γ)
  /-- The components agree on overlaps. -/
  trans : ∀ γ δ, ∀ x ∈ Y.O γ δ, ∀ i v,
    pd i (Y.g γ δ) x v + br (a γ i x) (Y.g γ δ x v) =
      Y.g γ δ x (br (∑ j, jac (Y.τ γ δ) x i j • a δ j (Y.τ γ δ x)) v)

/-- The inner boxes of two coordinate systems meet. -/
def Meets (γ δ : ι) : Prop :=
  ∃ x ∈ Y.innerBox γ, x ∈ Y.O γ δ ∧ Y.τ γ δ x ∈ Y.innerBox δ

/-- The inner boxes of three coordinate systems have a common point. -/
def MeetsThree (γ δ ε : ι) : Prop :=
  ∃ x ∈ Y.innerBox γ, (x ∈ Y.O γ δ ∧ Y.τ γ δ x ∈ Y.innerBox δ) ∧
    x ∈ Y.O γ ε ∧ Y.τ γ ε x ∈ Y.innerBox ε

/-- A family of constant rotations, one for each pair of inner boxes that meet, that is a cocycle:
the transition functions of a flat bundle. -/
structure IsConstCocycle (c : ι → ι → (Fib →L[ℝ] Fib)) : Prop where
  /-- The constants are rotations. -/
  isRot : ∀ γ δ, Y.Meets γ δ → IsRot (c γ δ)
  /-- The constants compose. -/
  trans : ∀ γ δ ε, Y.MeetsThree γ δ ε → c γ ε = c γ δ ∘L c δ ε

/-- The cocycle `c` presents the adjoint bundle of the model: there are frames `h` of it over the
inner boxes whose changes are the constants `c`.  They make it a flat bundle. -/
def Presents (c : ι → ι → (Fib →L[ℝ] Fib)) (h : ι → Coord → (Fib →L[ℝ] Fib)) : Prop :=
  (∀ γ, ContDiffOn ℝ ∞ (h γ) (Y.innerBox γ)) ∧ (∀ γ, ∀ x ∈ Y.innerBox γ, IsRot (h γ x)) ∧
    ∀ γ δ, ∀ x ∈ Y.innerBox γ, x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ →
      Y.g γ δ x ∘L h δ (Y.τ γ δ x) = h γ x ∘L c γ δ

/-- The first cohomology of the flat bundle with the constant transition functions `c` vanishes:
every closed one-form with values in it is the differential of a section. -/
def IsAcyclic (c : ι → ι → (Fib →L[ℝ] Fib)) : Prop :=
  ∀ w : ι → Fin 3 → Coord → Fib,
    (∀ γ i, ContDiffOn ℝ ∞ (w γ i) (Y.innerBox γ)) →
    (∀ γ i j, ∀ x ∈ Y.innerBox γ, pd i (w γ j) x = pd j (w γ i) x) →
    (∀ γ δ, ∀ x ∈ Y.innerBox γ, x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ → ∀ i,
      w γ i x = c γ δ (∑ j, jac (Y.τ γ δ) x i j • w δ j (Y.τ γ δ x))) →
    ∃ ζ : ι → Coord → Fib, (∀ γ, ContDiffOn ℝ ∞ (ζ γ) (Y.innerBox γ)) ∧
      (∀ γ i, ∀ x ∈ Y.innerBox γ, w γ i x = pd i (ζ γ) x) ∧
      ∀ γ δ, ∀ x ∈ Y.innerBox γ, x ∈ Y.O γ δ → Y.τ γ δ x ∈ Y.innerBox δ →
        ζ γ x = c γ δ (ζ δ (Y.τ γ δ x))

/-- Every flat structure on the adjoint bundle has vanishing first cohomology. -/
def HasAcyclicFlat : Prop :=
  ∀ c h, Y.IsConstCocycle c → Y.Presents c h → Y.IsAcyclic c

/-- The density of the pairing of two one-forms in a coordinate system. -/
def density (u v : ι → Fin 3 → Coord → Fib) (γ : ι) (x : Coord) : ℝ :=
  ∑ i, ⟪u γ i x, weight (Y.N γ) (v γ) i x⟫

/-- The `L²` pairing of two one-forms. -/
def pairing (u v : ι → Fin 3 → Coord → Fib) : ℝ :=
  ∑ γ, ∫ x, Y.φ γ γ x * Y.density u v γ x

/-- The squared `L²` norm of a one-form. -/
def energy (u : ι → Fin 3 → Coord → Fib) : ℝ :=
  Y.pairing u u

end Model

end Gauge.CylinderDecay

end
