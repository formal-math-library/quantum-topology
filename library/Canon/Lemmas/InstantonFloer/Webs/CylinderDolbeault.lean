/-
The operator `∂̄ + ∂̄*` of the cylinder over a 3-dimensional bifold.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.Dolbeault

/-!
# The operator `∂̄_B + ∂̄_B*` of a cylinder

A vector field `ξ` of length one on a 3-dimensional bifold with the metric `g` gives the almost
complex structure of the cylinder that is orthogonal for `dt² + g` and carries `∂/∂t` to `ξ`.  Its
operator `∂̄_B + ∂̄_B*` for a path `B` of connections is read here on paths of pairs `(γ, b)`, which
stand for the 1-forms `γ dt + b` and for the self-dual 2-forms by their part `dt ∧ b`.

## Main definitions

* `InstantonWeb.Dolbeault.fieldStructure`: the almost complex structure.
* `InstantonWeb.Dolbeault.cylinderForm`: the 1-form of a path of pairs.
* `InstantonWeb.Dolbeault.cylinderOperator`: the operator.
* `InstantonWeb.Dolbeault.sliceOperator`: the operator of a slice.
-/

open scoped Matrix

noncomputable section

namespace InstantonWeb.Dolbeault

/-- The almost complex structure `(s, v) ↦ (-⟨f, v⟩, s f + f × v)` of `ℝ × ℝ³`, for the metric `G`
of `ℝ³` and a vector `f` of length one. -/
def fieldStructure (G : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 0 (-(G *ᵥ f))) fun k =>
    Fin.cons (f k) fun l => (√G.det)⁻¹ * ((G *ᵥ f) ⨯₃ (G l)) k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

/-- The 1-form `γ dt + b` of a path of pairs `(γ, b)`, in the product of the line with a chart. -/
def cylinderForm (u : ℝ → FramePair A) (i : A.Index) (z : Coord 4) : Fin 4 → End3 :=
  Fin.cons ((u (z 0)).1 i (spacePart z)) ((u (z 0)).2 i (spacePart z))

/-- The operator `∂̄_B + ∂̄_B*` of the cylinder with the metric `dt² + g` and the almost complex
structure that carries `∂/∂t` to the field `ξ`, for a path `B` of connections, on paths of pairs:
`(γ, b)` stands for the form of type `(0, 1)` whose real part is `γ dt + b`, and the values are read
on real forms, the self-dual 2-forms by their components with one index in time. -/
def cylinderOperator (g : BifoldMetric A) (ξ : A.Index → Coord 3 → Coord 3)
    (B : ℝ → FrameOneForm A) (u : ℝ → FramePair A) : ℝ → FramePair A :=
  let v (i : A.Index) := realOperator (fun z => productGram (g.gram i (spacePart z)))
    (fun z => fieldStructure (g.gram i (spacePart z)) (ξ i (spacePart z)))
    (cylinderForm (fun t => (0, B t)) i) (cylinderForm u i)
  fun t => (fun i x => (v i).1 (timeCons t x), fun i x μ => (v i).2 (timeCons t x) 0 μ.succ)

section Slices

variable (g : BifoldMetric A) (ξ : A.Index → Coord 3 → Coord 3)

/-- The complex structure `(γ, b) ↦ (-b(ξ), γ ξ♭ + *(ξ♭ ∧ b))` of pairs that belongs to a field `ξ`
of length one. -/
def fieldI (u : FramePair A) : FramePair A :=
  let f (i : A.Index) (x : Coord 3) (μ : Fin 3) : ℝ := ∑ ν, g.gram i x μ ν * ξ i x ν
  (fun i x => -∑ μ, ξ i x μ • u.2 i x μ,
    fun i x μ => f i x μ • u.1 i x +
      starTwo g (fun j y α β => f j y α • u.2 j y β - f j y β • u.2 j y α) i x μ)

/-- The pair `(h, (b - b(ξ) ξ♭) / 2)` of a pair `(h, b)`. -/
def halfNormal (u : FramePair A) : FramePair A :=
  (u.1, fun i x μ => (2 : ℝ)⁻¹ • (u.2 i x μ -
    (∑ ν, g.gram i x μ ν * ξ i x ν) • ∑ ν, ξ i x ν • u.2 i x ν))

/-- The extended Hessian `D_B` without perturbation. -/
def hessian (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  (-covAdjoint g B u.2, starTwo g (covCurl B u.2) - covDeriv B u.1)

/-- The operator of a slice: the complex linear operator `S D_B - I S D_B I`, where `I` is the
complex structure of the field and `S` the map `halfNormal`. -/
def sliceOperator (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  halfNormal g ξ (hessian g B u) - fieldI g ξ (halfNormal g ξ (hessian g B (fieldI g ξ u)))

end Slices

end InstantonWeb.Dolbeault
