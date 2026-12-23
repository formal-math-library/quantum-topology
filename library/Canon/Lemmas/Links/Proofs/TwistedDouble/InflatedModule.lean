import Canon.Lemmas.Links.TwistedDouble.CenterModule
import Canon.Lemmas.TensorCat.MignardSchauenburg.InflatedCenter

/-!
# Central objects for an inflated cocycle and modules over the twisted quantum double

Let `ω` be the 3-cocycle of a finite group `G` that is inflated from a cyclic quotient. A degree map
`deg : ι → G` and a representation `N` of `G` by matrices on `ι` that moves degrees by conjugation
give a half-braiding of graded vector spaces, `TensorCat.VecG.inflatedHalfBraiding`. They also give a
module over the twisted quantum double `D^ω(G)`, on which `g` acts by the matrix `N g` with certain
scalars at its rows, and the half-braiding is that of this module.

## Main definitions

* `Published.Links.InflatedModule.inflatedModule`: the module over `D^ω(G)`.

## Main results

* `Published.Links.InflatedModule.inflatedExchangeIso_eq`: the exchange isomorphisms are equal.
* `Published.Links.InflatedModule.inflatedHalfBraiding_eq`: the half-braidings are equal.
* `Published.Links.InflatedModule.inflatedObj_eq`: the central objects are equal.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

noncomputable section

namespace Published.Links.InflatedModule

open Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] {n : ℕ} [NeZero n]
  (π : G →* Multiplicative (ZMod n)) (ζ : kˣ) (hζ : ζ ^ (n * n) = 1)

/-- The inflated cocycle is normalised. -/
theorem isNormalizedMulCocycle₃_inflatedCocycle :
    IsNormalizedMulCocycle₃ fun a b c => (VecG.inflatedCocycle π ζ hζ).1 a b c :=
  ⟨mem_mulCocycles₃.1 (VecG.inflatedCocycle π ζ hζ).2,
    VecG.inflatedCocycle_of_map_eq_one_mid π ζ hζ (map_one π)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (deg : ι → G) (N : G →* Matrix ι ι k)
  (hN : ∀ g i j, deg i * g ≠ g * deg j → N g i j = 0)

/-- The exchange matrices of `TensorCat.VecG.inflatedObj`. -/
theorem exchange_inflatedObj (g : G) :
    exchange (VecG.inflatedObj π ζ hζ deg N hN) g =
      Matrix.of fun i j => (VecG.inflatedScalar π ζ (deg i) g : k) * N g i j :=
  Matrix.ext (VecG.centerLineMat_inflatedObj π ζ hζ deg N hN g)

variable [Fintype G] [DecidableEq G]

/-- The action of the twisted quantum double on column vectors: the basis element `e (g, x)`
multiplies by the matrix `N x`, with the row of `i` multiplied by the scalar of `deg i` and `x`, and
then projects to the vectors of degree `g`. -/
def inflatedAction : TwistedQuantumDouble k G (onTriples (VecG.inflatedCocycle π ζ hζ)) →ₗ[k]
    Module.End k (ι → k) :=
  (TwistedQuantumDouble.e (onTriples (VecG.inflatedCocycle π ζ hζ))).constr k fun a =>
    Matrix.mulVecLin (Matrix.of fun i j =>
      if deg i = a.1 then (VecG.inflatedScalar π ζ (deg i) a.2 : k) * N a.2 i j else 0)

omit [Fintype G] in
/-- The action is that of the central object `TensorCat.VecG.inflatedObj`. -/
theorem inflatedAction_eq :
    inflatedAction π ζ hζ deg N = centerAction (VecG.inflatedObj π ζ hζ deg N hN) := by
  rw [centerAction]
  simp only [exchange_inflatedObj]
  rfl

/-- The module over the twisted quantum double of the inflated cocycle given by the degrees `deg`
and the representation `N`. -/
def inflatedModule : TwistedQuantumDouble.Rep (onTriples (VecG.inflatedCocycle π ζ hζ))
    (isNormalizedMulCocycle₃_inflatedCocycle π ζ hζ) where
  carrier := ι → k
  ρ := inflatedAction π ζ hζ deg N
  map_mul s t := by
    rw [inflatedAction_eq π ζ hζ deg N hN]
    exact centerAction_mul _ s t
  map_unit := by
    rw [inflatedAction_eq π ζ hζ deg N hN]
    exact centerAction_unit (isNormalizedMulCocycle₃_inflatedCocycle π ζ hζ) _

/-- The action of the basis element `e (g, x)` on the module. -/
theorem inflatedModule_op (g x : G) (f : ι → k) (i : ι) :
    (inflatedModule π ζ hζ deg N hN).op g x f i = if deg i = g then
      ∑ j, (VecG.inflatedScalar π ζ (deg i) x : k) * N x i j * f j else 0 := by
  refine (congrFun (LinearMap.congr_fun (LinearMap.congr_fun (inflatedAction_eq π ζ hζ deg N hN)
    _) f) i).trans ((centerAction_e (VecG.inflatedObj π ζ hζ deg N hN) g x f i).trans ?_)
  rw [exchange_inflatedObj]
  rfl

/-- The standard basis of the module. -/
def inflatedBasis : Basis ι k (inflatedModule π ζ hζ deg N hN) :=
  Pi.basisFun k ι

theorem inflatedBasis_apply (i : ι) :
    inflatedBasis π ζ hζ deg N hN i = (Pi.single i 1 : ι → k) :=
  Pi.basisFun_apply k ι i

/-- The matrices by which the group acts on the module in its standard basis. -/
theorem moduleMat_inflatedBasis (g : G) : moduleMat (inflatedBasis π ζ hζ deg N hN) deg g =
    Matrix.of fun i j => (VecG.inflatedScalar π ζ (deg i) g : k) * N g i j := by
  ext i j
  refine (inflatedModule_op π ζ hζ deg N hN (deg i) g _ i).trans ?_
  simp [inflatedBasis_apply, Pi.single_apply]

/-- The standard basis of the module is homogeneous, with the degrees `deg`. -/
theorem proj_inflatedBasis (i : ι) :
    (inflatedModule π ζ hζ deg N hN).proj (deg i) (inflatedBasis π ζ hζ deg N hN i) =
      inflatedBasis π ζ hζ deg N hN i := by
  rw [inflatedBasis_apply]
  exact (LinearMap.congr_fun (LinearMap.congr_fun (inflatedAction_eq π ζ hζ deg N hN) _) _).trans
    (proj_single (isNormalizedMulCocycle₃_inflatedCocycle π ζ hζ)
      (VecG.inflatedObj π ζ hζ deg N hN) i)

/-- The half-braiding `TensorCat.VecG.inflatedHalfBraiding` is the half-braiding
`Published.TwistedDouble.moduleHalfBraiding` of the module `inflatedModule` with its standard
basis. -/
theorem inflatedHalfBraiding_eq : VecG.inflatedHalfBraiding π ζ hζ deg N hN =
    moduleHalfBraiding (proj_inflatedBasis π ζ hζ deg N hN) :=
  halfBraiding_ext fun g => (exchange_inflatedObj π ζ hζ deg N hN g).trans
    ((moduleMat_inflatedBasis π ζ hζ deg N hN g).symm.trans
      (exchange_moduleHalfBraiding _ g).symm)

/-- The isomorphism `TensorCat.VecG.inflatedExchangeIso` is the exchange isomorphism
`Published.TwistedDouble.moduleExchange` of the module `inflatedModule` with its standard basis. -/
theorem inflatedExchangeIso_eq (U : VecG k (VecG.inflatedCocycle π ζ hζ)) :
    VecG.inflatedExchangeIso π ζ hζ deg N hN U =
      moduleExchange (proj_inflatedBasis π ζ hζ deg N hN) U :=
  congrArg (fun b => b.β U) (inflatedHalfBraiding_eq π ζ hζ deg N hN)

/-- **The central object of an inflated cocycle.** The object `TensorCat.VecG.inflatedObj` of the
Drinfeld centre is given by the half-braiding `Published.TwistedDouble.moduleHalfBraiding` of the
module `inflatedModule` with its standard basis. -/
theorem inflatedObj_eq : VecG.inflatedObj π ζ hζ deg N hN =
    DrinfeldCenter.mk _ (moduleHalfBraiding (proj_inflatedBasis π ζ hζ deg N hN)) :=
  congrArg (DrinfeldCenter.mk _) (inflatedHalfBraiding_eq π ζ hζ deg N hN)

end Published.Links.InflatedModule
