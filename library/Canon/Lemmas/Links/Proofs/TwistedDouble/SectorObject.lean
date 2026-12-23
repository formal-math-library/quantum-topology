import Canon.Lemmas.Links.Proofs.TwistedDouble.InflatedModule
import Canon.Lemmas.TensorCat.MignardSchauenburg.Sector

/-!
# Central objects of sector data and modules over the twisted quantum double

Let `π` map a finite group `G` to the cyclic group of order `p`, and let `ω` be the 3-cocycle of `G`
that is inflated along `π` from the `u`-th power of the standard one. A sector datum consists of
degrees with the same image in the cyclic group and of matrices by which `G` acts and moves the
degrees by conjugation. It gives an object of the Drinfeld centre of `Vec_G^ω`,
`TensorCat.MignardSchauenburg.Sector.obj`. It also gives a module over the twisted quantum double
`D^ω(G)`, on which `g` acts by its matrix times a root of unity, and the object of the centre is that
of this module.

## Main definition

* `Published.Links.SectorObject.sectorModule`: the module over `D^ω(G)`.

## Main result

* `Published.Links.SectorObject.obj_eq`: the central objects are equal.
-/

open CategoryTheory TensorCat TensorCat.MignardSchauenburg groupCohomology Module

noncomputable section

namespace Published.Links.SectorObject

open Published.TwistedDouble InflatedModule

variable {p : ℕ} [NeZero p] {G : Type} [Group G]

/-- The inflated cocycle is normalised. -/
theorem isNormalizedMulCocycle₃_inflCocycle (π : G →* Multiplicative (ZMod p)) (u : ℕ) :
    IsNormalizedMulCocycle₃ fun a b c => (inflCocycle π u).1 a b c :=
  isNormalizedMulCocycle₃_inflatedCocycle π (inflRoot p u) (inflRoot_pow_sq p u)

variable [Fintype G] [DecidableEq G] {π : G →* Multiplicative (ZMod p)} (S : Sector π) (u : ℕ)

/-- The module over the twisted quantum double of the inflated cocycle given by a sector datum. Its
elements are the column vectors on the index set of the datum. -/
def sectorModule : TwistedQuantumDouble.Rep (onTriples (inflCocycle π u))
    (isNormalizedMulCocycle₃_inflCocycle π u) :=
  inflatedModule π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg

/-- The basis element `e (g, x)` of the twisted quantum double multiplies a vector by the matrix of
`x` and by the root of unity with exponent `u [k] [π x]` for the sector `k`, and then projects to the
vectors of degree `g`. -/
theorem sectorModule_op (g x : G) (f : S.ι → ℂ) (i : S.ι) :
    (sectorModule S u).op g x f i =
      if S.deg i = g then (Sector.phase u S.k x π : ℂ) * (S.N x).mulVec f i else 0 := by
  refine (inflatedModule_op π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg g x f i).trans
    (if_congr Iff.rfl ?_ rfl)
  rw [inflatedScalar_inflRoot, S.map_deg, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- The standard basis of the module. -/
def sectorBasis : Basis S.ι ℂ (sectorModule S u) :=
  Pi.basisFun ℂ S.ι

/-- The standard basis of the module is homogeneous, with the degrees of the sector datum. -/
theorem proj_sectorBasis (i : S.ι) :
    (sectorModule S u).proj (S.deg i) (sectorBasis S u i) = sectorBasis S u i :=
  proj_inflatedBasis π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg i

/-- **The central object of a sector datum.** The object `TensorCat.MignardSchauenburg.Sector.obj` of
the Drinfeld centre is given by the half-braiding `Published.TwistedDouble.moduleHalfBraiding` of the
module `sectorModule` with its standard basis. -/
theorem obj_eq : S.obj u = DrinfeldCenter.mk _ (moduleHalfBraiding (proj_sectorBasis S u)) :=
  inflatedObj_eq π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg

end Published.Links.SectorObject
