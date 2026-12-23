import Canon.Lemmas.Links3.Proofs.Crystal.ModuleStrings
import Canon.Lemmas.Links3.Proofs.Crystal.NegativeStrings
import Canon.Published3.CrystalBase.StringEquiv

/-!
# String decompositions as isomorphisms

The negative half of a quantum group and its integrable modules are direct sums of strings.  The
isomorphisms of the two parts of the library that say so agree.

## Main results

* `Published3.Links.StringIsomorphisms.negStringEquiv_stringsEquiv`: the negative half.
* `Published3.Links.StringIsomorphisms.map_stringEquiv_collect`: integrable modules.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.StringIsomorphisms

open KashiwaraModule Published3.CrystalBase

variable {I : Type*} {C : CartanDatum I}

/-- **The string decomposition of the negative half.**  The isomorphism of the two forms of the
negative half takes `∑ n, θ_i^(n) u_n` to `∑ n, θ_i^(n) u_n`. -/
theorem negStringEquiv_stringsEquiv (i : I)
    (u : ℕ →₀ LinearMap.ker (Canon.NegativeHalf.skewDerivation (D := C.toOther) i)) :
    negStringEquiv C i (NegativeStrings.stringsEquiv C i u) =
      LusztigAlgebraB.ofOther C (Canon.NegativeHalf.dividedPowerEquiv C.toOther i u) :=
  NegativeStrings.negStringMap_stringsEquiv C i u

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
  [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) V]
variable {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
  [Module (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) q (RootDatum.rootLattice C)) W]
  (φ : V ≃ₗ[RatFunc ℚ] W)
  (hE : ∀ i v, φ ((Canon.QuantumGroup.E i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.E (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hF : ∀ i v, φ ((Canon.QuantumGroup.F i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.F (RatFunc ℚ) q (RootDatum.rootLattice C) i • φ v)
  (hK : ∀ i v, φ ((Canon.QuantumGroup.Ki i :
      Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
    Uq.K (RatFunc ℚ) q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i) • φ v)
  (hV : Canon.QuantumGroup.IsIntegrable C.toOther Canon.qVar V)
include hE hF hK hV

/-- The module `W` that `φ` identifies with an integrable module `V` is integrable. -/
theorem isIntegrable : StandardForms.CanonicalBasis.IsIntegrable (RootDatum.rootLattice C) W :=
  ⟨isTypeOne φ hK hV, fun i => exists_pow_smul_eq_zero φ (hE i) fun v => (hV.2 i v).1,
    fun i => exists_pow_smul_eq_zero φ (hF i) fun v => (hV.2 i v).2⟩

/-- **The string decomposition of an integrable module.**  Let `φ` be a linear isomorphism of an
integrable module `V` of the proofs onto an official one that commutes with `E_i`, `F_i` and `K_i`.
It takes the sum `∑ n, F_i^(n) (∑ ν, φ⁻¹ u_(n, ν))` to `∑ (n, ν), F_i^(n) u_(n, ν)`. -/
theorem map_stringEquiv_collect (i : I) (u : DirectSum (ℕ × ((I →₀ ℤ) →+ ℤ)) fun p =>
      stringTerm q (RootDatum.rootLattice C) W i p) :
    φ (hV.stringEquiv i (ModuleStrings.collect φ hE hF hK hV i u)) =
      stringEquiv (isIntegrable φ hE hF hK hV) i u :=
  ModuleStrings.map_stringEquiv_collect φ hE hF hK hV i u

end Published3.Links.StringIsomorphisms
