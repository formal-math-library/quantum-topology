import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The Weyl algebra of a differential frame

Coordinates dual to the derivations of a frame give a map from the Weyl algebra to the operators
of the frame. When they identify the functions with polynomials, both sides have the normally
ordered monomials as bases and the map is bijective.

## Main results

* `DifferentialFrame.weylHom`: the map, with `DifferentialFrame.weylHom_bijective`.
-/

universe u

open MvPolynomial Monodromic

noncomputable section

namespace DifferentialFrame

variable {k R D : Type u} [Field k] [CommRing R] [Ring D] [Algebra k R] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n)
  (hk : ∀ a : k, Φ.coeff (algebraMap k R a) = algebraMap k D a) (x : Fin n → R)
  (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)

include hx in
/-- The commutation relation of a derivation of the frame with a coordinate. -/
theorem op_mul_coordinate (i j : Fin n) :
    Φ.op i * Φ.coeff (x j) = Φ.coeff (x j) * Φ.op i + if i = j then 1 else 0 := by
  rw [Φ.op_coeff, hx, apply_ite Φ.coeff, map_one, map_zero]

/-- The coordinates and the derivations of a frame as a map from the Weyl algebra. -/
def weylHom : WeylAlgebra k (Fin n) →ₐ[k] D :=
  WeylAlgebra.lift (fun i => Φ.coeff (x i)) Φ.op
    (fun i j => by rw [← map_mul, ← map_mul, mul_comm]) (fun i j => (Φ.op_commute i j).eq)
    (fun i j h => by rw [Φ.op_mul_coordinate x hx, if_neg h, add_zero])
    (fun i => by rw [Φ.op_mul_coordinate x hx, if_pos rfl])

omit [Algebra k R] in
/-- The image of a coordinate. -/
theorem weylHom_X (i : Fin n) :
    Φ.weylHom (k := k) x hx (WeylAlgebra.X i) = Φ.coeff (x i) := by
  simp [weylHom, WeylAlgebra.lift, WeylAlgebra.X]

omit [Algebra k R] in
/-- The image of a derivation. -/
theorem weylHom_D (i : Fin n) : Φ.weylHom (k := k) x hx (WeylAlgebra.D i) = Φ.op i := by
  simp [weylHom, WeylAlgebra.lift, WeylAlgebra.D]

include hk in
/-- Polynomials in the coordinates go to their values. -/
theorem weylHom_xPoly (p : MvPolynomial (Fin n) k) :
    Φ.weylHom x hx (Weyl.xPoly p) = Φ.coeff (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, hk]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, map_mul,
      show (Weyl.xPoly (MvPolynomial.X j) : WeylAlgebra k (Fin n)) = WeylAlgebra.X j from
        WeylAction.commutingEval_X _ _ _, weylHom_X]

include hk in
/-- Polynomials in the derivations go to their normal forms. -/
theorem weylHom_dPoly (q : MvPolynomial (Fin n) k) :
    Φ.weylHom x hx (Weyl.dPoly q) = Φ.nf (MvPolynomial.map (algebraMap k R) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, nf_C, hk, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, MvPolynomial.map_X, nf_mul_X,
      show (Weyl.dPoly (MvPolynomial.X j) : WeylAlgebra k (Fin n)) = WeylAlgebra.D j from
        WeylAction.commutingEval_X _ _ _, weylHom_D]

/-- Symbols with their coordinate variables replaced by the coordinates. -/
def weylSymbol : MvPolynomial (Fin n ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n) R :=
  aeval (Sum.elim (fun i => MvPolynomial.C (x i)) MvPolynomial.X)

/-- If the coordinates identify the functions with polynomials, so do they the symbols. -/
theorem weylSymbol_bijective
    (hpoly : Function.Bijective (aeval x : MvPolynomial (Fin n) k →ₐ[k] R)) :
    Function.Bijective (weylSymbol (k := k) x) := by
  let e := ((renameEquiv k (Equiv.sumComm (Fin n) (Fin n))).trans
    (sumAlgEquiv k (Fin n) (Fin n))).trans
      (mapAlgEquiv (Fin n) (AlgEquiv.ofBijective _ hpoly))
  suffices h : weylSymbol (k := k) x = e.toAlgHom by rw [h]; exact e.bijective
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with i | i <;> simp [weylSymbol, e]

/-- A monomial in two families of variables is a product of monomials in each. -/
theorem monomial_eq_rename_mul_rename {σ τ : Type*} (s : σ ⊕ τ →₀ ℕ) (a : k) :
    monomial s a = rename Sum.inl (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 a) *
      rename Sum.inr (monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 (1 : k)) := by
  rw [rename_monomial, rename_monomial, monomial_mul, mul_one]
  refine congrArg (fun t => monomial t a) ?_
  ext (j | j) <;> simp [Finsupp.mapDomain_apply Sum.inl_injective,
    Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]

include hk in
/-- Normally ordered polynomials go to the normal forms of their symbols. -/
theorem weylHom_normalOrder (f : MvPolynomial (Fin n ⊕ Fin n) k) :
    Φ.weylHom x hx (Weyl.normalOrder f) = Φ.nf (weylSymbol x f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [monomial_eq_rename_mul_rename s a]
    generalize monomial (Finsupp.sumFinsuppEquivProdFinsupp s).1 a = p
    generalize monomial (Finsupp.sumFinsuppEquivProdFinsupp s).2 (1 : k) = q
    have hsym : Weyl.normalOrder (rename Sum.inl p * rename Sum.inr q) =
        Weyl.xPoly p * Weyl.dPoly q := by
      conv_rhs => rw [← Weyl.normalOrder_symbol (Weyl.xPoly p * Weyl.dPoly q)]
      change _ = Weyl.normalOrder (WeylAlgebra.symbolAction k (Fin n) (_ * _) 1)
      rw [map_mul (WeylAlgebra.symbolAction k (Fin n)), Module.End.mul_apply, Weyl.action_xPoly,
        Weyl.action_dPoly_one]
    have hl : (weylSymbol (k := k) x).comp (rename Sum.inl) =
        (IsScalarTower.toAlgHom k R _).comp (aeval x) :=
      MvPolynomial.algHom_ext fun i => by simp [weylSymbol]
    have hr : (weylSymbol (k := k) x).comp (rename Sum.inr) =
        MvPolynomial.mapAlgHom (Algebra.ofId k R) :=
      MvPolynomial.algHom_ext fun i => by simp [weylSymbol]
    rw [hsym, map_mul, map_mul, Φ.weylHom_xPoly hk x hx, Φ.weylHom_dPoly hk x hx,
      show weylSymbol x (rename Sum.inl p) = MvPolynomial.C (aeval x p) from AlgHom.congr_fun hl _,
      show weylSymbol x (rename Sum.inr q) = MvPolynomial.map (algebraMap k R) q from
        AlgHom.congr_fun hr _, nf_C_mul]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

include hk in
/-- If the coordinates identify the functions with polynomials, the operators of the frame are the
Weyl algebra. -/
theorem weylHom_bijective
    (hpoly : Function.Bijective (aeval x : MvPolynomial (Fin n) k →ₐ[k] R)) :
    Function.Bijective (Φ.weylHom (k := k) x hx) := by
  have h : ⇑(Φ.weylHom (k := k) x hx) =
      Φ.nf ∘ weylSymbol x ∘ WeylAlgebra.symbol k (Fin n) :=
    funext fun a => (congrArg _ (Weyl.normalOrder_symbol a).symm).trans
      (Φ.weylHom_normalOrder hk x hx _)
  rw [h]
  exact Φ.nf.bijective.comp ((weylSymbol_bijective x hpoly).comp Weyl.symbol_bijective)

end DifferentialFrame

end
