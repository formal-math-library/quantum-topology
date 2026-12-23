/-
The composite that defines the Serre automorphism in the Morita bicategory, as a relative tensor
product.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.Semilinear
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.SerreSquare

/-!
# The Serre composite as a relative tensor product

For bimodules `R : k ⟶ A ⊗ A'` and `E : A ⊗ A' ⟶ k` the composite that defines the Serre
automorphism of `A` is the relative tensor product `R ⊗_{A'} E`: it is spanned by the elements
`(r, e)`, with `(r · (1 ⊗ z), e) = (r, (1 ⊗ z) · e)`, and `A` acts by
`a · (r, e) = (r, (a ⊗ 1) · e)` and `(r, e) · b = (r · (b ⊗ 1), e)`.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.serreLift`: the linear map out of the composite given by a
  balanced bilinear map on `R` and `E`.

## Main statements

* `FurtherTheorems.FrobeniusTheories.lsmul_serreElt`,
  `FurtherTheorems.FrobeniusTheories.rsmul_serreElt`,
  `FurtherTheorems.FrobeniusTheories.serreElt_ext`.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k] {A A' : Alg2.{u} k} (R : of k k ⟶ tensorObj A A')
  (E : tensorObj A A' ⟶ of k k)

variable (A A') in
/-- The exchange `x ⊗ (y ⊗ z) ↦ y ⊗ (x ⊗ z)` of the first two factors of `A ⊗ (A ⊗ A')`. -/
abbrev exchange : (A.carrier ⊗[k] (A.carrier ⊗[k] A'.carrier)) ≃ₐ[k]
    (A.carrier ⊗[k] (A.carrier ⊗[k] A'.carrier)) :=
  (Algebra.TensorProduct.assoc k k k A.carrier A.carrier A'.carrier).symm.trans
    ((Algebra.TensorProduct.congr (Algebra.TensorProduct.comm k A.carrier A.carrier)
      AlgEquiv.refl).trans (Algebra.TensorProduct.assoc k k k A.carrier A.carrier A'.carrier))

/-- The last five factors of the Serre composite are `A ⊗ E`, up to the exchange. -/
def serreTailIso : SemilinearIso (A := tensorObj A (tensorObj A A'))
    (B := tensorObj A (tensorObj A A')) (C := A) (D := tensorObj A (of k k)) (exchange A A')
    (Algebra.TensorProduct.rid k k A.carrier).symm (serreTail E) (tensorHom (𝟙 A) E) :=
  (SemilinearIso.absorb (Coordinate.ofCompanion (A := tensorObj A (tensorObj A A'))
    (B := tensorObj (tensorObj A A) A')
    (Algebra.TensorProduct.assoc k k k A.carrier A.carrier A'.carrier).symm) _).trans
  ((SemilinearIso.absorb (Coordinate.tensor (Coordinate.ofCompanion (A := tensorObj A A)
    (B := tensorObj A A) (Algebra.TensorProduct.comm k A.carrier A.carrier))
    (Coordinate.id A')) _).trans
  ((SemilinearIso.absorb (Coordinate.ofCompanion (A := tensorObj (tensorObj A A) A')
    (B := tensorObj A (tensorObj A A'))
    (Algebra.TensorProduct.assoc k k k A.carrier A.carrier A'.carrier)) _).trans
  (SemilinearIso.absorbRight (Coordinate.ofCompanion (A := tensorObj A (of k k))
    (Algebra.TensorProduct.rid k k A.carrier)) _)))

variable (A) in
/-- The inverse right unitor is marked. -/
abbrev addUnitCoordinate : Coordinate (addUnit A) (Algebra.TensorProduct.rid k k A.carrier).symm :=
  Coordinate.ofCompanion (B := tensorObj A (of k k)) (Algebra.TensorProduct.rid k k A.carrier).symm

/-- The element of the Serre composite given by elements of `A ⊗ R` and `A ⊗ E`. -/
def serrePair : (tensorHom (𝟙 A) R).carrier →ₗ[k] (tensorHom (𝟙 A) E).carrier →ₗ[k]
    (serreComposite R E).carrier :=
  SemilinearIso.pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) R) (serreTailIso E)

/-- The bilinear map `(r, e) ↦ (r, e)` from `R` and `E` to the Serre composite. -/
def serreBilin : R.carrier →ₗ[k] E.carrier →ₗ[k] (serreComposite R E).carrier :=
  (serrePair R E).compl₁₂ (TensorProduct.mk k A.carrier R.carrier 1)
    (TensorProduct.mk k A.carrier E.carrier 1)

variable {R E}

theorem serreBilin_apply (r : R.carrier) (e : E.carrier) : serreBilin R E r e = serreElt r e :=
  rfl

theorem serrePair_rsmul_left (x y : A.carrier) (z : A'.carrier) (p : (tensorHom (𝟙 A) R).carrier)
    (q : (tensorHom (𝟙 A) E).carrier) :
    serrePair R E ((tensorHom (𝟙 A) R).str.rsmul (op (x ⊗ₜ[k] (y ⊗ₜ[k] z))) p) q =
      serrePair R E p ((tensorHom (𝟙 A) E).str.lsmul (y ⊗ₜ[k] (x ⊗ₜ[k] z)) q) :=
  SemilinearIso.pairMap_rsmul_left _ _ (serreTailIso E) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) p q

theorem rsmul_one_tmul (r : R.carrier) :
    R.str.rsmul (op ((1 : A.carrier) ⊗ₜ[k] (1 : A'.carrier))) r = r :=
  SemilinearIso.rsmul_one R r

theorem lsmul_one_tmul (e : E.carrier) :
    E.str.lsmul ((1 : A.carrier) ⊗ₜ[k] (1 : A'.carrier)) e = e :=
  SemilinearIso.lsmul_one E e

theorem serrePair_tmul (a b : A.carrier) (r : R.carrier) (e : E.carrier) :
    serrePair R E (a ⊗ₜ[k] r) (b ⊗ₜ[k] e) =
      serreElt (R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) r)
        (E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) e) := by
  have h₁ := serrePair_rsmul_left (R := R) (E := E) a (1 : A.carrier) (1 : A'.carrier)
    ((1 : A.carrier) ⊗ₜ[k] r) (b ⊗ₜ[k] e)
  have h₂ := serrePair_rsmul_left (R := R) (E := E) (1 : A.carrier) b (1 : A'.carrier)
    ((1 : A.carrier) ⊗ₜ[k] r) ((1 : A.carrier) ⊗ₜ[k] E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) e)
  rw [tensorHom_rsmul_tmul, tensorHom_lsmul_tmul, rsmul_one_tmul, id_rsmul_apply, id_lsmul_apply,
    unop_op, one_mul, one_mul] at h₁
  rw [tensorHom_rsmul_tmul, tensorHom_lsmul_tmul, lsmul_one_tmul, id_rsmul_apply, id_lsmul_apply,
    unop_op, one_mul, mul_one] at h₂
  exact h₁.trans h₂.symm

/-- The left action: `a · (r, e) = (r, (a ⊗ 1) · e)`. -/
theorem lsmul_serreElt (a : A.carrier) (r : R.carrier) (e : E.carrier) :
    (serreComposite R E).str.lsmul a (serreElt r e) =
      serreElt r (E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) e) := by
  refine (SemilinearIso.lsmul_pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) R) (serreTailIso E) a
    ((1 : A.carrier) ⊗ₜ[k] r) ((1 : A.carrier) ⊗ₜ[k] e)).trans ?_
  have h : (tensorHom (𝟙 A) R).str.lsmul ((Algebra.TensorProduct.rid k k A.carrier).symm a)
      ((1 : A.carrier) ⊗ₜ[k] r) = a ⊗ₜ[k] r := by
    show (a * 1) ⊗ₜ[k] R.str.lsmul (1 : k) r = _
    rw [mul_one, map_one, Module.End.one_apply]
  rw [h]
  exact (serrePair_tmul a 1 r e).trans (by rw [rsmul_one_tmul])

/-- The right action: `(r, e) · b = (r · (b ⊗ 1), e)`. -/
theorem rsmul_serreElt (b : A.carrier) (r : R.carrier) (e : E.carrier) :
    (serreComposite R E).str.rsmul (op b) (serreElt r e) =
      serreElt (R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) r) e := by
  refine (SemilinearIso.rsmul_pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) R) (serreTailIso E) b
    ((1 : A.carrier) ⊗ₜ[k] r) ((1 : A.carrier) ⊗ₜ[k] e)).trans ?_
  have h : (tensorHom (𝟙 A) E).str.rsmul (op ((Algebra.TensorProduct.rid k k A.carrier).symm b))
      ((1 : A.carrier) ⊗ₜ[k] e) = b ⊗ₜ[k] e := by
    show (1 * b) ⊗ₜ[k] E.str.rsmul (op (1 : k)) e = _
    rw [one_mul, op_one, map_one, Module.End.one_apply]
  rw [h]
  exact (serrePair_tmul 1 b r e).trans (by rw [lsmul_one_tmul])

/-- The elements are balanced: `(r · (1 ⊗ z), e) = (r, (1 ⊗ z) · e)`. -/
theorem serreElt_rsmul_right (z : A'.carrier) (r : R.carrier) (e : E.carrier) :
    (serreElt (R.str.rsmul (op ((1 : A.carrier) ⊗ₜ[k] z)) r) e : (serreComposite R E).carrier) =
      serreElt r (E.str.lsmul ((1 : A.carrier) ⊗ₜ[k] z) e) := by
  have h := serrePair_rsmul_left (R := R) (E := E) (1 : A.carrier) (1 : A.carrier) z
    ((1 : A.carrier) ⊗ₜ[k] r) ((1 : A.carrier) ⊗ₜ[k] e)
  rw [tensorHom_rsmul_tmul, tensorHom_lsmul_tmul, id_rsmul_apply, id_lsmul_apply,
    unop_op, one_mul] at h
  exact h

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Linear maps out of the Serre composite that agree on the elements `(r, e)` are equal. -/
theorem serreElt_ext {F G : (serreComposite R E).carrier →ₗ[k] V}
    (h : ∀ r e, F (serreElt r e) = G (serreElt r e)) : F = G :=
  SemilinearIso.pairMap_ext (addUnitCoordinate A) (tensorHom (𝟙 A) R) (serreTailIso E) fun x p =>
    LinearMap.congr_fun₂ (f := (serrePair R E).compr₂ F) (g := (serrePair R E).compr₂ G)
      (TensorProduct.ext' fun a r => TensorProduct.ext' fun b e => by
        show F (serrePair R E (a ⊗ₜ[k] r) (b ⊗ₜ[k] e)) = G (serrePair R E (a ⊗ₜ[k] r) (b ⊗ₜ[k] e))
        rw [serrePair_tmul, h]) x p

variable (κ : R.carrier →ₗ[k] E.carrier →ₗ[k] V)

/-- The bilinear map on `A ⊗ R` and `A ⊗ E` given by a bilinear map `κ` on `R` and `E`:
`(a ⊗ r, b ⊗ e) ↦ κ (r · (b ⊗ 1), (a ⊗ 1) · e)`. -/
def serreLiftAux :
    (tensorHom (𝟙 A) R).carrier →ₗ[k] (tensorHom (𝟙 A) E).carrier →ₗ[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun (a : A.carrier) (r : R.carrier) =>
    TensorProduct.lift (LinearMap.mk₂ k (fun (b : A.carrier) (e : E.carrier) =>
      κ (R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) r) (E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) e))
      (fun _ _ _ => by simp [TensorProduct.add_tmul])
      (fun _ _ _ => by simp [← TensorProduct.smul_tmul']) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)))
    (fun _ _ _ => by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ => by ext; simp [← TensorProduct.smul_tmul']) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp))

theorem serreLiftAux_tmul (a b : A.carrier) (r : R.carrier) (e : E.carrier) :
    serreLiftAux κ (a ⊗ₜ[k] r) (b ⊗ₜ[k] e) =
      κ (R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) r)
        (E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) e) :=
  rfl

variable (hκ : ∀ z r e, κ (R.str.rsmul (op ((1 : A.carrier) ⊗ₜ[k] z)) r) e =
  κ r (E.str.lsmul ((1 : A.carrier) ⊗ₜ[k] z) e))

include hκ in
theorem serreLiftAux_balanced_tmul (x y : A.carrier) (z : A'.carrier) (a b : A.carrier)
    (r : R.carrier) (e : E.carrier) :
    serreLiftAux κ ((tensorHom (𝟙 A) R).str.rsmul (op (x ⊗ₜ[k] (y ⊗ₜ[k] z))) (a ⊗ₜ[k] r))
        (b ⊗ₜ[k] e) =
      serreLiftAux κ (a ⊗ₜ[k] r) ((tensorHom (𝟙 A) E).str.lsmul
        (exchange A A' (x ⊗ₜ[k] (y ⊗ₜ[k] z))) (b ⊗ₜ[k] e)) := by
  show κ (R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) (R.str.rsmul (op (y ⊗ₜ[k] z)) r))
      (E.str.lsmul ((a * x) ⊗ₜ[k] (1 : A'.carrier)) e) =
    κ (R.str.rsmul (op ((y * b) ⊗ₜ[k] (1 : A'.carrier))) r)
      (E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) (E.str.lsmul (x ⊗ₜ[k] z) e))
  have h₁ : R.str.rsmul (op (b ⊗ₜ[k] (1 : A'.carrier))) (R.str.rsmul (op (y ⊗ₜ[k] z)) r) =
      R.str.rsmul (op ((1 : A.carrier) ⊗ₜ[k] z))
        (R.str.rsmul (op ((y * b) ⊗ₜ[k] (1 : A'.carrier))) r) := by
    rw [← Module.End.mul_apply, ← map_mul, ← op_mul, ← Module.End.mul_apply, ← map_mul, ← op_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      mul_one]
  have h₂ : E.str.lsmul (a ⊗ₜ[k] (1 : A'.carrier)) (E.str.lsmul (x ⊗ₜ[k] z) e) =
      E.str.lsmul ((1 : A.carrier) ⊗ₜ[k] z) (E.str.lsmul ((a * x) ⊗ₜ[k] (1 : A'.carrier)) e) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      one_mul]
  rw [h₁, h₂, hκ]

include hκ in
theorem serreLiftAux_balanced (c : A.carrier ⊗[k] (A.carrier ⊗[k] A'.carrier))
    (x : (tensorHom (𝟙 A) R).carrier) (p : (tensorHom (𝟙 A) E).carrier) :
    serreLiftAux κ ((tensorHom (𝟙 A) R).str.rsmul (op c) x) p =
      serreLiftAux κ x ((tensorHom (𝟙 A) E).str.lsmul (exchange A A' c) p) :=
  balanced_of_tmul (U := A) (V := A) (W := A') (M := 𝟙 A) (N := R) (M' := 𝟙 A) (N' := E) (C := A)
    (D := tensorObj A A') (e := exchange A A') (β := serreLiftAux κ)
    (fun x y z a r b e => serreLiftAux_balanced_tmul κ hκ x y z a b r e) c x p

/-- The linear map out of the Serre composite given by a bilinear map on `R` and `E` that is
balanced over `A'`. -/
def serreLift : (serreComposite R E).carrier →ₗ[k] V :=
  SemilinearIso.liftPair (addUnitCoordinate A) (tensorHom (𝟙 A) R) (serreTailIso E)
    (serreLiftAux κ) (serreLiftAux_balanced κ hκ)

theorem serreLift_serreElt (r : R.carrier) (e : E.carrier) :
    serreLift κ hκ (serreElt r e) = κ r e := by
  refine (SemilinearIso.liftPair_pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) R)
    (serreTailIso E) (serreLiftAux κ) (serreLiftAux_balanced κ hκ) ((1 : A.carrier) ⊗ₜ[k] r)
    ((1 : A.carrier) ⊗ₜ[k] e)).trans ?_
  exact (serreLiftAux_tmul κ 1 1 r e).trans (by rw [rsmul_one_tmul, lsmul_one_tmul])

end Lift

end FurtherTheorems.FrobeniusTheories
