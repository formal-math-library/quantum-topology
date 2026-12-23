/-
Every algebra is dualizable in the Morita bicategory, with its opposite algebra as dual.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.SerreElement

/-!
# The dual of an algebra in the Morita bicategory

Let `A` be an algebra over a commutative ring `k`. The algebra `A` itself is an
`(A ⊗ Aᵒᵖ, k)`-bimodule, the evaluation, and a `(k, Aᵒᵖ ⊗ A)`-bimodule, the coevaluation. The two
cusp composites are isomorphic to the identities of `A` and `Aᵒᵖ` by multiplying out.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.stdEv A`, `FurtherTheorems.FrobeniusTheories.stdCoev A`: the
  evaluation and the coevaluation.
* `FurtherTheorems.FrobeniusTheories.stdPair A`: the dual pair of `A` and `Aᵒᵖ`.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The right action of the ground ring on a module. -/
def scalarRight (X : Type u) [AddCommGroup X] [Module k X] : kᵐᵒᵖ →ₐ[k] Module.End k X :=
  (Algebra.ofId k (Module.End k X)).comp (AlgEquiv.toOpposite k k).symm.toAlgHom

variable (A : Alg2.{u} k)

/-- The opposite algebra. -/
abbrev opAlg : Alg2.{u} k :=
  of k A.carrierᵐᵒᵖ

/-- The evaluation of `A` against its opposite algebra: the `(A ⊗ Aᵒᵖ, k)`-bimodule `A`, with
`(a ⊗ b) · x = a * x * b`. -/
def stdEv : tensorObj A (opAlg A) ⟶ of k k :=
  BimoduleCat.of (X := A.carrier)
    { lsmul := Algebra.TensorProduct.lift (regular k A.carrier).lsmul (regular k A.carrier).rsmul
        fun a b => LinearMap.ext fun x => (regular k A.carrier).lsmul_rsmul a b x
      rsmul := scalarRight A.carrier
      lsmul_rsmul := fun _ r x => map_smul _ r.unop x }

/-- The right action of `Aᵒᵖ ⊗ A` on `A`: `x · (a ⊗ b) = a * x * b`. -/
def coevAction : (A.carrierᵐᵒᵖ ⊗[k] A.carrier)ᵐᵒᵖ →ₐ[k] Module.End k A.carrier :=
  (Algebra.TensorProduct.lift
    ((regular k A.carrier).lsmul.comp (AlgEquiv.opOp k A.carrier).symm.toAlgHom)
    (regular k A.carrier).rsmul fun a b => LinearMap.ext fun x =>
      (regular k A.carrier).lsmul_rsmul a.unop.unop b x).comp
    (Algebra.TensorProduct.opAlgEquiv k k A.carrierᵐᵒᵖ A.carrier).symm.toAlgHom

/-- The coevaluation of `A` against its opposite algebra: the `(k, Aᵒᵖ ⊗ A)`-bimodule `A`. -/
def stdCoev : of k k ⟶ tensorObj (opAlg A) A :=
  BimoduleCat.of (X := A.carrier)
    { lsmul := Algebra.ofId k (Module.End k A.carrier)
      rsmul := coevAction A
      lsmul_rsmul := fun (r : k) b x => (map_smul (coevAction A b) r x).symm }

/-- The left unitor `k ⊗ A ⟶ A`. -/
abbrev dropUnitLeft : tensorObj (of k k) A ⟶ A :=
  companion (A := tensorObj (of k k) A) (Algebra.TensorProduct.lid k A.carrier)

/-- The inverse left unitor `A ⟶ k ⊗ A`. -/
abbrev addUnitLeft : A ⟶ tensorObj (of k k) A :=
  companion (B := tensorObj (of k k) A) (Algebra.TensorProduct.lid k A.carrier).symm

/-! ### The left cusp -/

/-- The last three factors of the left cusp composite. -/
abbrev leftTail : tensorObj A (tensorObj (opAlg A) A) ⟶ A :=
  groupLeft A (opAlg A) A ≫ tensorHom (stdEv A) (𝟙 A) ≫ dropUnitLeft A

/-- The left cusp composite `A ⟶ A`. -/
abbrev leftCusp : A ⟶ A :=
  addUnit A ≫ tensorHom (𝟙 A) (stdCoev A) ≫ leftTail A

/-- The last three factors of the left cusp composite are `ev ⊗ A`. -/
def leftTailIso : SemilinearIso (A := tensorObj A (tensorObj (opAlg A) A))
    (B := tensorObj (tensorObj A (opAlg A)) A) (C := A) (D := tensorObj (of k k) A)
    (Algebra.TensorProduct.assoc k k k A.carrier A.carrierᵐᵒᵖ A.carrier).symm
    (Algebra.TensorProduct.lid k A.carrier).symm (leftTail A) (tensorHom (stdEv A) (𝟙 A)) :=
  (SemilinearIso.absorb (Coordinate.ofCompanion (A := tensorObj A (tensorObj (opAlg A) A))
    (B := tensorObj (tensorObj A (opAlg A)) A)
    (Algebra.TensorProduct.assoc k k k A.carrier A.carrierᵐᵒᵖ A.carrier).symm) _).trans
  (SemilinearIso.absorbRight (Coordinate.ofCompanion (A := tensorObj (of k k) A)
    (Algebra.TensorProduct.lid k A.carrier)) _)

/-- The pairing `(a ⊗ c, p ⊗ q) ↦ a * p * c * q`. -/
def leftCuspPairing :
    A.carrier ⊗[k] A.carrier →ₗ[k] A.carrier ⊗[k] A.carrier →ₗ[k] A.carrier :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a c => TensorProduct.lift
    (LinearMap.mk₂ k (fun p q => a * p * c * q) (fun _ _ _ => by simp [mul_add, add_mul])
      (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)))
    (fun _ _ _ => by ext; simp [add_mul]) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp [mul_add, add_mul]) (fun _ _ _ => by ext; simp))

theorem leftCuspPairing_balanced (w : A.carrier ⊗[k] (A.carrierᵐᵒᵖ ⊗[k] A.carrier))
    (x : (tensorHom (𝟙 A) (stdCoev A)).carrier) (y : (tensorHom (stdEv A) (𝟙 A)).carrier) :
    leftCuspPairing A ((tensorHom (𝟙 A) (stdCoev A)).str.rsmul (op w) x) y =
      leftCuspPairing A x ((tensorHom (stdEv A) (𝟙 A)).str.lsmul
        ((Algebra.TensorProduct.assoc k k k A.carrier A.carrierᵐᵒᵖ A.carrier).symm w) y) :=
  balanced_of_tmul (U := A) (V := opAlg A) (W := A) (M := 𝟙 A) (N := stdCoev A) (M' := stdEv A)
    (N' := 𝟙 A) (C := tensorObj A (opAlg A)) (D := A)
    (e := (Algebra.TensorProduct.assoc k k k A.carrier A.carrierᵐᵒᵖ A.carrier).symm)
    (β := leftCuspPairing A)
    (fun (u : A.carrier) (v : A.carrierᵐᵒᵖ) (z a c p q : A.carrier) => by
      show (a * u) * p * (v.unop * (c * z)) * q = a * (u * (p * v.unop)) * c * (z * q)
      simp only [mul_assoc]) w x y

/-- The element of the left cusp composite given by elements of `A ⊗ coev` and `ev ⊗ A`. -/
abbrev leftPair :
    A.carrier ⊗[k] A.carrier →ₗ[k] A.carrier ⊗[k] A.carrier →ₗ[k] (leftCusp A).carrier :=
  SemilinearIso.pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) (stdCoev A)) (leftTailIso A)

theorem leftPair_move (u v w a c p q : A.carrier) :
    leftPair A ((a * u) ⊗ₜ[k] (v * (c * w))) (p ⊗ₜ[k] q) =
      leftPair A (a ⊗ₜ[k] c) ((u * (p * v)) ⊗ₜ[k] (w * q)) :=
  SemilinearIso.pairMap_rsmul_left (addUnitCoordinate A) (tensorHom (𝟙 A) (stdCoev A))
    (leftTailIso A) (u ⊗ₜ[k] (op v ⊗ₜ[k] w)) (a ⊗ₜ[k] c) (p ⊗ₜ[k] q)

theorem lsmul_leftPair (b a c : A.carrier) (p : A.carrier ⊗[k] A.carrier) :
    (leftCusp A).str.lsmul b (leftPair A (a ⊗ₜ[k] c) p) = leftPair A ((b * a) ⊗ₜ[k] c) p :=
  (SemilinearIso.lsmul_pairMap (addUnitCoordinate A) (tensorHom (𝟙 A) (stdCoev A)) (leftTailIso A)
    b (a ⊗ₜ[k] c) p).trans (congrArg (fun z => leftPair A z p) (by
      show (b * a) ⊗ₜ[k] ((1 : k) • c) = _
      rw [one_smul]))

theorem leftPair_tmul (a c p q : A.carrier) :
    leftPair A (a ⊗ₜ[k] c) (p ⊗ₜ[k] q) =
      (leftCusp A).str.lsmul (a * p * c * q) (leftPair A (1 ⊗ₜ[k] 1) (1 ⊗ₜ[k] 1)) := by
  have h₁ := leftPair_move A a c 1 1 1 p q
  have h₂ := leftPair_move A (a * (p * c)) 1 q 1 1 1 1
  have h₃ := leftPair_move A (a * (p * c)) q 1 1 1 1 1
  have h₄ := leftPair_move A (a * (p * c) * q) 1 1 1 1 1 1
  simp only [one_mul, mul_one] at h₁ h₂ h₃ h₄
  rw [lsmul_leftPair, mul_one, h₁, ← h₂, h₃, ← h₄]
  simp only [mul_assoc]

/-- The left cusp isomorphism, which multiplies out. -/
def leftCuspIso : leftCusp A ≅ 𝟙 A :=
  isoIdOfPair (addUnitCoordinate A) (tensorHom (𝟙 A) (stdCoev A)) (leftTailIso A)
    (leftCuspPairing A) (leftCuspPairing_balanced A)
    (fun b => LinearMap.congr_fun₂
      (f := leftCuspPairing A ∘ₗ (tensorHom (𝟙 A) (stdCoev A)).str.lsmul
        ((Algebra.TensorProduct.rid k k A.carrier).symm b))
      (g := (leftCuspPairing A).compr₂ (LinearMap.mulLeft k b))
      (TensorProduct.ext' fun (a c : A.carrier) => TensorProduct.ext' fun (p q : A.carrier) => by
        show b * a * p * ((1 : k) • c) * q = b * (a * p * c * q)
        simp only [one_smul, mul_assoc]))
    (fun b => LinearMap.congr_fun₂
      (f := (leftCuspPairing A).compl₂ ((tensorHom (stdEv A) (𝟙 A)).str.rsmul
        (op ((Algebra.TensorProduct.lid k A.carrier).symm b))))
      (g := (leftCuspPairing A).compr₂ (LinearMap.mulRight k b))
      (TensorProduct.ext' fun (a c : A.carrier) => TensorProduct.ext' fun (p q : A.carrier) => by
        show a * ((1 : k) • p) * c * (q * b) = a * p * c * q * b
        simp only [one_smul, mul_assoc]))
    ((1 : A.carrier) ⊗ₜ[k] (1 : A.carrier)) ((1 : A.carrier) ⊗ₜ[k] (1 : A.carrier))
    (by show (1 : A.carrier) * 1 * 1 * 1 = 1; simp only [mul_one])
    (LinearMap.congr_fun₂ (f := leftPair A)
      (g := (leftCuspPairing A).compr₂ ((leftCusp A).str.lsmul.toLinearMap.flip
        (leftPair A (1 ⊗ₜ[k] 1) (1 ⊗ₜ[k] 1))))
      (TensorProduct.ext' fun a c => TensorProduct.ext' fun p q => leftPair_tmul A a c p q))

/-! ### The right cusp -/

/-- The last three factors of the right cusp composite. -/
abbrev rightTail : tensorObj (tensorObj (opAlg A) A) (opAlg A) ⟶ opAlg A :=
  groupRight (opAlg A) A (opAlg A) ≫ tensorHom (𝟙 (opAlg A)) (stdEv A) ≫ dropUnit (opAlg A)

/-- The right cusp composite `Aᵒᵖ ⟶ Aᵒᵖ`. -/
abbrev rightCusp : opAlg A ⟶ opAlg A :=
  addUnitLeft (opAlg A) ≫ tensorHom (stdCoev A) (𝟙 (opAlg A)) ≫ rightTail A

/-- The last three factors of the right cusp composite are `Aᵒᵖ ⊗ ev`. -/
def rightTailIso : SemilinearIso (A := tensorObj (tensorObj (opAlg A) A) (opAlg A))
    (B := tensorObj (opAlg A) (tensorObj A (opAlg A))) (C := opAlg A)
    (D := tensorObj (opAlg A) (of k k))
    (Algebra.TensorProduct.assoc k k k A.carrierᵐᵒᵖ A.carrier A.carrierᵐᵒᵖ)
    (Algebra.TensorProduct.rid k k A.carrierᵐᵒᵖ).symm (rightTail A)
    (tensorHom (𝟙 (opAlg A)) (stdEv A)) :=
  (SemilinearIso.absorb (Coordinate.ofCompanion (A := tensorObj (tensorObj (opAlg A) A) (opAlg A))
    (B := tensorObj (opAlg A) (tensorObj A (opAlg A)))
    (Algebra.TensorProduct.assoc k k k A.carrierᵐᵒᵖ A.carrier A.carrierᵐᵒᵖ)) _).trans
  (SemilinearIso.absorbRight (Coordinate.ofCompanion (A := tensorObj (opAlg A) (of k k))
    (B := opAlg A) (Algebra.TensorProduct.rid k k A.carrierᵐᵒᵖ)) _)

/-- The inverse left unitor is marked. -/
abbrev addUnitLeftCoordinate :
    Coordinate (addUnitLeft A) (Algebra.TensorProduct.lid k A.carrier).symm :=
  Coordinate.ofCompanion (B := tensorObj (of k k) A) (Algebra.TensorProduct.lid k A.carrier).symm

/-- The pairing `(c ⊗ y, z ⊗ p) ↦ z * c * p * y`, with `y` and `z` in the opposite algebra. -/
def rightCuspPairing :
    A.carrier ⊗[k] A.carrierᵐᵒᵖ →ₗ[k] A.carrierᵐᵒᵖ ⊗[k] A.carrier →ₗ[k] A.carrierᵐᵒᵖ :=
  TensorProduct.lift (LinearMap.mk₂ k (fun c y => TensorProduct.lift
    (LinearMap.mk₂ k (fun z p => op (z.unop * c * p * y.unop)) (fun _ _ _ => by simp [add_mul])
      (fun _ _ _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]) (fun _ _ _ => by simp)))
    (fun _ _ _ => by ext; simp [add_mul, mul_add]) (fun _ _ _ => by ext; simp)
    (fun _ _ _ => by ext; simp [mul_add]) (fun _ _ _ => by ext; simp))

theorem rightCuspPairing_balanced (w : (A.carrierᵐᵒᵖ ⊗[k] A.carrier) ⊗[k] A.carrierᵐᵒᵖ)
    (x : (tensorHom (stdCoev A) (𝟙 (opAlg A))).carrier)
    (y : (tensorHom (𝟙 (opAlg A)) (stdEv A)).carrier) :
    rightCuspPairing A ((tensorHom (stdCoev A) (𝟙 (opAlg A))).str.rsmul (op w) x) y =
      rightCuspPairing A x ((tensorHom (𝟙 (opAlg A)) (stdEv A)).str.lsmul
        ((Algebra.TensorProduct.assoc k k k A.carrierᵐᵒᵖ A.carrier A.carrierᵐᵒᵖ) w) y) :=
  balanced_of_tmul' (U := opAlg A) (V := A) (W := opAlg A) (N := 𝟙 (opAlg A)) (M := stdCoev A)
    (N' := stdEv A) (M' := 𝟙 (opAlg A)) (D := tensorObj A (opAlg A)) (C := opAlg A)
    (e := Algebra.TensorProduct.assoc k k k A.carrierᵐᵒᵖ A.carrier A.carrierᵐᵒᵖ)
    (β := rightCuspPairing A)
    (fun (u : A.carrierᵐᵒᵖ) (v : A.carrier) (w : A.carrierᵐᵒᵖ) (c : A.carrier)
        (y z : A.carrierᵐᵒᵖ) (p : A.carrier) => by
      show op (z.unop * (u.unop * (c * v)) * p * (w.unop * y.unop)) =
        op ((z.unop * u.unop) * c * (v * (p * w.unop)) * y.unop)
      simp only [mul_assoc]) w x y

/-- The element of the right cusp composite given by elements of `coev ⊗ Aᵒᵖ` and `Aᵒᵖ ⊗ ev`. -/
abbrev rightPair :
    A.carrier ⊗[k] A.carrierᵐᵒᵖ →ₗ[k] A.carrierᵐᵒᵖ ⊗[k] A.carrier →ₗ[k] (rightCusp A).carrier :=
  SemilinearIso.pairMap (addUnitLeftCoordinate (opAlg A)) (tensorHom (stdCoev A) (𝟙 (opAlg A)))
    (rightTailIso A)

theorem rightPair_move (u v w c y z p : A.carrier) :
    rightPair A ((u * (c * v)) ⊗ₜ[k] op (w * y)) (op z ⊗ₜ[k] p) =
      rightPair A (c ⊗ₜ[k] op y) (op (z * u) ⊗ₜ[k] (v * (p * w))) :=
  SemilinearIso.pairMap_rsmul_left (addUnitLeftCoordinate (opAlg A))
    (tensorHom (stdCoev A) (𝟙 (opAlg A))) (rightTailIso A) ((op u ⊗ₜ[k] v) ⊗ₜ[k] op w)
    (c ⊗ₜ[k] op y) (op z ⊗ₜ[k] p)

theorem lsmul_rightPair (b c y : A.carrier) (p : A.carrierᵐᵒᵖ ⊗[k] A.carrier) :
    (rightCusp A).str.lsmul (op b) (rightPair A (c ⊗ₜ[k] op y) p) =
      rightPair A (c ⊗ₜ[k] op (y * b)) p :=
  (SemilinearIso.lsmul_pairMap (addUnitLeftCoordinate (opAlg A))
    (tensorHom (stdCoev A) (𝟙 (opAlg A))) (rightTailIso A) (op b) (c ⊗ₜ[k] op y) p).trans
    (congrArg (fun z => rightPair A z p) (by
      show ((1 : k) • c) ⊗ₜ[k] op (y * b) = _
      rw [one_smul]))

theorem rightPair_tmul (c y z p : A.carrier) :
    rightPair A (c ⊗ₜ[k] op y) (op z ⊗ₜ[k] p) =
      (rightCusp A).str.lsmul (op (z * c * p * y))
        (rightPair A (1 ⊗ₜ[k] op 1) (op 1 ⊗ₜ[k] 1)) := by
  have h₁ := rightPair_move A 1 c y 1 1 z p
  have h₂ := rightPair_move A z 1 1 1 1 1 (c * (p * y))
  have h₃ := rightPair_move A 1 z 1 1 1 1 (c * (p * y))
  have h₄ := rightPair_move A 1 1 (z * (c * (p * y))) 1 1 1 1
  simp only [one_mul, mul_one] at h₁ h₂ h₃ h₄
  rw [lsmul_rightPair, one_mul, h₁, ← h₂, h₃, ← h₄]
  simp only [mul_assoc]

/-- The right cusp isomorphism, which multiplies out. -/
def rightCuspIso : rightCusp A ≅ 𝟙 (opAlg A) :=
  isoIdOfPair (addUnitLeftCoordinate (opAlg A)) (tensorHom (stdCoev A) (𝟙 (opAlg A)))
    (rightTailIso A) (rightCuspPairing A) (rightCuspPairing_balanced A)
    (fun b => LinearMap.congr_fun₂
      (f := rightCuspPairing A ∘ₗ (tensorHom (stdCoev A) (𝟙 (opAlg A))).str.lsmul
        ((Algebra.TensorProduct.lid k A.carrierᵐᵒᵖ).symm b))
      (g := (rightCuspPairing A).compr₂ (LinearMap.mulLeft k b))
      (TensorProduct.ext' fun (c : A.carrier) (y : A.carrierᵐᵒᵖ) =>
        TensorProduct.ext' fun (z : A.carrierᵐᵒᵖ) (p : A.carrier) => by
          show op (z.unop * ((1 : k) • c) * p * (y.unop * b.unop)) =
            op ((z.unop * c * p * y.unop) * b.unop)
          simp only [one_smul, mul_assoc]))
    (fun b => LinearMap.congr_fun₂
      (f := (rightCuspPairing A).compl₂ ((tensorHom (𝟙 (opAlg A)) (stdEv A)).str.rsmul
        (op ((Algebra.TensorProduct.rid k k A.carrierᵐᵒᵖ).symm b))))
      (g := (rightCuspPairing A).compr₂ (LinearMap.mulRight k b))
      (TensorProduct.ext' fun (c : A.carrier) (y : A.carrierᵐᵒᵖ) =>
        TensorProduct.ext' fun (z : A.carrierᵐᵒᵖ) (p : A.carrier) => by
          show op ((b.unop * z.unop) * c * ((1 : k) • p) * y.unop) =
            op (b.unop * (z.unop * c * p * y.unop))
          simp only [one_smul, mul_assoc]))
    ((1 : A.carrier) ⊗ₜ[k] op (1 : A.carrier)) (op (1 : A.carrier) ⊗ₜ[k] (1 : A.carrier))
    (by show op ((1 : A.carrier) * 1 * 1 * 1) = 1; simp only [mul_one, op_one])
    (LinearMap.congr_fun₂ (f := rightPair A)
      (g := (rightCuspPairing A).compr₂ ((rightCusp A).str.lsmul.toLinearMap.flip
        (rightPair A (1 ⊗ₜ[k] op 1) (op 1 ⊗ₜ[k] 1))))
      (TensorProduct.ext' fun c y => TensorProduct.ext' fun z p =>
        rightPair_tmul A c y.unop z.unop p))

/-- The dual pair of an algebra and its opposite algebra in the Morita bicategory. -/
def stdPair : (symMonBicat k).monoidal.DualPair where
  left := A
  right := opAlg A
  ev := stdEv A
  coev := stdCoev A
  cuspLeft := leftCuspIso A
  cuspRight := rightCuspIso A

end FurtherTheorems.FrobeniusTheories
