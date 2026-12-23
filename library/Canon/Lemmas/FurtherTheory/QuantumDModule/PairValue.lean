/-
Values of the crossed pair of fusion families on two copies of a Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.InsertedRMatrix
import Canon.Lemmas.FurtherTheory.QuantumDModule.RegularPair
import Canon.Lemmas.QuantumGroup.QuantumDModule.CounitLeg

/-!
# Values of the crossed pair on `U ⊗ U`

Let `A_V`, `B_W` be the crossed pair of fusion families over `End (U ⊗ U)`. The counit of the value
of `A₁ R B₂` at `h ⊗ g` is `R ∑ ρ(b) (ρ_V h ⊗ ρ_W g) ρ(a)`, `R = ∑ a ⊗ b`
(`counitValuePair_crossed`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion QuantumDModule

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section Value

variable (E : Type*) [AddCommGroup E] [Module k E]

/-- The counit of the value of a matrix over `End U` at an element. -/
def counitValue (h : U) : Module.End k E ⊗[k] Module.End k U →ₗ[k] Module.End k E :=
  (counitLeg E).toLinearMap ∘ₗ evalMatrix _ h

/-- The counit of the value of a matrix over `End (U ⊗ U)` at an element. -/
def counitValuePair :
    U ⊗[k] U →ₗ[k] Module.End k E ⊗[k] Module.End k (U ⊗[k] U) →ₗ[k] Module.End k E :=
  LinearMap.compr₂ ((LinearMap.lTensorHom (Module.End k E)) ∘ₗ
    (LinearMap.llcomp k _ _ _ (LinearMap.mul' k k ∘ₗ TensorProduct.map (Coalgebra.counit (A := U))
      (Coalgebra.counit (A := U)))) ∘ₗ LinearMap.applyₗ)
    (TensorProduct.rid k (Module.End k E)).toLinearMap

theorem counitValuePair_tmul (m : U ⊗[k] U) (f : Module.End k E) (e : Module.End k (U ⊗[k] U)) :
    counitValuePair E m (f ⊗ₜ[k] e) = LinearMap.mul' k k (TensorProduct.map
      (Coalgebra.counit (A := U)) (Coalgebra.counit (A := U)) (e m)) • f := by
  simp [counitValuePair]

variable {E}

theorem counitValuePair_mul (h g : U) (s t : Module.End k E ⊗[k] Module.End k U) :
    counitValuePair E (h ⊗ₜ[k] g) (onEntries (Module.End.rTensorAlgHom k U U) E s *
        onEntries (Module.End.lTensorAlgHom k U U) E t) =
      counitValue E h s * counitValue E g t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul f e =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul f' e' =>
      have h' : (Module.End.rTensorAlgHom k U U e * Module.End.lTensorAlgHom k U U e') (h ⊗ₜ[k] g) =
          e h ⊗ₜ[k] e' g := rfl
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, counitValuePair_tmul, h']
      simp [counitValue, smul_smul, mul_comm]

end Value

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (V W : Hopf.FDRep k U) (hV : 𝓡.category V)
  (hW : 𝓡.category W)

/-- Operators on the two factors of `U ⊗ U` commute. -/
theorem commute_rTensor_lTensor (e f : Module.End k U) :
    Commute (Module.End.rTensorAlgHom k U U e) (Module.End.lTensorAlgHom k U U f) :=
  TensorProduct.ext' fun _ _ => rfl

theorem counitLeg_legs {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] :
    (∀ t : Module.End k V ⊗[k] U, counitLeg (V ⊗[k] W) (firstLeg k V W U t) =
        LinearMap.rTensor W (counitLeg V t)) ∧
      ∀ t : Module.End k W ⊗[k] U, counitLeg (V ⊗[k] W) (secondLeg k V W U t) =
        LinearMap.lTensor V (counitLeg W t) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u => simp [firstLeg_tmul, LinearMap.rTensor_smul]
    | add p q hp hq => simp only [map_add, hp, hq, LinearMap.rTensor_add]
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u => simp [secondLeg_tmul, LinearMap.lTensor_smul]
    | add p q hp hq => simp only [map_add, hp, hq, LinearMap.lTensor_add]

/-- The counit on the last leg of the diagonal action. -/
theorem counitLeg_diagOn (h : U) : counitLeg V.V (diagOn V h) = V.ρ h := by
  have e : ∀ t : U ⊗[k] U, counitLeg V.V (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) =
      V.ρ (TensorProduct.rid k U ((Coalgebra.counit (R := k)).lTensor U t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  exact (e (Coalgebra.comul h)).trans (by
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul])

/-- The value of `P₁` times `R₂₁` on the second factor. -/
theorem counitValue_regularDiag_lMinus (h : U) :
    counitValue (V.V ⊗[k] W.V) h (firstLeg k V.V W.V _ (regularDiag 𝓡 V hV) *
        secondLeg k V.V W.V _ (onEntries (Algebra.lmul k U) W.V (𝓡.lMinus W hW).val)) =
      (𝓡.rMatrix V W hV hW).val * LinearMap.rTensor W.V (V.ρ h) := by
  have e := congrArg (conjLeg _ (TensorProduct.comm k W.V V.V))
    (move_of_diagHom 𝓡 W hW hV (diagHom_mul_regularDiag 𝓡 V hV)).2
  simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, conjLeg_tmul,
    conj_comm_rMatrixSwap] at e
  have e₁ : ∀ t : Module.End k V.V ⊗[k] Module.End k U, evalMatrix _ h (firstLeg k V.V W.V _ t) =
      firstLeg k V.V W.V U (evalMatrix _ h t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => simp [firstLeg_tmul]
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [← e, ← map_id_secondLeg, ← map_id_tmul_one (Algebra.lmul k U), ← map_mul, counitValue,
    LinearMap.comp_apply, evalMatrix_lmul_mul, e₁, evalMatrix_regularDiag]
  simp only [AlgHom.toLinearMap_apply, map_mul, (counitLeg_legs).1, (counitLeg_legs).2,
    map_counit_lMinus, counitLeg_diagOn, counitLeg_tmul, Bialgebra.counit_one, one_smul,
    Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.rTensor_id]
  rfl

/-- The value of `Q₁ P₂`. -/
theorem counitValue_regularTurn_regularDiag (h : U) :
    counitValue (V.V ⊗[k] W.V) h (firstLeg k V.V W.V _ (regularTurn 𝓡 V hV) *
        secondLeg k V.V W.V _ (regularDiag 𝓡 W hW)) = LinearMap.lTensor V.V (W.ρ h) := by
  have e : counitLeg V.V ((𝓡.lPlus V hV)⁻¹).val = 1 := by
    have h := congrArg (counitLeg V.V) ((𝓡.lPlus V hV).mul_inv)
    rwa [map_mul, map_counit_lPlus, one_mul, map_one] at h
  rw [counitValue, LinearMap.comp_apply, evalMatrix_regularTurn_mul, evalMatrix_regularDiag]
  simp only [AlgHom.toLinearMap_apply, map_mul, (counitLeg_legs).1, (counitLeg_legs).2,
    map_counit_lMinus, counitLeg_diagOn, e, Module.End.one_eq_id, LinearMap.lTensor_id,
    LinearMap.rTensor_id]
  rfl

/-- **The value of the product of the two diagonal families** is `R` times the action of
`U ⊗ U`. -/
theorem counitValuePair_diag (m : U ⊗[k] U) :
    counitValuePair (V.V ⊗[k] W.V) m
        (firstLeg k V.V W.V _ (pairDiagA (Module.End.rTensorAlgHom k U U)
            (Module.End.lTensorAlgHom k U U) 𝓡 V hV) *
          secondLeg k V.V W.V _ (pairDiagB (Module.End.rTensorAlgHom k U U)
            (Module.End.lTensorAlgHom k U U) 𝓡 W hW)) =
      (𝓡.rMatrix V W hV hW).val * pairAction V W m := by
  have h := commute_legs (φ := Module.End.lTensorAlgHom k U U)
    (ψ := (Module.End.rTensorAlgHom k U U).comp (Algebra.lmul k U)) (V := V.V) (W := W.V)
    fun y z => (commute_rTensor_lTensor (Algebra.lmul k U z) y).symm
  rw [pairDiagA, pairDiagB, map_mul (firstLeg k V.V W.V _), map_mul (secondLeg k V.V W.V _),
    (h _ _).mul_mul_mul_comm, ← onEntries_onEntries, ← map_id_firstLeg, ← map_id_firstLeg,
    ← map_id_secondLeg (Module.End.rTensorAlgHom k U U),
    ← map_id_secondLeg (Module.End.lTensorAlgHom k U U),
    ← map_mul (onEntries (Module.End.rTensorAlgHom k U U) _),
    ← map_mul (onEntries (Module.End.lTensorAlgHom k U U) _)]
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [counitValuePair_mul, counitValue_regularDiag_lMinus, counitValue_regularTurn_regularDiag,
      mul_assoc, pairAction_tmul]
    exact congrArg (_ * ·) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, mul_add]

/-- The diagonal action on `U ⊗ U` is by left multiplication. -/
theorem diagPair_apply (u : U) (m : U ⊗[k] U) :
    diagPair commute_rTensor_lTensor u m = Coalgebra.comul (R := k) u * m := by
  have e : ∀ (f g : U →ₐ[k] Module.End k (U ⊗[k] U)) (h : ∀ a b, Commute (f a) (g b))
      (_ : ∀ a b c d, f a (g b (c ⊗ₜ[k] d)) = (a * c) ⊗ₜ[k] (b * d)) (t : U ⊗[k] U),
      Algebra.TensorProduct.lift f g h t m = t * m := fun f g h hfg t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, LinearMap.add_apply, hp, hq]
    | tmul a b =>
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => rw [map_add, hp, hq, mul_add]
      | tmul c d =>
        rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← hfg]
        rfl
  exact e _ _ (fun _ _ => commute_rTensor_lTensor _ _) (fun _ _ _ _ => rfl) _

/-- The value of a product with a matrix of the diagonal action. -/
theorem counitValuePair_mul_diagPair {Y : Module.End k (V.V ⊗[k] W.V) ⊗[k] Module.End k (U ⊗[k] U)}
    {R : Module.End k (V.V ⊗[k] W.V)}
    (hY : ∀ m, counitValuePair (V.V ⊗[k] W.V) m Y = R * pairAction V W m) (m : U ⊗[k] U)
    (z : Module.End k (V.V ⊗[k] W.V) ⊗[k] U) :
    counitValuePair (V.V ⊗[k] W.V) m (Y * onEntries (diagPair commute_rTensor_lTensor) _ z) =
      R * sandwichBy (V.tensor W) z (pairAction V W m) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
  | tmul f u =>
    have e : counitValuePair (V.V ⊗[k] W.V) m
        (Y * f ⊗ₜ[k] diagPair (k := k) (U := U) commute_rTensor_lTensor u) =
          counitValuePair (V.V ⊗[k] W.V) (Coalgebra.comul (R := k) u * m) Y * f := by
      rw [← diagPair_apply]
      clear hY
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul g y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, counitValuePair_tmul, counitValuePair_tmul,
          smul_mul_assoc]
        rfl
    refine e.trans ?_
    rw [hY, map_mul, mul_assoc]
    exact congrArg (R * ·) (sandwichBy_tmul (V.tensor W) f (pairAction V W m) u).symm

/-- **The value of the crossed pair of fusion families**: `A₁ R B₂` at `m` is
`R ∑ ρ(b) m ρ(a)`. -/
theorem counitValuePair_crossed (m : U ⊗[k] U) :
    counitValuePair (V.V ⊗[k] W.V) m
        (firstLeg k V.V W.V _ (pairDiagA (Module.End.rTensorAlgHom k U U)
              (Module.End.lTensorAlgHom k U U) 𝓡 V hV *
            (lPlusOver 𝓡 (diagPair commute_rTensor_lTensor) V hV).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V _ (pairDiagB (Module.End.rTensorAlgHom k U U)
              (Module.End.lTensorAlgHom k U U) 𝓡 W hW *
            (lPlusOver 𝓡 (diagPair commute_rTensor_lTensor) W hW).val)) =
      (𝓡.rMatrix V W hV hW).val * sandwichBy (V.tensor W)
        (𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW)).val (pairAction V W m) := by
  rw [← counitValuePair_mul_diagPair V W (counitValuePair_diag 𝓡 V W hV hW)]
  exact congrArg (counitValuePair (V.V ⊗[k] W.V) m)
    ((isDiagonalFamily_pairDiagB commute_rTensor_lTensor 𝓡).mul_lPlusOver V W hV hW _)

end FurtherTheory

end
