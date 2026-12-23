/-
The diagonal family of a Hopf algebra acting on itself.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.DiagonalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily

/-!
# The diagonal family of the regular module

On a ribbon Hopf algebra `U` the matrix `P_W` over `End U` with `h ↦ (ρ_W ⊗ id) Δ(h) R₂₁` carries
left multiplication to the diagonal action.
-/

open TensorProduct Hopf Hopf.RibbonCompletion QuantumDModule

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section Eval

variable {E M Y : Type*} [AddCommGroup E] [Module k E] [AddCommGroup M] [Module k M]
  [AddCommGroup Y] [Module k Y]

/-- The value of a matrix of linear maps at a vector. -/
abbrev evalMatrix (E : Type*) [AddCommGroup E] [Module k E] (h : M) :
    E ⊗[k] (M →ₗ[k] Y) →ₗ[k] E ⊗[k] Y :=
  (LinearMap.applyₗ h).lTensor E

variable [FiniteDimensional k E]

/-- The matrix of linear maps with given values. -/
def ofEval (F : M →ₗ[k] E ⊗[k] Y) : E ⊗[k] (M →ₗ[k] Y) :=
  ∑ i, Module.finBasis k E i ⊗ₜ[k]
    ((TensorProduct.lid k Y).toLinearMap ∘ₗ ((Module.finBasis k E).coord i).rTensor Y ∘ₗ F)

/-- The values of a matrix of linear maps with given values. -/
theorem evalMatrix_ofEval (F : M →ₗ[k] E ⊗[k] Y) (h : M) : evalMatrix E h (ofEval F) = F h := by
  have e : ∀ s : E ⊗[k] Y, ∑ i, Module.finBasis k E i ⊗ₜ[k]
      TensorProduct.lid k Y (((Module.finBasis k E).coord i).rTensor Y s) = s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v x =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tmul_smul, smul_tmul',
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, Module.Basis.sum_repr]
    | add p q hp hq => simp only [map_add, tmul_add, Finset.sum_add_distrib, hp, hq]
  simpa [ofEval] using e (F h)

/-- A matrix of linear maps is determined by its values. -/
theorem evalMatrix_ext {s t : E ⊗[k] (M →ₗ[k] Y)}
    (h : ∀ m, evalMatrix E m s = evalMatrix E m t) : s = t :=
  lid_rTensor_ext fun ω => LinearMap.ext fun m => by
    have e := congrArg (fun z => TensorProduct.lid k Y (ω.rTensor Y z)) (h m)
    simp only [lid_rTensor_lTensor] at e
    exact e

end Eval

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (V W : Hopf.FDRep k U) (hV : 𝓡.category V)
  (hW : 𝓡.category W)

/-- The diagonal action of `U` on `W` and itself. -/
abbrev diagOn : U →ₐ[k] Module.End k W.V ⊗[k] U := diagHom k W.ρ (AlgHom.id k U)

/-- The matrix `P_W` with the values `h ↦ (ρ_W ⊗ id) Δ(h) R₂₁`. -/
def regularDiag : Module.End k W.V ⊗[k] Module.End k U :=
  ofEval (LinearMap.mulRight k (𝓡.lMinus W hW).val ∘ₗ (diagOn W).toLinearMap)

/-- The matrix `Q_W` with the values `h ↦ (1 ⊗ h) R⁻¹`. -/
def regularTurn : Module.End k W.V ⊗[k] Module.End k U :=
  ofEval (LinearMap.mulRight k ((𝓡.lPlus W hW)⁻¹).val ∘ₗ TensorProduct.mk k _ U 1)

theorem evalMatrix_regularDiag (h : U) :
    evalMatrix _ h (regularDiag 𝓡 W hW) = diagOn W h * (𝓡.lMinus W hW).val :=
  evalMatrix_ofEval _ h

theorem evalMatrix_regularTurn (h : U) :
    evalMatrix _ h (regularTurn 𝓡 W hW) = 1 ⊗ₜ[k] h * ((𝓡.lPlus W hW)⁻¹).val :=
  evalMatrix_ofEval _ h

/-- The diagonal action is natural. -/
theorem intertwines_diagOn {V W : Hopf.FDRep k U} {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f)
    (h : U) : Intertwines f (diagOn V h) (diagOn W h) := by
  unfold Intertwines
  change (LinearMap.llcomp k V.V V.V W.V f).rTensor U
      (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul h)) =
    (LinearMap.lcomp k W.V f).rTensor U
      (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) (Coalgebra.comul h))
  generalize (Coalgebra.comul h : U ⊗[k] U) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact congrArg (· ⊗ₜ[k] b) (hf a)
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Matrices of linear maps with intertwined values are intertwined. -/
theorem intertwines_of_eval {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] {f : V →ₗ[k] W}
    {s : Module.End k V ⊗[k] Module.End k U} {t : Module.End k W ⊗[k] Module.End k U}
    (h : ∀ u, Intertwines f (evalMatrix _ u s) (evalMatrix _ u t)) : Intertwines f s t := by
  refine evalMatrix_ext fun u => ?_
  have e := h u
  unfold Intertwines evalMatrix at *
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    ← LinearMap.rTensor_comp_lTensor]
  exact e

variable {V W} in
/-- The family `P` is natural. -/
theorem intertwines_regularDiag {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    Intertwines f (regularDiag 𝓡 V hV) (regularDiag 𝓡 W hW) :=
  intertwines_of_eval fun h => by
    rw [evalMatrix_regularDiag, evalMatrix_regularDiag]
    exact (intertwines_diagOn hf h).mul (𝓡.lMinus_natural V W hV hW f hf)

variable {V W} in
/-- The family `Q` is natural. -/
theorem intertwines_regularTurn {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    Intertwines f (regularTurn 𝓡 V hV) (regularTurn 𝓡 W hW) :=
  intertwines_of_eval fun h => by
    rw [evalMatrix_regularTurn, evalMatrix_regularTurn]
    refine Intertwines.mul rfl (Intertwines.inv ?_)
    exact 𝓡.lPlus_natural V W hV hW f hf

/-- The diagonal action on the trivial module. -/
theorem diagOn_trivial (h : U) : diagOn (FDRep.trivial k U) h = 1 ⊗ₜ[k] h := by
  have e : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map (FDRep.trivial k U).ρ (AlgHom.id k U) t =
      (1 : Module.End k k) ⊗ₜ[k]
        TensorProduct.lid k U ((Coalgebra.counit (R := k)).rTensor U t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, tmul_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        ← TensorProduct.smul_tmul, AlgHom.id_apply]
      exact congrArg (· ⊗ₜ[k] b) (LinearMap.ext_ring (by simp [FDRep.trivial, Hopf.trivialRep]))
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  exact (e (Coalgebra.comul h)).trans
    (by rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul])

/-- The matrices `P` and `Q` of the trivial module are `1`. -/
theorem regularDiag_trivial :
    regularDiag 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 ∧
      regularTurn 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 := by
  have e : 𝓡.lPlus (FDRep.trivial k U) 𝓡.trivial_mem = 1 :=
    Units.ext (𝓡.lPlus_trivial 𝓡.trivial_mem)
  refine ⟨evalMatrix_ext fun h => ?_, evalMatrix_ext fun h => ?_⟩
  · rw [evalMatrix_regularDiag, lMinus_trivial, diagOn_trivial]
    exact mul_one _
  · rw [evalMatrix_regularTurn, e, inv_one]
    exact mul_one _

/-- The diagonal action on the last two of three factors, `f ⊗ u ↦ f ⊗ (ρ_W ⊗ id) Δ(u)`. -/
def spreadDiag : Module.End k V.V ⊗[k] U →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
    (AlgHom.id k U)).comp (spreadLeg k (Module.End k V.V) W.ρ (AlgHom.id k U))

theorem spreadDiag_tmul (f : Module.End k V.V) (u : U) :
    spreadDiag V W (f ⊗ₜ[k] u) =
      firstLeg k V.V W.V U (f ⊗ₜ[k] 1) * secondLeg k V.V W.V U (diagOn W u) := by
  rw [spreadDiag, AlgHom.comp_apply, spreadLeg_tmul]
  generalize diagHom k W.ρ (AlgHom.id k U) u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]

/-- The L-operator of `R` with its second leg spread. -/
theorem spreadDiag_lPlus : spreadDiag V W (𝓡.lPlus V hV).val =
    firstLeg k V.V W.V U (𝓡.lPlus V hV).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  rw [spreadDiag, AlgHom.comp_apply, DiffOp.spreadLeg_lPlus, map_mul,
    (DiffOp.map_lastLegs_outerLeg V W).2, Algebra.TensorProduct.map_id, 𝓡.rMatrix_eq V W hV hW]
  rfl

/-- The L-operator of `R₂₁` with its second leg spread. -/
theorem spreadDiag_lMinus : spreadDiag V W (𝓡.lMinus V hV).val =
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V U (𝓡.lMinus V hV).val := by
  rw [spreadDiag, AlgHom.comp_apply, DiffOp.spreadLeg_lMinus, map_mul,
    (DiffOp.map_lastLegs_outerLeg V W).2, Algebra.TensorProduct.map_id,
    𝓡.rMatrixSwap_eq V W hV hW]
  rfl

/-- The diagonal action spread again is that on the tensor product. -/
theorem spreadDiag_diagOn (h : U) : spreadDiag V W (diagOn V h) = diagOn (V.tensor W) h := by
  let Ξ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
    TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      ((firstLeg k V.V W.V U).toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip 1 ∘ₗ V.ρ.toLinearMap)
      ((secondLeg k V.V W.V U).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map W.ρ (AlgHom.id k U)).toLinearMap))
  have e₁ : ∀ t : U ⊗[k] U, spreadDiag V W (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) =
      Ξ ((Coalgebra.comul (R := k)).lTensor U t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact spreadDiag_tmul V W _ b
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₂ : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map (V.tensor W).ρ (AlgHom.id k U) t =
      Ξ (TensorProduct.assoc k U U U ((Coalgebra.comul (R := k)).rTensor U t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul]
      change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (Coalgebra.comul a)) ⊗ₜ[k] b = _
      generalize (Coalgebra.comul a : U ⊗[k] U) = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        simp only [Ξ, TensorProduct.assoc_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.comp_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
        exact congrArg (· ⊗ₜ[k] b) (TensorProduct.ext' fun _ _ => by
          simp [Module.endTensorEndAlgHom_apply])
      | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
    | add p q hp hq => simp only [map_add, hp, hq]
  refine (e₁ (Coalgebra.comul h)).trans (Eq.trans ?_ (e₂ (Coalgebra.comul h)).symm)
  exact congrArg Ξ (LinearMap.congr_fun Coalgebra.coassoc h).symm

section Product

variable {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- The value of a product whose second leg acts last. -/
theorem evalMatrix_secondLeg_mul (h : U) (t : Module.End k F ⊗[k] Module.End k U)
    (f : Module.End k E) (e : Module.End k U) :
    evalMatrix _ h (secondLeg k E F _ t * firstLeg k E F _ (f ⊗ₜ[k] e)) =
      firstLeg k E F U (f ⊗ₜ[k] 1) * secondLeg k E F U (evalMatrix _ (e h) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    simp only [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      LinearMap.lTensor_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] x (e h)) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

/-- The value of a product whose first leg acts last. -/
theorem evalMatrix_firstLeg_mul (h : U) (t : Module.End k E ⊗[k] Module.End k U)
    (g : Module.End k F) (e : Module.End k U) :
    evalMatrix _ h (firstLeg k E F _ t * secondLeg k E F _ (g ⊗ₜ[k] e)) =
      secondLeg k E F U (g ⊗ₜ[k] 1) * firstLeg k E F U (evalMatrix _ (e h) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    simp only [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      LinearMap.lTensor_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] x (e h)) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

end Product

/-- The value of `P₂ Z₁`. -/
theorem evalMatrix_regularDiag_mul (h : U) (z : Module.End k V.V ⊗[k] Module.End k U) :
    evalMatrix _ h (secondLeg k V.V W.V _ (regularDiag 𝓡 W hW) * firstLeg k V.V W.V _ z) =
      spreadDiag V W (evalMatrix _ h z) * secondLeg k V.V W.V U (𝓡.lMinus W hW).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f e =>
    rw [evalMatrix_secondLeg_mul, evalMatrix_regularDiag, map_mul, ← mul_assoc,
      LinearMap.lTensor_tmul, spreadDiag_tmul]
    rfl
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

/-- The value of `Q₁ Z₂`. -/
theorem evalMatrix_regularTurn_mul (h : U) (z : Module.End k W.V ⊗[k] Module.End k U) :
    evalMatrix _ h (firstLeg k V.V W.V _ (regularTurn 𝓡 V hV) * secondLeg k V.V W.V _ z) =
      secondLeg k V.V W.V U (evalMatrix _ h z) *
        firstLeg k V.V W.V U ((𝓡.lPlus V hV)⁻¹).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul g e =>
    rw [evalMatrix_firstLeg_mul, evalMatrix_regularTurn, map_mul, ← mul_assoc,
      LinearMap.lTensor_tmul]
    refine congrArg (· * _) ?_
    rw [firstLeg_tmul, secondLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg (· ⊗ₜ[k] e h) (TensorProduct.ext' fun _ _ => rfl)
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

section Move

variable {X : Type*} [Ring X] [Algebra k X] {σ : U →ₐ[k] X} {W}

/-- A matrix that carries the action on the last factor to the diagonal one passes the L-operators
of another module. -/
theorem move_of_diagHom {P : Module.End k W.V ⊗[k] X}
    (hP : ∀ u, diagHom k W.ρ σ u * P = P * ((1 : Module.End k W.V) ⊗ₜ[k] σ u)) :
    firstLeg k V.V W.V X (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lPlus V hV).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V X P =
        secondLeg k V.V W.V X P * firstLeg k V.V W.V X
          (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lPlus V hV).val) ∧
      (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V X
          (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lMinus V hV).val) *
          secondLeg k V.V W.V X P =
        secondLeg k V.V W.V X P * firstLeg k V.V W.V X
          (Algebra.TensorProduct.map (AlgHom.id k _) σ (𝓡.lMinus V hV).val) := by
  let Φ := Algebra.TensorProduct.map
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V.V) (N := W.V)) (AlgHom.id k X)
  have h := fun z => congrArg Φ (spreadLeg_mul_lastLegs (B' := Module.End k V.V) W.ρ σ hP z)
  simp only [map_mul Φ] at h
  have h₁ := h (𝓡.lPlus V hV).val
  have h₂ := h (𝓡.lMinus V hV).val
  rw [DiffOp.spreadLeg_lPlus, map_mul, (DiffOp.map_lastLegs_outerLeg V W).1,
    (DiffOp.map_lastLegs_outerLeg V W).2] at h₁
  rw [DiffOp.spreadLeg_lMinus, map_mul, (DiffOp.map_lastLegs_outerLeg V W).1,
    (DiffOp.map_lastLegs_outerLeg V W).2] at h₂
  rw [𝓡.rMatrix_eq V W hV hW, 𝓡.rMatrixSwap_eq V W hV hW]
  exact ⟨h₁, h₂⟩

end Move

/-- The Yang–Baxter equation of the L-operators of `R₂₁`: `R L₂ L₁ = L₁ L₂ R`. -/
theorem rMatrix_lMinus :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * (secondLeg k V.V W.V U (𝓡.lMinus W hW).val *
        firstLeg k V.V W.V U (𝓡.lMinus V hV).val) =
      firstLeg k V.V W.V U (𝓡.lMinus V hV).val * secondLeg k V.V W.V U (𝓡.lMinus W hW).val *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  have h := rMatrix_mul_of_natural 𝓡 V W hV hW 𝓡.lMinus_natural
  rw [𝓡.lMinus_tensor V W hV hW, 𝓡.lMinus_tensor W V hW hV, map_mul, conjLeg_comm_firstLeg,
    conjLeg_comm_secondLeg] at h
  exact h

/-- The mixed Yang–Baxter equation `L⁺₁ R L⁻₂ = L⁻₂ R L⁺₁`. -/
theorem lPlus_rMatrix_lMinus :
    firstLeg k V.V W.V U (𝓡.lPlus V hV).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V U (𝓡.lMinus W hW).val =
      secondLeg k V.V W.V U (𝓡.lMinus W hW).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V U (𝓡.lPlus V hV).val := by
  have h := (commute_rMatrix_lMinus V W hV hW).eq
  rw [monodromy, map_mul] at h
  refine ((𝓡.lMinus V hV).isUnit.map (firstLeg k V.V W.V U)).mul_left_cancel ?_
  have h' := congrArg (· * firstLeg k V.V W.V U (𝓡.lPlus V hV).val) (rMatrix_lMinus 𝓡 V W hV hW)
  simp only [mul_assoc] at h h' ⊢
  rw [← h, h']

/-- The matrices `P` in the other order: `P₂ P₁ = P_{V ⊗ W} R₂₁`. -/
private theorem regularDiag_mul :
    secondLeg k V.V W.V _ (regularDiag 𝓡 W hW) * firstLeg k V.V W.V _ (regularDiag 𝓡 V hV) =
      regularDiag 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) *
        (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 := by
  refine evalMatrix_ext fun h => ?_
  have e : ∀ t : Module.End k (V.V ⊗[k] W.V) ⊗[k] Module.End k U,
      evalMatrix _ h (t * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1) =
        evalMatrix _ h t * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  rw [evalMatrix_regularDiag_mul, evalMatrix_regularDiag, map_mul, spreadDiag_diagOn,
    spreadDiag_lMinus 𝓡 V W hV hW]
  refine Eq.trans ?_ ((e _).trans (congrArg (· * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : U))
    ((evalMatrix_regularDiag 𝓡 (V.tensor W) _ h).trans
      (congrArg (diagOn (V.tensor W) h * ·) (𝓡.lMinus_tensor V W hV hW))))).symm
  have h' := congrArg (conjLeg U (TensorProduct.comm k W.V V.V)) (rMatrix_lMinus 𝓡 W V hW hV)
  simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at h'
  refine (mul_assoc _ _ _).trans ((congrArg (diagOn (V.tensor W) h * ·) ?_).trans
    (mul_assoc _ _ _).symm)
  exact (mul_assoc _ _ _).trans h'

/-- **The product of the matrices `P`**: `P₁ P₂ = R P_{V ⊗ W}`. -/
theorem regularDiag_tensor :
    firstLeg k V.V W.V _ (regularDiag 𝓡 V hV) * secondLeg k V.V W.V _ (regularDiag 𝓡 W hW) =
      (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        regularDiag 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  have h := congrArg (conjLeg _ (TensorProduct.comm k W.V V.V)) (regularDiag_mul 𝓡 W V hW hV)
  rw [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at h
  refine h.trans ((map_mul _ _ _).trans ?_)
  refine (congrArg (_ * ·) ?_).trans (rMatrix_mul_of_natural 𝓡 V W hV hW
    fun V W hV hW f hf => intertwines_regularDiag 𝓡 hV hW hf).symm
  exact congrArg (· ⊗ₜ[k] (1 : Module.End k U)) (conj_comm_rMatrixSwap 𝓡 V W hV hW)

/-- The product of the matrices `Q`: `Q₁ Q₂ = Q_{V ⊗ W}`. -/
theorem regularTurn_tensor :
    firstLeg k V.V W.V _ (regularTurn 𝓡 V hV) * secondLeg k V.V W.V _ (regularTurn 𝓡 W hW) =
      regularTurn 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  refine evalMatrix_ext fun h => ?_
  rw [evalMatrix_regularTurn_mul, evalMatrix_regularTurn, map_mul]
  refine Eq.trans ?_ (evalMatrix_regularTurn 𝓡 (V.tensor W) _ h).symm
  have e : 𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      Units.map (firstLeg k V.V W.V U).toMonoidHom (𝓡.lPlus V hV) *
        Units.map (secondLeg k V.V W.V U).toMonoidHom (𝓡.lPlus W hW) :=
    Units.ext (𝓡.lPlus_tensor V W hV hW)
  rw [e, mul_inv_rev, mul_assoc]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [secondLeg_tmul, Module.End.one_eq_id, LinearMap.lTensor_id]
  rfl

/-- **The matrices `Q` and `P`**: `Q₁ P₂ = P₂ Q₁ R`. -/
theorem regularTurn_mul_regularDiag :
    firstLeg k V.V W.V _ (regularTurn 𝓡 V hV) * secondLeg k V.V W.V _ (regularDiag 𝓡 W hW) =
      secondLeg k V.V W.V _ (regularDiag 𝓡 W hW) * firstLeg k V.V W.V _ (regularTurn 𝓡 V hV) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  refine evalMatrix_ext fun h => ?_
  have e : ∀ t : Module.End k (V.V ⊗[k] W.V) ⊗[k] Module.End k U,
      evalMatrix _ h (t * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1) =
        evalMatrix _ h t * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  rw [e, evalMatrix_regularTurn_mul, evalMatrix_regularDiag_mul, evalMatrix_regularDiag,
    evalMatrix_regularTurn, map_mul, map_mul, spreadDiag_tmul, ← Algebra.TensorProduct.one_def,
    map_one, one_mul]
  simp only [mul_assoc]
  refine congrArg (_ * ·) ?_
  -- both sides agree after multiplying by the L-operator on either side
  set u := Units.map (spreadDiag V W).toMonoidHom (𝓡.lPlus V hV)
  set l := Units.map (firstLeg k V.V W.V U).toMonoidHom (𝓡.lPlus V hV)
  have h₁ : u.val = l.val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := spreadDiag_lPlus 𝓡 V W hV hW
  have h₂ := lPlus_rMatrix_lMinus 𝓡 V W hV hW
  change _ * (l⁻¹).val = (u⁻¹).val * _
  rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, h₁]
  exact h₂

end FurtherTheory

end
