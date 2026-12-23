/-
A crossed pair of fusion families over two copies of the endomorphisms of a Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.RegularFamily

/-!
# A crossed pair on two copies of `U`

Over two commuting copies of `End U` the matrices `P_W` of the first copy times `Q_W` of the
second, and `R₂₁` of the first copy times `P_W` of the second, are diagonal families for the
diagonal action of `U`. They give a crossed pair of fusion families, so that `D_q(U)` acts on
`U ⊗ U`.
-/

open TensorProduct Hopf Hopf.RibbonCompletion QuantumDModule

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {X : Type*} [Ring X] [Algebra k X]

/-- A matrix over an algebra with its entries sent to another. -/
abbrev onEntries {Y : Type*} [Ring Y] [Algebra k Y] (φ : Y →ₐ[k] X) (W : Type*) [AddCommGroup W]
    [Module k W] : Module.End k W ⊗[k] Y →ₐ[k] Module.End k W ⊗[k] X :=
  Algebra.TensorProduct.map (AlgHom.id k _) φ

/-- Two maps of the entries in turn. -/
theorem onEntries_onEntries {Y Z : Type*} [Ring Y] [Algebra k Y] [Ring Z] [Algebra k Z]
    {W : Type*} [AddCommGroup W] [Module k W] (φ : Y →ₐ[k] X) (ψ : Z →ₐ[k] Y)
    (t : Module.End k W ⊗[k] Z) :
    onEntries φ W (onEntries ψ W t) = onEntries (φ.comp ψ) W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Matrices on two different factors commute if their entries do. -/
theorem commute_legs {Y Z : Type*} [Ring Y] [Algebra k Y] [Ring Z] [Algebra k Z]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {φ : Y →ₐ[k] X} {ψ : Z →ₐ[k] X} (h : ∀ y z, Commute (φ y) (ψ z))
    (s : Module.End k V ⊗[k] Y) (t : Module.End k W ⊗[k] Z) :
    Commute (firstLeg k V W X (onEntries φ V s)) (secondLeg k V W X (onEntries ψ W t)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_left hq
  | tmul f y =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add]; exact hp.add_right hq
    | tmul g z =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, firstLeg_tmul, secondLeg_tmul,
        commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul, (h y z).eq]
      exact congrArg (· ⊗ₜ[k] (ψ z * φ y)) (TensorProduct.ext' fun _ _ => rfl)

variable {i j : Module.End k U →ₐ[k] X} (hij : ∀ e f, Commute (i e) (j f))

/-- The diagonal action through two commuting copies of `End U`. -/
def diagPair : U →ₐ[k] X :=
  (Algebra.TensorProduct.lift (i.comp (Algebra.lmul k U)) (j.comp (Algebra.lmul k U))
    fun _ _ => hij _ _).comp (Bialgebra.comulAlgHom k U)

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (V W : Hopf.FDRep k U) (hV : 𝓡.category V)
  (hW : 𝓡.category W)

variable (i j) in
/-- The diagonal family `P_W` of the first copy times `Q_W` of the second. -/
def pairDiagA : Module.End k W.V ⊗[k] X :=
  onEntries i W.V (regularDiag 𝓡 W hW) * onEntries j W.V (regularTurn 𝓡 W hW)

variable (i j) in
/-- The diagonal family `R₂₁` of the first copy times `P_W` of the second. -/
def pairDiagB : Module.End k W.V ⊗[k] X :=
  onEntries (i.comp (Algebra.lmul k U)) W.V (𝓡.lMinus W hW).val *
    onEntries j W.V (regularDiag 𝓡 W hW)

/-- The L-operator of the diagonal action on two copies. -/
theorem lPlusOver_diagPair :
    (lPlusOver 𝓡 (diagPair hij) V hV).val =
      onEntries (j.comp (Algebra.lmul k U)) V.V (𝓡.lPlus V hV).val *
        onEntries (i.comp (Algebra.lmul k U)) V.V (𝓡.lPlus V hV).val := by
  let Λ : U ⊗[k] U →ₐ[k] X := Algebra.TensorProduct.lift (i.comp (Algebra.lmul k U))
    (j.comp (Algebra.lmul k U)) fun _ _ => hij _ _
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) Λ)
    (𝓡.comul_lPlus V hV)
  rw [map_mul] at h
  have e : ∀ {φ : U →ₐ[k] U ⊗[k] U} {ψ : U →ₐ[k] X} (_ : Λ.comp φ = ψ)
      (t : Module.End k V.V ⊗[k] U),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) Λ
        (Algebra.TensorProduct.map (AlgHom.id k _) φ t) = onEntries ψ V.V t := by
    rintro φ _ rfl t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [e rfl, e (Algebra.TensorProduct.lift_comp_includeRight' (i.comp (Algebra.lmul k U))
      (j.comp (Algebra.lmul k U)) fun _ _ => hij _ _),
    e (Algebra.TensorProduct.lift_comp_includeLeft (i.comp (Algebra.lmul k U))
      (j.comp (Algebra.lmul k U)) fun _ _ => hij _ _)] at h
  exact h

/-- The value of a product with a matrix of left multiplications. -/
theorem evalMatrix_lmul_mul {E : Type*} [AddCommGroup E] [Module k E] (h : U)
    (z : Module.End k E ⊗[k] U) (t : Module.End k E ⊗[k] Module.End k U) :
    evalMatrix _ h (onEntries (Algebra.lmul k U) E z * t) = z * evalMatrix _ h t := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul f u =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul g x => simp

/-- The matrices `Q` commute with left multiplication. -/
theorem commute_regularTurn {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (z : Module.End k V ⊗[k] U) :
    Commute (firstLeg k V W.V _ (onEntries (Algebra.lmul k U) V z))
      (secondLeg k V W.V _ (regularTurn 𝓡 W hW)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_left hq
  | tmul f u =>
    refine evalMatrix_ext fun h => ?_
    have e : ∀ t : Module.End k W.V ⊗[k] Module.End k U, evalMatrix _ h (secondLeg k V W.V _ t) =
        secondLeg k V W.V U (evalMatrix _ h t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g x => simp [secondLeg_tmul]
      | add p q hp hq => simp only [map_add, hp, hq]
    rw [← map_id_firstLeg, evalMatrix_lmul_mul, e, evalMatrix_regularTurn, map_id_firstLeg,
      Algebra.TensorProduct.map_tmul, evalMatrix_secondLeg_mul, evalMatrix_regularTurn]
    simp only [map_mul, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp [firstLeg_tmul, secondLeg_tmul]

/-- Left multiplication carries `P` to the diagonal action. -/
theorem diagHom_mul_regularDiag (u : U) :
    diagHom k W.ρ (Algebra.lmul k U) u * regularDiag 𝓡 W hW =
      regularDiag 𝓡 W hW * ((1 : Module.End k W.V) ⊗ₜ[k] Algebra.lmul k U u) := by
  refine evalMatrix_ext fun h => ?_
  have e₁ : diagHom k W.ρ (Algebra.lmul k U) u =
      onEntries (Algebra.lmul k U) W.V (diagOn W u) := by
    change Algebra.TensorProduct.map W.ρ (Algebra.lmul k U) (Coalgebra.comul u) =
      Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map W.ρ (AlgHom.id k U)
        (Coalgebra.comul u))
    generalize (Coalgebra.comul u : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₂ : ∀ t : Module.End k W.V ⊗[k] Module.End k U,
      evalMatrix _ h (t * (1 : Module.End k W.V) ⊗ₜ[k] Algebra.lmul k U u) =
        evalMatrix _ (u * h) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g x => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  rw [e₁, evalMatrix_lmul_mul, e₂, evalMatrix_regularDiag, evalMatrix_regularDiag, map_mul,
    mul_assoc]

/-- The relations of `P` over a copy of `End U`. -/
theorem onEntries_regularDiag (φ : Module.End k U →ₐ[k] X) :
    firstLeg k V.V W.V X (onEntries φ V.V (regularDiag 𝓡 V hV)) *
          secondLeg k V.V W.V X (onEntries φ W.V (regularDiag 𝓡 W hW)) =
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * onEntries φ (V.V ⊗[k] W.V)
          (regularDiag 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW)) ∧
      firstLeg k V.V W.V X (onEntries (φ.comp (Algebra.lmul k U)) V.V (𝓡.lPlus V hV).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V X (onEntries φ W.V (regularDiag 𝓡 W hW)) =
        secondLeg k V.V W.V X (onEntries φ W.V (regularDiag 𝓡 W hW)) *
          firstLeg k V.V W.V X
            (onEntries (φ.comp (Algebra.lmul k U)) V.V (𝓡.lPlus V hV).val) ∧
      (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V X
          (onEntries (φ.comp (Algebra.lmul k U)) V.V (𝓡.lMinus V hV).val) *
          secondLeg k V.V W.V X (onEntries φ W.V (regularDiag 𝓡 W hW)) =
        secondLeg k V.V W.V X (onEntries φ W.V (regularDiag 𝓡 W hW)) *
          firstLeg k V.V W.V X
            (onEntries (φ.comp (Algebra.lmul k U)) V.V (𝓡.lMinus V hV).val) := by
  have h := move_of_diagHom 𝓡 V hV hW (diagHom_mul_regularDiag 𝓡 W hW)
  have h₀ := congrArg (onEntries φ (V.V ⊗[k] W.V)) (regularDiag_tensor 𝓡 V W hV hW)
  have h₁ := congrArg (onEntries φ (V.V ⊗[k] W.V)) h.1
  have h₂ := congrArg (onEntries φ (V.V ⊗[k] W.V)) h.2
  simp only [map_mul, map_id_firstLeg, map_id_secondLeg, map_id_tmul_one] at h₀ h₁ h₂
  rw [onEntries_onEntries] at h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

/-- The relations of `Q` over a copy of `End U`. -/
theorem onEntries_regularTurn (φ : Module.End k U →ₐ[k] X) :
    firstLeg k V.V W.V X (onEntries φ V.V (regularTurn 𝓡 V hV)) *
          secondLeg k V.V W.V X (onEntries φ W.V (regularTurn 𝓡 W hW)) =
        onEntries φ (V.V ⊗[k] W.V) (regularTurn 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW)) ∧
      secondLeg k V.V W.V X (onEntries φ W.V (regularTurn 𝓡 W hW)) *
          firstLeg k V.V W.V X (onEntries φ V.V (regularDiag 𝓡 V hV)) =
        firstLeg k V.V W.V X (onEntries φ V.V (regularDiag 𝓡 V hV)) *
          secondLeg k V.V W.V X (onEntries φ W.V (regularTurn 𝓡 W hW)) *
          (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 ∧
      Commute (firstLeg k V.V W.V X (onEntries (φ.comp (Algebra.lmul k U)) V.V (𝓡.lPlus V hV).val))
        (secondLeg k V.V W.V X (onEntries φ W.V (regularTurn 𝓡 W hW))) := by
  have h₀ := congrArg (onEntries φ (V.V ⊗[k] W.V)) (regularTurn_tensor 𝓡 V W hV hW)
  have h₁ := congrArg (onEntries φ (V.V ⊗[k] W.V)) (congrArg
    (conjLeg _ (TensorProduct.comm k W.V V.V)) (regularTurn_mul_regularDiag 𝓡 W V hW hV))
  have h₂ := (commute_regularTurn 𝓡 W hW (𝓡.lPlus V hV).val).map (onEntries φ (V.V ⊗[k] W.V))
  simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, conjLeg_tmul,
    map_id_firstLeg, map_id_secondLeg, map_id_tmul_one, onEntries_onEntries] at h₀ h₁ h₂
  exact ⟨h₀, h₁, h₂⟩

/-- `l' l R p q = p q l' l` in a monoid. -/
private theorem move_aux {M : Type*} [Monoid M] {l l' r p q : M} (h : l * r * p = p * l)
    (h₁ : Commute l' p) (h₂ : Commute l q) (h₃ : Commute l' q) :
    l' * l * r * (p * q) = p * q * (l' * l) := by
  calc l' * l * r * (p * q) = l' * (l * r * p) * q := by simp only [mul_assoc]
    _ = l' * p * (l * q) := by rw [h]; simp only [mul_assoc]
    _ = p * (l' * q) * l := by rw [h₁.eq, h₂.eq]; simp only [mul_assoc]
    _ = _ := by rw [h₃.eq]; simp only [mul_assoc]

/-- **The first diagonal family on two copies.** -/
theorem isDiagonalFamily_pairDiagA : IsDiagonalFamily 𝓡 (diagPair hij) (pairDiagA i j 𝓡) where
  trivial := by
    rw [pairDiagA, (regularDiag_trivial 𝓡).1, (regularDiag_trivial 𝓡).2, map_one, map_one, mul_one]
  natural V W hV hW f hf := by
    unfold pairDiagA onEntries
    rw [map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor]
    exact (intertwines_lTensor _ (intertwines_regularDiag 𝓡 hV hW hf)).mul
      (intertwines_lTensor _ (intertwines_regularTurn 𝓡 hV hW hf))
  tensor V W hV hW := by
    simp only [pairDiagA, map_mul]
    refine (Commute.mul_mul_mul_comm (commute_legs (fun y z => (hij z y).symm) _ _) _ _).trans ?_
    rw [(onEntries_regularDiag 𝓡 V W hV hW i).1, (onEntries_regularTurn 𝓡 V W hV hW j).1]
    exact mul_assoc _ _ _
  move V W hV hW := by
    rw [lPlusOver_diagPair, pairDiagA, map_mul, map_mul]
    have h₁ := commute_legs (φ := j.comp (Algebra.lmul k U)) (ψ := i) (V := V.V) (W := W.V)
      fun y z => (hij z (Algebra.lmul k U y)).symm
    have h₂ := commute_legs (φ := i.comp (Algebra.lmul k U)) (ψ := j) (V := V.V) (W := W.V)
      fun y z => hij (Algebra.lmul k U y) z
    exact move_aux (onEntries_regularDiag 𝓡 V W hV hW i).2.1 (h₁ _ _) (h₂ _ _)
      (onEntries_regularTurn 𝓡 V W hV hW j).2.2

/-- The Yang–Baxter equations of the L-operators over another algebra. -/
theorem onEntries_yangBaxter (φ : U →ₐ[k] X) :
    firstLeg k V.V W.V X (onEntries φ V.V (𝓡.lMinus V hV).val) *
          secondLeg k V.V W.V X (onEntries φ W.V (𝓡.lMinus W hW).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 =
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * onEntries φ (V.V ⊗[k] W.V)
          (𝓡.lMinus (V.tensor W) (𝓡.tensor_mem V W hV hW)).val ∧
      firstLeg k V.V W.V X (onEntries φ V.V (𝓡.lPlus V hV).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V X (onEntries φ W.V (𝓡.lMinus W hW).val) =
        secondLeg k V.V W.V X (onEntries φ W.V (𝓡.lMinus W hW).val) *
          (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V X (onEntries φ V.V (𝓡.lPlus V hV).val) := by
  have h₁ := congrArg (onEntries φ (V.V ⊗[k] W.V)) (rMatrix_lMinus 𝓡 V W hV hW)
  have h₂ := congrArg (onEntries φ (V.V ⊗[k] W.V)) (lPlus_rMatrix_lMinus 𝓡 V W hV hW)
  rw [← 𝓡.lMinus_tensor V W hV hW] at h₁
  simp only [map_mul, map_id_firstLeg, map_id_secondLeg, map_id_tmul_one] at h₁ h₂
  exact ⟨h₁.symm, h₂⟩

/-- `m₁ p₁ m₂ p₂ = R m p` in a monoid. -/
private theorem tensor_aux {M : Type*} [Monoid M] {m₁ m₂ m p₁ p₂ p r : M} (h : Commute p₁ m₂)
    (hm : m₁ * m₂ * r = r * m) (hp : p₁ * p₂ = r * p) : m₁ * p₁ * (m₂ * p₂) = r * (m * p) := by
  rw [h.mul_mul_mul_comm, hp, ← mul_assoc, hm, mul_assoc]

/-- `l' l R m p = m p l' l` in a monoid. -/
private theorem move_aux' {M : Type*} [Monoid M] {l l' r m p : M} (h : l * r * m = m * r * l)
    (h' : l' * r * p = p * l') (h₁ : Commute l' m) (h₂ : Commute l p) :
    l' * l * r * (m * p) = m * p * (l' * l) := by
  calc l' * l * r * (m * p) = l' * (l * r * m) * p := by simp only [mul_assoc]
    _ = l' * m * r * (l * p) := by rw [h]; simp only [mul_assoc]
    _ = m * (l' * r * p) * l := by rw [h₁.eq, h₂.eq]; simp only [mul_assoc]
    _ = _ := by rw [h']; simp only [mul_assoc]

/-- **The second diagonal family on two copies.** -/
theorem isDiagonalFamily_pairDiagB : IsDiagonalFamily 𝓡 (diagPair hij) (pairDiagB i j 𝓡) where
  trivial := by
    rw [pairDiagB, (regularDiag_trivial 𝓡).1, lMinus_trivial, map_one, one_mul]
    exact map_one _
  natural V W hV hW f hf := by
    unfold pairDiagB onEntries
    rw [map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor, map_id_eq_lTensor]
    exact (intertwines_lTensor _ (𝓡.lMinus_natural V W hV hW f hf)).mul
      (intertwines_lTensor _ (intertwines_regularDiag 𝓡 hV hW hf))
  tensor V W hV hW := by
    have h := commute_legs (φ := j) (ψ := i.comp (Algebra.lmul k U)) (V := V.V) (W := W.V)
      fun y z => (hij (Algebra.lmul k U z) y).symm
    rw [pairDiagB, pairDiagB, pairDiagB, map_mul, map_mul]
    exact tensor_aux (h _ _) (onEntries_yangBaxter 𝓡 V W hV hW _).1
      (onEntries_regularDiag 𝓡 V W hV hW j).1
  move V W hV hW := by
    have h₁ := commute_legs (φ := j.comp (Algebra.lmul k U)) (ψ := i.comp (Algebra.lmul k U))
      (V := V.V) (W := W.V) fun y z => (hij (Algebra.lmul k U z) (Algebra.lmul k U y)).symm
    have h₂ := commute_legs (φ := i.comp (Algebra.lmul k U)) (ψ := j) (V := V.V) (W := W.V)
      fun y z => hij (Algebra.lmul k U y) z
    rw [lPlusOver_diagPair, pairDiagB, map_mul, map_mul]
    exact move_aux' (onEntries_yangBaxter 𝓡 V W hV hW _).2
      (onEntries_regularDiag 𝓡 V W hV hW j).2.1 (h₁ _ _) (h₂ _ _)

/-- `p q m p' = s m p' p q s` in a monoid. -/
private theorem cross_aux {M : Type*} [Monoid M] {p q m p' s : M} (h₁ : Commute q m)
    (h₂ : Commute p p') (hm : s * m * p = p * m) (hq : q * p' = p' * q * s) :
    p * q * (m * p') = s * (m * p') * (p * q) * s := by
  calc p * q * (m * p') = p * (q * m) * p' := by simp only [mul_assoc]
    _ = p * m * (q * p') := by rw [h₁.eq]; simp only [mul_assoc]
    _ = s * m * (p * p') * q * s := by rw [← hm, hq]; simp only [mul_assoc]
    _ = _ := by rw [h₂.eq]; simp only [mul_assoc]

/-- **The crossed pair on two copies of `U`.** -/
theorem isCrossed_pair :
    𝓡.IsCrossed (fun W hW => pairDiagA i j 𝓡 W hW * (lPlusOver 𝓡 (diagPair hij) W hW).val)
      fun W hW => pairDiagB i j 𝓡 W hW * (lPlusOver 𝓡 (diagPair hij) W hW).val := by
  refine (isDiagonalFamily_pairDiagA hij 𝓡).isCrossed (isDiagonalFamily_pairDiagB hij 𝓡)
    fun V W hV hW => ?_
  have h₁ := commute_legs (φ := i.comp (Algebra.lmul k U)) (ψ := j) (V := V.V) (W := W.V)
    fun y z => hij (Algebra.lmul k U y) z
  have h₂ := commute_legs (φ := j) (ψ := i) (V := V.V) (W := W.V) fun y z => (hij z y).symm
  rw [pairDiagA, pairDiagB, map_mul, map_mul]
  exact cross_aux (h₁ _ _).symm (h₂ _ _).symm (onEntries_regularDiag 𝓡 V W hV hW i).2.2
    (onEntries_regularTurn 𝓡 V W hV hW j).2.1

end FurtherTheory

end
