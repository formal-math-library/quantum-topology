/-
The linearised equations at a point in a coframe and a gauge.
-/
import Canon.Lemmas.Analysis.NahmPole.BlockSpace
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.Covariance.Gauge
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values

/-!
# The linearised equations at a point in a coframe and a gauge

Let `J = Eᵀ` for a coframe `E` with `g = Eᵀ E` of positive determinant, `K = J⁻¹`, and let `σ` be
an automorphism of the algebra with inverse `σ'`, as the conjugation by a gauge.  A value `w` of
the blocks gives the values `fieldMap J σ inc w` of a pair of one-forms, and a value of the
equations with entries in the image of `inc` is `valueMap J σ inc` of blocks.  On jets whose values
are `M w` and whose derivatives are `M dw + dM w`, with `M = fieldMap J σ inc`, the linearisation
is `valueMap` of a system with the symbols of the rows of `Kᵀ` and a zero order term, and at a
pole this term is `r` times the pole up to a remainder linear in the rest of the fields.

## Main definitions

* `KapustinWitten.fieldMap`, `KapustinWitten.valueMap`, `KapustinWitten.valueInv`: the changes.
* `KapustinWitten.zeroOrder`: the zero order term.
* `KapustinWitten.remainderMap`: the part of it that is linear in the coefficients.

## Main results

* `KapustinWitten.linearization_fieldMap`: the linearisation as a system on the blocks.
* `KapustinWitten.zeroOrder_eq`: the zero order term at a pole.
-/

open Matrix NahmPole

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

theorem pullOne_pullOne (J K : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → 𝔸) :
    pullOne J (pullOne K p) = pullOne (J * K) p := by
  funext μ
  simp only [pullOne, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem pullOne_one (p : Fin 4 → 𝔸) : pullOne 1 p = p := by
  funext μ
  simp [pullOne, Matrix.one_apply]

theorem pullTwo_pullTwo (J K : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) :
    pullTwo J (pullTwo K ω) = pullTwo (J * K) ω := by
  rw [pullTwo_eq_pairAct, pullTwo_eq_pairAct, pullTwo_eq_pairAct, ← pairAct_mul,
    ← Matrix.mul_kronecker_mul]

theorem pullTwo_one (ω : Fin 4 → Fin 4 → 𝔸) : pullTwo 1 ω = ω := by
  funext μ ν
  simp [pullTwo, Matrix.one_apply]

/-- A value of the equations moved by a Jacobian and an automorphism. -/
def valueChange (J : Matrix (Fin 4) (Fin 4) ℝ) (σ : 𝔸 →ₗ[ℝ] 𝔸) : Target 𝔸 →ₗ[ℝ] Target 𝔸 where
  toFun v := pullTarget J (conjTarget σ v)
  map_add' v w := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
      simp [pullTarget, conjTarget, pullTwo, Finset.sum_add_distrib]
  map_smul' r v := by
    refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
      simp [pullTarget, conjTarget, pullTwo, Finset.smul_sum, smul_comm r]

theorem valueChange_valueChange (J K : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : 𝔸 →ₗ[ℝ] 𝔸) (v : Target 𝔸) :
    valueChange J σ (valueChange K τ v) = valueChange (J * K) (σ ∘ₗ τ) v := by
  have h : (fun μ ν => σ (pullTwo K (fun α β => τ (v.1 α β)) μ ν)) =
      pullTwo K (fun α β => σ (τ (v.1 α β))) := by
    funext μ ν
    simp [pullTwo, map_sum]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  show pullTwo J (fun μ ν => σ (pullTwo K (fun α β => τ (v.1 α β)) μ ν)) = _
  rw [h, pullTwo_pullTwo]
  rfl

theorem valueChange_one (v : Target 𝔸) : valueChange 1 LinearMap.id v = v :=
  Prod.ext (pullTwo_one _) rfl

/-- A value with skew two-form and entries in a stable submodule keeps them. -/
theorem valueChange_mem {L : Submodule ℝ 𝔸} (J : Matrix (Fin 4) (Fin 4) ℝ) {σ : 𝔸 →ₗ[ℝ] 𝔸}
    (hσ : ∀ X ∈ L, σ X ∈ L) {v : Target 𝔸}
    (hv : (∀ μ ν, v.1 ν μ = -v.1 μ ν ∧ v.1 μ ν ∈ L) ∧ v.2.1 ∈ L ∧ v.2.2 ∈ L) :
    (∀ μ ν, (valueChange J σ v).1 ν μ = -(valueChange J σ v).1 μ ν ∧
        (valueChange J σ v).1 μ ν ∈ L) ∧
      (valueChange J σ v).2.1 ∈ L ∧ (valueChange J σ v).2.2 ∈ L := by
  refine ⟨fun μ ν => ⟨?_, ?_⟩, hσ _ hv.2.1, hσ _ hv.2.2⟩
  · show pullTwo J _ ν μ = -pullTwo J _ μ ν
    rw [pullTwo_swap J]
    simp only [pullTwo, ← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => congrArg _ ?_
    show σ (v.1 l κ) = -σ (v.1 κ l)
    rw [(hv.1 κ l).1, map_neg]
  · show pullTwo J (fun κ l => σ (v.1 κ l)) μ ν ∈ L
    exact L.sum_mem fun κ _ => L.sum_mem fun l _ => L.smul_mem _ (hσ _ (hv.1 κ l).2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two one-forms with given blocks, in the standard coframe. -/
def unblock (inc : V →ₗ[ℝ] 𝔸) : Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) where
  toFun x := mapPair inc (blocks (blockEquiv V x).1 (blockEquiv V x).2)
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [mapPair, blocks]
  map_smul' r x := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [mapPair, blocks]

/-- A one-form moved by a Jacobian and an automorphism, linear in the one-form. -/
def formChange (J : Matrix (Fin 4) (Fin 4) ℝ) (σ : 𝔸 →ₗ[ℝ] 𝔸) :
    (Fin 4 → 𝔸) →ₗ[ℝ] Fin 4 → 𝔸 where
  toFun p := pullOne J fun a => σ (p a)
  map_add' p q := by funext μ; simp [pullOne, Finset.sum_add_distrib]
  map_smul' r p := by funext μ; simp [pullOne, Finset.smul_sum, smul_comm r]

/-- The one-forms with given blocks in the coframe and the gauge. -/
def fieldMap (J : Matrix (Fin 4) (Fin 4) ℝ) (σ : 𝔸 →ₗ[ℝ] 𝔸) (inc : V →ₗ[ℝ] 𝔸) :
    Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) :=
  (formChange J σ).prodMap (formChange J σ) ∘ₗ unblock inc

/-- The value of the equations with given blocks in the coframe and the gauge. -/
def valueMap (J : Matrix (Fin 4) (Fin 4) ℝ) (σ : 𝔸 →ₗ[ℝ] 𝔸) (inc : V →ₗ[ℝ] 𝔸) :
    Blocks V →ₗ[ℝ] Target 𝔸 :=
  valueChange J σ ∘ₗ blockValue ∘ₗ mapPair inc ∘ₗ (blockEquiv V).toLinearMap

/-- The blocks of a value of the equations, for the inverse coframe and gauge. -/
def valueInv (K : Matrix (Fin 4) (Fin 4) ℝ) (σ' : 𝔸 →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) :
    Target 𝔸 →ₗ[ℝ] Blocks V :=
  (blockEquiv V).symm.toLinearMap ∘ₗ mapPair proj ∘ₗ valueBlock ∘ₗ valueChange K σ'

/-- The blocks of a pair of one-forms in the standard coframe. -/
def reblock (proj : 𝔸 →ₗ[ℝ] V) : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] Blocks V where
  toFun p := (blockEquiv V).symm (blocks (fun a => proj (p.1 a)) fun a => proj (p.2 a))
  map_add' p q := by
    rw [← map_add]
    refine congrArg _ ?_
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [blocks]
  map_smul' r p := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ ?_
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [blocks]

/-- The blocks of a pair of one-forms, for the inverse coframe and gauge. -/
def fieldInv (K : Matrix (Fin 4) (Fin 4) ℝ) (σ' : 𝔸 →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) :
    ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] Blocks V :=
  reblock proj ∘ₗ (formChange K σ').prodMap (formChange K σ')

/-- The jets without values. -/
def derivJet : (Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] OneJet 𝔸 × OneJet 𝔸 where
  toFun D := ((0, fun μ => (D μ).1), (0, fun μ => (D μ).2))
  map_add' D D' := by simp [Prod.ext_iff]; exact ⟨rfl, rfl⟩
  map_smul' r D := by simp [Prod.ext_iff]; exact ⟨rfl, rfl⟩

/-- On jets without values the linearisation does not see the fields. -/
theorem linearization_derivJet (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (D : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    jetLinearization g c A φ (derivJet D) = jetLinearization g 0 0 0 (derivJet D) := by
  simp [jetLinearization, divergence, derivJet]

/-- The zero order term of the system on the blocks. -/
def zeroOrder (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (M : Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸))
    (dM : Fin 4 → (Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)))
    (I : Target 𝔸 →ₗ[ℝ] Blocks V) : Blocks V →ₗ[ℝ] Blocks V :=
  I ∘ₗ linearizationMap g c A φ ∘ₗ (valueJet ∘ₗ M + derivJet ∘ₗ LinearMap.pi dM)

/-- The part of the zero order term at a pole that is linear in the coefficients of the divergence
and the fields. -/
def remainderMap (inc : V →ₗ[ℝ] 𝔸) (proj : 𝔸 →ₗ[ℝ] V) :
    ((Fin 4 → ℝ) × (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →ₗ[ℝ] Blocks V →ₗ[ℝ] Blocks V :=
  ((zeroOrderMap (1 : Matrix (Fin 4) (Fin 4) ℝ)).compl₂ (unblock inc)).compr₂
    ((blockEquiv V).symm.toLinearMap ∘ₗ mapPair proj ∘ₗ valueBlock)

section Identities

variable {J K : Matrix (Fin 4) (Fin 4) ℝ} {σ σ' : 𝔸 →ₗ[ℝ] 𝔸} {inc : V →ₗ[ℝ] 𝔸}
  {proj : 𝔸 →ₗ[ℝ] V}

theorem mapPair_mem_range (z : (Fin 4 → V) × (Fin 4 → V)) :
    (∀ μ ν, (blockValue (mapPair inc z)).1 ν μ = -(blockValue (mapPair inc z)).1 μ ν ∧
        (blockValue (mapPair inc z)).1 μ ν ∈ LinearMap.range inc) ∧
      (blockValue (mapPair inc z)).2.1 ∈ LinearMap.range inc ∧
      (blockValue (mapPair inc z)).2.2 ∈ LinearMap.range inc := by
  refine ⟨fun μ ν => ?_, ⟨_, rfl⟩, ⟨-z.2 3, map_neg inc _⟩⟩
  fin_cases μ <;> fin_cases ν <;>
    simp [blockValue, mapPair, zero_mem]

/-- The values of the blocks are values of the equations. -/
theorem valueMap_mem (hσr : ∀ X ∈ LinearMap.range inc, σ X ∈ LinearMap.range inc) (x : Blocks V) :
    (∀ μ ν, (valueMap J σ inc x).1 ν μ = -(valueMap J σ inc x).1 μ ν ∧
        (valueMap J σ inc x).1 μ ν ∈ LinearMap.range inc) ∧
      (valueMap J σ inc x).2.1 ∈ LinearMap.range inc ∧
      (valueMap J σ inc x).2.2 ∈ LinearMap.range inc :=
  valueChange_mem J hσr (mapPair_mem_range _)

theorem valueInv_valueMap (hKJ : K * J = 1) (hσ : σ' ∘ₗ σ = LinearMap.id)
    (hproj : ∀ X, proj (inc X) = X) (x : Blocks V) :
    valueInv K σ' proj (valueMap J σ inc x) = x := by
  simp only [valueInv, valueMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    valueChange_valueChange, hKJ, hσ, valueChange_one, valueBlock_blockValue]
  refine (blockEquiv V).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair, hproj]

theorem valueMap_valueInv (hJK : J * K = 1) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (hproj : ∀ X, proj (inc X) = X)
    (hσr : ∀ X ∈ LinearMap.range inc, σ' X ∈ LinearMap.range inc) {v : Target 𝔸}
    (hv : (∀ μ ν, v.1 ν μ = -v.1 μ ν ∧ v.1 μ ν ∈ LinearMap.range inc) ∧
      v.2.1 ∈ LinearMap.range inc ∧ v.2.2 ∈ LinearMap.range inc) :
    valueMap J σ inc (valueInv K σ' proj v) = v := by
  obtain ⟨h1, h2, h3⟩ := valueChange_mem K hσr hv
  have hfix : ∀ X ∈ LinearMap.range inc, inc (proj X) = X := by
    rintro _ ⟨X, rfl⟩
    rw [hproj]
  have h : mapPair inc (mapPair proj (valueBlock (valueChange K σ' v))) =
      valueBlock (valueChange K σ' v) := by
    refine Prod.ext ?_ ?_ <;> funext i <;> refine hfix _ ?_ <;> fin_cases i <;>
      first
        | exact neg_mem (h1 _ _).2
        | exact h2
        | exact neg_mem h3
  simp only [valueInv, valueMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, h, blockValue_valueBlock fun μ ν => (h1 μ ν).1,
    valueChange_valueChange, hJK, hσ, valueChange_one]

theorem formChange_formChange (hJK : J * K = 1) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (p : Fin 4 → 𝔸) : formChange J σ (formChange K σ' p) = p := by
  have h1 : (fun a => σ (formChange K σ' p a)) = pullOne K p := by
    funext a
    simp only [formChange, LinearMap.coe_mk, AddHom.coe_mk, pullOne, map_sum, map_smul,
      ← LinearMap.comp_apply σ σ', hσ, LinearMap.id_coe, id_eq]
  show pullOne J (fun a => σ (formChange K σ' p a)) = p
  rw [h1, pullOne_pullOne, hJK, pullOne_one]

theorem fieldInv_fieldMap (hKJ : K * J = 1) (hσ : σ' ∘ₗ σ = LinearMap.id)
    (hproj : ∀ X, proj (inc X) = X) (x : Blocks V) :
    fieldInv K σ' proj (fieldMap J σ inc x) = x := by
  simp only [fieldInv, fieldMap, LinearMap.comp_apply, LinearMap.prodMap_apply,
    formChange_formChange hKJ hσ]
  refine (blockEquiv V).injective ?_
  show blockEquiv V ((blockEquiv V).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [unblock, mapPair, blocks, hproj]

theorem fieldMap_fieldInv (hJK : J * K = 1) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (hproj : ∀ X, proj (inc X) = X)
    (hσr : ∀ X ∈ LinearMap.range inc, σ' X ∈ LinearMap.range inc)
    {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hp : ∀ ν, p.1 ν ∈ LinearMap.range inc ∧ p.2 ν ∈ LinearMap.range inc) :
    fieldMap J σ inc (fieldInv K σ' proj p) = p := by
  have hfix : ∀ X ∈ LinearMap.range inc, inc (proj X) = X := by
    rintro _ ⟨X, rfl⟩
    rw [hproj]
  have hm : ∀ a, (formChange K σ' p.1) a ∈ LinearMap.range inc ∧
      (formChange K σ' p.2) a ∈ LinearMap.range inc := fun a => by
    show (pullOne K (fun b => σ' (p.1 b)) a ∈ _) ∧ pullOne K (fun b => σ' (p.2 b)) a ∈ _
    exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hσr _ (hp b).1),
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hσr _ (hp b).2)⟩
  have h : unblock inc (reblock proj (formChange K σ' p.1, formChange K σ' p.2)) =
      (formChange K σ' p.1, formChange K σ' p.2) := by
    show mapPair inc (blocks (blockEquiv V ((blockEquiv V).symm _)).1
      (blockEquiv V ((blockEquiv V).symm _)).2) = _
    rw [LinearEquiv.apply_symm_apply, blocks_blocks]
    exact Prod.ext (funext fun a => hfix _ (hm a).1) (funext fun a => hfix _ (hm a).2)
  simp only [fieldInv, fieldMap, LinearMap.comp_apply, LinearMap.prodMap_apply, h,
    formChange_formChange hJK hσ]

/-- The fields of blocks have values in the image of the coefficients. -/
theorem fieldMap_mem (hσr : ∀ X ∈ LinearMap.range inc, σ X ∈ LinearMap.range inc) (x : Blocks V)
    (ν : Fin 4) : (fieldMap J σ inc x).1 ν ∈ LinearMap.range inc ∧
      (fieldMap J σ inc x).2 ν ∈ LinearMap.range inc := by
  have hu : ∀ a, (unblock inc x).1 a ∈ LinearMap.range inc ∧
      (unblock inc x).2 a ∈ LinearMap.range inc := fun a => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  show (pullOne J (fun a => σ ((unblock inc x).1 a)) ν ∈ _) ∧
    pullOne J (fun a => σ ((unblock inc x).2 a)) ν ∈ _
  exact ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hσr _ (hu a).1),
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hσr _ (hu a).2)⟩

variable [FiniteDimensional ℝ V] {g : Matrix (Fin 4) (Fin 4) ℝ}

/-- The derivative part: the symbols of the rows of `Kᵀ`. -/
theorem linearization_fieldMap_deriv (hJ : 0 < J.det) (hg : g = J * Jᵀ) (hJK : J * K = 1)
    (hm : ∀ X Y, σ (X * Y) = σ X * σ Y) (dw : Fin 4 → Blocks V) :
    jetLinearization g 0 0 0 (derivJet fun μ => fieldMap J σ inc (dw μ)) =
      valueMap J σ inc (∑ μ, symbolMap (Kᵀ μ) (dw μ)) := by
  set D : Fin 4 → (Fin 4 → V) × (Fin 4 → V) := fun b => ∑ μ, K b μ • blockEquiv V (dw μ)
  set da : Fin 4 → Fin 4 → V := fun b => (blocks (D b).1 (D b).2).1
  set dp : Fin 4 → Fin 4 → V := fun b => (blocks (D b).1 (D b).2).2
  have hbl : (fun b => blocks (da b) (dp b)) = D := funext fun b => blocks_blocks _ _
  have h0 : blocks (0 : Fin 4 → V) 0 = 0 := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  have hmod := valueBlock_linearization_pole inc (c := 0) (t := 0) (fun a X => by simp) 0 0 0 da dp
  rw [hbl, h0, ← map_zero (blockEquiv V),
    show D = fun b => ∑ μ, Kᵀ μ b • blockEquiv V (dw μ) from rfl, modelSystem_eq_sum_symbolMap]
    at hmod
  simp only [zero_smul, zero_add] at hmod
  set j : OneJet 𝔸 × OneJet 𝔸 :=
    ((0, fun b l => inc (da b l)), (0, fun b l => inc (dp b l)))
  have hj : ((inc ∘ (0 : Fin 4 → V), fun b l => inc (da b l)),
      (inc ∘ (0 : Fin 4 → V), fun b l => inc (dp b l))) = j := by
    simp [j, Function.comp_def, Pi.zero_def]
  rw [hj] at hmod
  have hsk : ∀ μ ν, (jetLinearization 1 0 0 (0 : Fin 4 → 𝔸) j).1 ν μ =
      -(jetLinearization 1 0 0 (0 : Fin 4 → 𝔸) j).1 μ ν := fun μ ν => by
    simp only [jetLinearization]
    rw [starTwo_swap _ _ μ ν]
    abel
  have hq : derivJet (fun μ => fieldMap J σ inc (dw μ)) =
      (pullJet J 0 (conjJet σ 0 j.1), pullJet J 0 (conjJet σ 0 j.2)) := by
    have key : ∀ (π : ((Fin 4 → V) × (Fin 4 → V)) →ₗ[ℝ] Fin 4 → V) (μ ν : Fin 4),
        ∑ a, J ν a • σ (inc (π (blockEquiv V (dw μ)) a)) =
          pullTwo J (fun b l => σ (inc (π (D b) l))) μ ν := by
      intro π μ ν
      simp only [pullTwo, D, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm (f := fun b l => ∑ m, (J μ b * J ν l * K b m) •
        σ (inc (π (blockEquiv V (dw m)) l)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (f := fun b m => (J μ b * J ν a * K b m) •
        σ (inc (π (blockEquiv V (dw m)) a)))]
      have hsum : ∀ m, ∑ b, J μ b * J ν a * K b m = J ν a * (J * K) μ m := fun m => by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp only [← Finset.sum_smul, hsum, hJK]
      simp [Matrix.one_apply]
    let π₁ : ((Fin 4 → V) × (Fin 4 → V)) →ₗ[ℝ] Fin 4 → V :=
      { toFun := fun z => (blocks z.1 z.2).1
        map_add' := fun z w => by funext i; fin_cases i <;> rfl
        map_smul' := fun r z => by funext i; fin_cases i <;> rfl }
    let π₂ : ((Fin 4 → V) × (Fin 4 → V)) →ₗ[ℝ] Fin 4 → V :=
      { toFun := fun z => (blocks z.1 z.2).2
        map_add' := fun z w => by funext i; fin_cases i <;> rfl
        map_smul' := fun r z => by funext i; fin_cases i <;> rfl }
    refine Prod.ext (Prod.ext ?_ (funext₂ fun μ ν => ?_)) (Prod.ext ?_ (funext₂ fun μ ν => ?_))
    · funext μ; simp [derivJet, pullJet, conjJet, pullOne, j]
    · simpa [derivJet, pullJet, conjJet, fieldMap, formChange, unblock, mapPair, pullOne, j, π₁,
        da] using key π₁ μ ν
    · funext μ; simp [derivJet, pullJet, conjJet, pullOne, j]
    · simpa [derivJet, pullJet, conjJet, fieldMap, formChange, unblock, mapPair, pullOne, j, π₂,
        dp] using key π₂ μ ν
  have hp := linearization_pull (g := g) (g' := 1) (c := 0) (c' := 0) hJ (by rw [Matrix.mul_one, hg])
    (H := 0) (fun _ _ _ => rfl) (fun l => by simp) 0 0 (conjJet σ 0 j.1, conjJet σ 0 j.2)
  rw [show pullOne J (0 : Fin 4 → 𝔸) = 0 by funext μ; simp [pullOne]] at hp
  have hc := linearization_conjugate hm 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0 j
  simp only [Pi.zero_apply, map_zero, add_zero] at hc
  have e : jetLinearization 1 0 0 0 (conjJet σ 0 j.1, conjJet σ 0 j.2) =
      conjTarget σ (jetLinearization 1 0 0 0 j) := hc
  rw [hq, hp, e, valueMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hmod, blockValue_valueBlock hsk]
  rfl

/-- **The linearised equations as a system on the blocks.** -/
theorem linearization_fieldMap (hJ : 0 < J.det) (hg : g = J * Jᵀ) (hJK : J * K = 1)
    (hm : ∀ X Y, σ (X * Y) = σ X * σ Y) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (hproj : ∀ X, proj (inc X) = X)
    (hσr : ∀ X ∈ LinearMap.range inc, σ X ∈ LinearMap.range inc)
    (hσr' : ∀ X ∈ LinearMap.range inc, σ' X ∈ LinearMap.range inc)
    (hbr : ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
      X * Y - Y * X ∈ LinearMap.range inc) (c : Fin 4 → ℝ) {A φ : Fin 4 → 𝔸}
    (hA : ∀ μ, A μ ∈ LinearMap.range inc) (hφ : ∀ μ, φ μ ∈ LinearMap.range inc)
    {dM : Fin 4 → (Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸))}
    (hdM : ∀ μ x ν, (dM μ x).1 ν ∈ LinearMap.range inc ∧ (dM μ x).2 ν ∈ LinearMap.range inc)
    (w : Blocks V) (dw : Fin 4 → Blocks V) :
    jetLinearization g c A φ (valueJet (fieldMap J σ inc w) +
        derivJet fun μ => fieldMap J σ inc (dw μ) + dM μ w) =
      valueMap J σ inc (∑ μ, symbolMap (Kᵀ μ) (dw μ) +
        zeroOrder g c A φ (fieldMap J σ inc) dM (valueInv K σ' proj) w) := by
  have hsplit : valueJet (fieldMap J σ inc w) +
      derivJet (fun μ => fieldMap J σ inc (dw μ) + dM μ w) =
      derivJet (fun μ => fieldMap J σ inc (dw μ)) +
        (valueJet (fieldMap J σ inc w) + derivJet fun μ => dM μ w) := by
    rw [show (fun μ => fieldMap J σ inc (dw μ) + dM μ w) =
      (fun μ => fieldMap J σ inc (dw μ)) + fun μ => dM μ w from rfl, map_add]
    abel
  show linearizationMap g c A φ _ = _
  rw [hsplit, (linearizationMap g c A φ).map_add, (valueMap J σ inc).map_add]
  refine congrArg₂ (fun a b : Target 𝔸 => a + b) ?_ ?_
  · rw [← linearization_fieldMap_deriv hJ hg hJK hm dw]
    exact linearization_derivJet g c A φ _
  · simp only [zeroOrder, LinearMap.comp_apply]
    refine (valueMap_valueInv hJK hσ hproj hσr' ?_).symm
    refine linearization_mem _ hbr g c hA hφ (fun ν => ?_) fun μ ν => ?_
    · simpa [valueJet, derivJet] using fieldMap_mem hσr w ν
    · simpa [valueJet, derivJet] using hdM μ w ν

/-- **The zero order term at a pole.** -/
theorem zeroOrder_eq (hJ : 0 < J.det) (hg : g = J * Jᵀ) (hJK : J * K = 1)
    (hm : ∀ X Y, σ (X * Y) = σ X * σ Y) (hσ : σ ∘ₗ σ' = LinearMap.id)
    (hσ' : σ' ∘ₗ σ = LinearMap.id) (hproj : ∀ X, proj (inc X) = X) {cl : Fin 3 → V →ₗ[ℝ] V}
    {t : Fin 3 → 𝔸} (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a) (r : ℝ)
    (c : Fin 4 → ℝ) (A φ : Fin 4 → 𝔸)
    (dM : Fin 4 → (Blocks V →ₗ[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸))) (w : Blocks V) :
    zeroOrder g c A φ (fieldMap J σ inc) dM (valueInv K σ' proj) w =
      r • poleMap cl w +
        remainderMap inc proj (fun l => ∑ ν, c ν * J ν l, formChange K σ' A,
          formChange K σ' φ - r • ![t 0, t 1, t 2, 0]) w +
        valueInv K σ' proj (jetLinearization g 0 0 0 (derivJet fun μ => dM μ w)) := by
  have hKJ : K * J = 1 := mul_eq_one_comm.1 hJK
  have hback : ∀ X : Fin 4 → 𝔸, pullOne J (fun a => σ (formChange K σ' X a)) = X :=
    formChange_formChange hJK hσ
  set c' : Fin 4 → ℝ := fun l => ∑ ν, c ν * J ν l
  set z : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) := unblock inc w
  set Â := formChange K σ' A
  set φ' := formChange K σ' φ
  have hval : jetLinearization g c A φ (valueJet (fieldMap J σ inc w)) =
      valueChange J σ (zeroOrderMap 1 (c', Â, φ') z) := by
    have hp := linearization_pull (g := g) (g' := 1) (c := c) (c' := c') hJ (by rw [Matrix.mul_one, hg])
      (H := 0) (fun _ _ _ => rfl) (fun l => by simp [c']) (fun a => σ (Â a))
      (fun a => σ (φ' a)) (conjJet σ 0 (z.1, 0), conjJet σ 0 (z.2, 0))
    rw [hback, hback] at hp
    have hc := linearization_conjugate hm 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) c' Â φ' ((z.1, 0), z.2, 0)
    simp only [Pi.zero_apply, add_zero] at hc
    rw [hc] at hp
    refine Eq.trans (congrArg _ ?_) hp
    refine Prod.ext (Prod.ext rfl (funext₂ fun μ ν => ?_)) (Prod.ext rfl (funext₂ fun μ ν => ?_)) <;>
      simp [valueJet, pullJet, conjJet, pullTwo]
  have hsplit : zeroOrderMap (1 : Matrix (Fin 4) (Fin 4) ℝ) (c', Â, φ') z =
      zeroOrderMap 1 (0, 0, r • ![t 0, t 1, t 2, 0]) z +
        zeroOrderMap 1 (c', Â, φ' - r • ![t 0, t 1, t 2, 0]) z := by
    rw [← LinearMap.add_apply, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add,
      add_sub_cancel]
  have hpole : mapPair proj (valueBlock
      (zeroOrderMap (1 : Matrix (Fin 4) (Fin 4) ℝ) (0, 0, r • ![t 0, t 1, t 2, 0]) z)) =
      blockEquiv V (r • poleMap cl w) := by
    have hmod := valueBlock_linearization_pole inc hcl r (blocks (blockEquiv V w).1
      (blockEquiv V w).2).1 (blocks (blockEquiv V w).1 (blockEquiv V w).2).2 0 0
    have hm0 := modelSystem_eq_sum_symbolMap cl r 0 w 0
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, Pi.zero_apply, map_zero,
      add_zero] at hm0
    have hb0 : (fun μ => blocks ((0 : Fin 4 → Fin 4 → V) μ) ((0 : Fin 4 → Fin 4 → V) μ)) = 0 := by
      funext μ
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
    rw [blocks_blocks, hb0, show (0 : Fin 4 → (Fin 4 → V) × (Fin 4 → V)) = fun _ => 0 from rfl,
      hm0] at hmod
    rw [zeroOrderMap_apply, show z.1 = inc ∘ (blocks (blockEquiv V w).1 (blockEquiv V w).2).1
      from rfl, show z.2 = inc ∘ (blocks (blockEquiv V w).1 (blockEquiv V w).2).2 from rfl,
      show (0 : Fin 4 → Fin 4 → 𝔸) = fun μ ν => inc ((0 : Fin 4 → Fin 4 → V) μ ν) by
        funext μ ν; simp, hmod]
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [mapPair, hproj]
  simp only [zeroOrder, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  refine congrArg₂ (· + ·) ?_ (congrArg _ (linearization_derivJet g c A φ _))
  show valueInv K σ' proj (jetLinearization g c A φ (valueJet (fieldMap J σ inc w))) = _
  rw [hval, valueInv]
  simp only [LinearMap.comp_apply, valueChange_valueChange, hKJ, hσ', valueChange_one, hsplit,
    map_add, hpole, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

end Identities

end KapustinWitten

end
