/-
The elliptic double is the tensor product of its two copies of the matrix coefficients.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.Action
import Canon.Lemmas.FurtherTheory.QuantumDModule.PairValue
import Canon.Lemmas.LinearAlgebra.DualTensor

/-!
# The size of `D_q(U)`

Multiplication is a bijection of `O ⊗ O` onto `D_q(U)` (`bijective_mulGenerators`): the cross
relation writes every element with the first copy on the left, and the action of `D_q(U)` on
`U ⊗ U` shows that there is no other relation.
-/

open TensorProduct Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.EllipticDouble QuantumDModule

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section Entries

variable {X : Type*} [Ring X] [Algebra k X] {E F : Type*} [AddCommGroup E] [Module k E]
  [AddCommGroup F] [Module k F]

/-- The entries of a matrix, as a linear map of the forms. -/
def entries (s : Module.End k E ⊗[k] X) : Module.Dual k (Module.End k E) →ₗ[k] X :=
  (TensorProduct.lid k X).toLinearMap ∘ₗ (LinearMap.rTensorHom X).flip s

/-- Products of entries of two matrices are entries of `s₁ R s'₂`. -/
theorem mul'_entries (t : Module.Dual k (Module.End k E) ⊗[k] Module.Dual k (Module.End k F))
    {G : Module.Dual k (Module.End k (E ⊗[k] F))} {R : Module.End k (E ⊗[k] F)}
    (hG : ∀ f g, G (LinearMap.rTensor F f * R * LinearMap.lTensor E g) =
      TensorProduct.dualDistrib k _ _ t (f ⊗ₜ[k] g))
    (s : Module.End k E ⊗[k] X) (s' : Module.End k F ⊗[k] X) :
    LinearMap.mul' k X (TensorProduct.map (entries s) (entries s') t) =
      entry X G (firstLeg k E F X s * R ⊗ₜ[k] 1 * secondLeg k E F X s') := by
  have e : ∀ (p q : Module.End k E ⊗[k] X), entries (p + q) = entries p + entries q :=
    fun p q => LinearMap.ext fun ω => by simp [entries]
  have e' : ∀ (p q : Module.End k F ⊗[k] X), entries (p + q) = entries p + entries q :=
    fun p q => LinearMap.ext fun ω => by simp [entries]
  induction s using TensorProduct.induction_on with
  | zero => simp [entries]
  | add p q hp hq =>
    rw [e, TensorProduct.map_add_left, LinearMap.add_apply, map_add, hp, hq, map_add, add_mul,
      add_mul, map_add]
  | tmul f x =>
    induction s' using TensorProduct.induction_on with
    | zero => simp [entries]
    | add p q hp hq =>
      rw [e', TensorProduct.map_add_right, LinearMap.add_apply, map_add, hp, hq, map_add, mul_add,
        map_add]
    | tmul g y =>
      rw [firstLeg_tmul, secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      refine Eq.trans ?_ (congrArg (· • (x * y)) (hG f g)).symm
      clear hG
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, add_smul, hp, hq]
      | tmul ω ψ => simp [entries, smul_smul, mul_comm]

end Entries

variable {𝓡 : RibbonCompletion k U}

/-- Every element of `O ⊗ O` comes from two modules. -/
theorem exists_coefficient_tensor (z : 𝓡.coefficientSpace ⊗[k] 𝓡.coefficientSpace) :
    ∃ (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
      (t : Module.Dual k (Module.End k V.V) ⊗[k] Module.Dual k (Module.End k W.V)),
      TensorProduct.map (𝓡.coefficient V hV) (𝓡.coefficient W hW) t = z := by
  -- the coefficients of a module are coefficients of a direct sum
  have h : ∀ (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W),
      (∃ e : Module.Dual k (Module.End k V.V) →ₗ[k] Module.Dual k (Module.End k (V.V × W.V)),
        𝓡.coefficient ⟨V.V × W.V, prodRep V.ρ W.ρ⟩ (𝓡.prod_mem V W hV hW) ∘ₗ e =
          𝓡.coefficient V hV) ∧
      ∃ e : Module.Dual k (Module.End k W.V) →ₗ[k] Module.Dual k (Module.End k (V.V × W.V)),
        𝓡.coefficient ⟨V.V × W.V, prodRep V.ρ W.ρ⟩ (𝓡.prod_mem V W hV hW) ∘ₗ e =
          𝓡.coefficient W hW := fun V W hV hW =>
    ⟨⟨(LinearMap.llcomp k V.V (V.V × W.V) V.V (LinearMap.fst k V.V W.V) ∘ₗ
        LinearMap.lcomp k (V.V × W.V) (LinearMap.inl k V.V W.V)).dualMap,
      LinearMap.ext fun ω => Subtype.ext (LinearMap.ext fun u => congrArg ω rfl)⟩,
    ⟨(LinearMap.llcomp k W.V (V.V × W.V) W.V (LinearMap.snd k V.V W.V) ∘ₗ
        LinearMap.lcomp k (V.V × W.V) (LinearMap.inr k V.V W.V)).dualMap,
      LinearMap.ext fun ω => Subtype.ext (LinearMap.ext fun u => congrArg ω rfl)⟩⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨_, _, 𝓡.trivial_mem, 𝓡.trivial_mem, 0, map_zero _⟩
  | tmul c d =>
    obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
    obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
    exact ⟨V, W, hV, hW, ω ⊗ₜ[k] ψ, TensorProduct.map_tmul _ _ _ _⟩
  | add p q hp hq =>
    obtain ⟨V, W, hV, hW, t, rfl⟩ := hp
    obtain ⟨V', W', hV', hW', t', rfl⟩ := hq
    obtain ⟨⟨e₁, h₁⟩, e₂, h₂⟩ := h V V' hV hV'
    obtain ⟨⟨f₁, g₁⟩, f₂, g₂⟩ := h W W' hW hW'
    refine ⟨_, _, 𝓡.prod_mem V V' hV hV', 𝓡.prod_mem W W' hW hW',
      TensorProduct.map e₁ f₁ t + TensorProduct.map e₂ f₂ t', ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, h₁, h₂, g₁, g₂]

/-- A form at the value of a matrix over `End (U ⊗ U)`. -/
theorem apply_counitValuePair {E : Type*} [AddCommGroup E] [Module k E]
    (G : Module.Dual k (Module.End k E)) (m : U ⊗[k] U)
    (t : Module.End k E ⊗[k] Module.End k (U ⊗[k] U)) :
    G (counitValuePair E m t) = LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (A := U))
      (Coalgebra.counit (A := U)) (entry _ G t m)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul f e => simp [counitValuePair_tmul, entry, mul_comm]

variable (𝓡)

/-- **A tensor of forms at `f ⊗ g` is a form at `(f ⊗ 1) R (1 ⊗ g)`.** -/
theorem exists_form_tensor (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (t : Module.Dual k (Module.End k V.V) ⊗[k] Module.Dual k (Module.End k W.V)) :
    ∃ G : Module.Dual k (Module.End k (V.V ⊗[k] W.V)), ∀ f g,
      G (LinearMap.rTensor W.V f * (𝓡.rMatrix V W hV hW).val * LinearMap.lTensor V.V g) =
        TensorProduct.dualDistrib k _ _ t (f ⊗ₜ[k] g) := by
  obtain ⟨G, hG⟩ := exists_form_rMatrix 𝓡 V W hV hW (TensorProduct.dualDistrib k _ _ t ∘ₗ
    (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap)
  refine ⟨G, fun f g => ?_⟩
  have e : (homTensorHomEquiv k V.V W.V V.V W.V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, homTensorHomMap_apply]
  rw [hG, LinearMap.comp_apply, LinearEquiv.coe_coe, e]

/-- Multiplication of the two copies of `O` in `D_q(U)`. -/
def mulGenerators : 𝓡.coefficientSpace ⊗[k] 𝓡.coefficientSpace →ₗ[k] 𝓡.EllipticDouble :=
  LinearMap.mul' k 𝓡.EllipticDouble ∘ₗ
    TensorProduct.map ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 false)
      ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 true)

/-- The products of entries of the two canonical matrices. -/
theorem mulGenerators_map (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (t : Module.Dual k (Module.End k V.V) ⊗[k] Module.Dual k (Module.End k W.V)) :
    mulGenerators 𝓡 (TensorProduct.map (𝓡.coefficient V hV) (𝓡.coefficient W hW) t) =
      LinearMap.mul' k _ (TensorProduct.map (entries (matA 𝓡 V hV)) (entries (matB 𝓡 W hW)) t) := by
  refine congrArg (LinearMap.mul' k _) ((LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _)
    t).symm.trans (LinearMap.congr_fun (congrArg₂ TensorProduct.map ?_ ?_) t))
  · exact LinearMap.ext fun ω => (EllipticAction.entry_proj 𝓡 false V hV ω).symm
  · exact LinearMap.ext fun ω => (EllipticAction.entry_proj 𝓡 true W hW ω).symm

/-- **The products of the two copies of `O` are independent.** -/
theorem eq_zero_of_mulGenerators [𝓡.LOperators] (V W : Hopf.FDRep k U) (hV : 𝓡.category V)
    (hW : 𝓡.category W)
    (t : Module.Dual k (Module.End k V.V) ⊗[k] Module.Dual k (Module.End k W.V))
    (ht : mulGenerators 𝓡 (TensorProduct.map (𝓡.coefficient V hV) (𝓡.coefficient W hW) t) = 0) :
    TensorProduct.map (𝓡.coefficient V hV) (𝓡.coefficient W hW) t = 0 := by
  obtain ⟨φ, hφ⟩ := EllipticDouble.exists_algHom
    (isDiagonalFamily_pairDiagA commute_rTensor_lTensor 𝓡).isFusionFamily
    (isDiagonalFamily_pairDiagB commute_rTensor_lTensor 𝓡).isFusionFamily
    (isCrossed_pair commute_rTensor_lTensor 𝓡)
  obtain ⟨G, hG⟩ := exists_form_tensor 𝓡 V W hV hW t
  rw [mulGenerators_map, mul'_entries t hG] at ht
  -- the value of the relation in the action on `U ⊗ U`
  have h₀ : ∀ m, G ((𝓡.rMatrix V W hV hW).val * sandwichBy (V.tensor W)
      (𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW)).val (pairAction V W m)) = 0 := fun m => by
    rw [← counitValuePair_crossed 𝓡 V W hV hW, apply_counitValuePair]
    have e : ∀ t, entry _ G (Algebra.TensorProduct.map (AlgHom.id k _) φ t) = φ (entry _ G t) :=
      fun t => (congrArg (entry _ G) (map_id_eq_lTensor φ t)).trans
        (lid_rTensor_lTensor G φ.toLinearMap t)
    have h := e (firstLeg k V.V W.V _ (matA 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
      secondLeg k V.V W.V _ (matB 𝓡 W hW))
    rw [ht, map_zero, map_mul (Algebra.TensorProduct.map _ φ),
      map_mul (Algebra.TensorProduct.map _ φ), map_id_firstLeg, map_id_secondLeg, map_id_tmul_one,
      (hφ V hV).1, (hφ W hW).2] at h
    rw [h, LinearMap.zero_apply, map_zero, map_zero]
  -- hence the form vanishes at the elements of `U ⊗ U`
  have h₁ : ∀ h g : U, TensorProduct.dualDistrib k _ _ t (V.ρ h ⊗ₜ[k] W.ρ g) = 0 := fun h g => by
    rw [← hG]
    refine form_eq_zero 𝓡 V W hV hW (𝓡.tensor_mem V W hV hW) G h₀ (mul_mem (mul_mem ⟨h ⊗ₜ[k] 1, ?_⟩
      (rMatrix_mem_range 𝓡 V W hV hW)) ⟨1 ⊗ₜ[k] g, ?_⟩)
    · exact (pairAction_tmul V W h 1).trans (by rw [map_one]; rfl)
    · exact (pairAction_tmul V W 1 g).trans (by rw [map_one]; rfl)
  refine TensorProduct.dualDistrib_map_subtype_injective _ _ (Eq.trans ?_ (map_zero _).symm)
  refine TensorProduct.ext' fun h g => Eq.trans ?_ (h₁ h g)
  clear ht h₁ h₀ hG
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul ω ψ => rfl

/-- The copy `b` of `O` in `D_q(U)`. -/
abbrev copyRange (b : Bool) : Submodule k 𝓡.EllipticDouble :=
  LinearMap.range ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 b)

/-- Each copy of `O` is closed under products. -/
theorem copyRange_mul_self (b : Bool) : copyRange 𝓡 b * copyRange 𝓡 b ≤ copyRange 𝓡 b := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
  obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
  refine ⟨𝓡.coefficient _ (𝓡.tensor_mem V W hV hW) (productForm 𝓡 V W hV hW ω ψ), ?_⟩
  refine (EllipticAction.entry_proj 𝓡 b _ _ _).symm.trans ((lid_rTensor_productForm 𝓡 V W hV hW
    (isFusionFamily_projMatrix 𝓡 b) ω ψ).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact EllipticAction.entry_proj 𝓡 b V hV ω
  · exact EllipticAction.entry_proj 𝓡 b W hW ψ

/-- A matrix is the sum of its entries at a basis. -/
theorem eq_sum_entry {X : Type*} [Ring X] [Algebra k X] {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] (s : Module.End k E ⊗[k] X) :
    s = ∑ i, Module.finBasis k (Module.End k E) i ⊗ₜ[k]
      entry X ((Module.finBasis k (Module.End k E)).coord i) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, tmul_add, Finset.sum_add_distrib, ← hp, ← hq]
  | tmul f x =>
    conv_lhs => rw [← (Module.finBasis k (Module.End k E)).sum_repr f, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _

/-- An entry of `s₂ T t₁ T'` is a combination of products of entries. -/
theorem entry_mem_of_mul {X : Type*} [Ring X] [Algebra k X] {E F : Type*} [AddCommGroup E]
    [Module k E] [FiniteDimensional k E] [AddCommGroup F] [Module k F] [FiniteDimensional k F]
    {s : Module.End k F ⊗[k] X} {t : Module.End k E ⊗[k] X} {N : Submodule k X}
    (h : ∀ ψ ω, entry X ψ s * entry X ω t ∈ N) (G : Module.Dual k (Module.End k (E ⊗[k] F)))
    (T T' : Module.End k (E ⊗[k] F)) :
    entry X G (secondLeg k E F X s * T ⊗ₜ[k] 1 * firstLeg k E F X t * T' ⊗ₜ[k] 1) ∈ N := by
  rw [eq_sum_entry s, eq_sum_entry t]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [firstLeg_tmul, secondLeg_tmul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  exact N.smul_mem _ (h _ _)

/-- The cross relation puts the copy `A` on the left. -/
theorem copyRange_true_mul_false :
    copyRange 𝓡 true * copyRange 𝓡 false ≤ copyRange 𝓡 false * copyRange 𝓡 true := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
  obtain ⟨W, hW, ψ, rfl⟩ := exists_coefficient d
  obtain ⟨G, hG⟩ := exists_form_tensor 𝓡 V W hV hW (ω ⊗ₜ[k] ψ)
  have h := mul'_entries (ω ⊗ₜ[k] ψ) hG (matB 𝓡 V hV) (matA 𝓡 W hW)
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply] at h
  have e₁ : ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 true) (𝓡.coefficient V hV ω) =
      entries (matB 𝓡 V hV) ω := (EllipticAction.entry_proj 𝓡 true V hV ω).symm
  have e₂ : ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 false) (𝓡.coefficient W hW ψ) =
      entries (matA 𝓡 W hW) ψ := (EllipticAction.entry_proj 𝓡 false W hW ψ).symm
  rw [e₁, e₂, h]
  -- multiply by `R₂₁` and its inverse on the left
  have e : ∀ (T : Module.End k (V.V ⊗[k] W.V))
      (z : Module.End k (V.V ⊗[k] W.V) ⊗[k] 𝓡.EllipticDouble),
      entry _ G (T ⊗ₜ[k] 1 * z) = entry _ (G ∘ₗ LinearMap.mulLeft k T) z := fun T z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul f x => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
  have hs := cross_matB_matA 𝓡 V W hV hW
  have h₁ := e ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
    (firstLeg k V.V W.V _ (matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
      secondLeg k V.V W.V _ (matA 𝓡 W hW)))
  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, one_mul,
    ← Algebra.TensorProduct.one_def, one_mul, ← mul_assoc, ← mul_assoc, hs] at h₁
  rw [h₁]
  refine entry_mem_of_mul (fun ψ ω => Submodule.mul_mem_mul ?_ ?_) _ _ _
  · exact ⟨_, (EllipticAction.entry_proj 𝓡 false W hW ψ).symm⟩
  · exact ⟨_, (EllipticAction.entry_proj 𝓡 true V hV ω).symm⟩

/-- The two copies of `O` generate with the first on the left. -/
theorem copyRange_mul_eq_top : copyRange 𝓡 false * copyRange 𝓡 true = ⊤ := by
  have hone : ∀ b, (1 : 𝓡.EllipticDouble) ∈ copyRange 𝓡 b := fun b => by
    let ω : Module.Dual k (Module.End k (FDRep.trivial k U).V) := LinearMap.applyₗ (1 : k)
    refine ⟨𝓡.coefficient _ 𝓡.trivial_mem ω, (EllipticAction.entry_proj 𝓡 b _ 𝓡.trivial_mem
      ω).symm.trans ((congrArg (entry _ ω) (isFusionFamily_projMatrix 𝓡 b).trivial).trans ?_)⟩
    simp [entry, ω, Algebra.TensorProduct.one_def]
  have hmul : copyRange 𝓡 false * copyRange 𝓡 true * (copyRange 𝓡 false * copyRange 𝓡 true) ≤
      copyRange 𝓡 false * copyRange 𝓡 true := by
    calc _ = copyRange 𝓡 false * (copyRange 𝓡 true * copyRange 𝓡 false) * copyRange 𝓡 true := by
          simp only [mul_assoc]
      _ ≤ copyRange 𝓡 false * (copyRange 𝓡 false * copyRange 𝓡 true) * copyRange 𝓡 true :=
          mul_le_mul' (mul_le_mul' le_rfl (copyRange_true_mul_false 𝓡)) le_rfl
      _ = copyRange 𝓡 false * copyRange 𝓡 false * (copyRange 𝓡 true * copyRange 𝓡 true) := by
          simp only [mul_assoc]
      _ ≤ _ := mul_le_mul' (copyRange_mul_self 𝓡 false) (copyRange_mul_self 𝓡 true)
  refine eq_top_iff.2 fun d _ => EllipticAction.double_induction 𝓡 (fun W hW ω => ?_)
    (fun W hW ω => ?_) (fun c => ?_) (fun _ _ => add_mem)
    (fun c d hc hd => hmul (Submodule.mul_mem_mul hc hd)) d
  · rw [← mul_one (entry _ ω _)]
    exact Submodule.mul_mem_mul ⟨_, (EllipticAction.entry_proj 𝓡 false W hW ω).symm⟩ (hone true)
  · rw [← one_mul (entry _ ω _)]
    exact Submodule.mul_mem_mul (hone false) ⟨_, (EllipticAction.entry_proj 𝓡 true W hW ω).symm⟩
  · rw [Algebra.algebraMap_eq_smul_one, ← mul_one (1 : 𝓡.EllipticDouble)]
    exact Submodule.smul_mem _ c (Submodule.mul_mem_mul (hone false) (hone true))

/-- **Multiplication is a bijection of `O ⊗ O` onto `D_q(U)`.** -/
theorem bijective_mulGenerators [𝓡.LOperators] : Function.Bijective (mulGenerators 𝓡) := by
  refine ⟨fun z z' h => ?_, fun d => ?_⟩
  · have h₀ : (-1 : k) • z' + z' = 0 := by
      nth_rewrite 2 [← one_smul k z']
      rw [← add_smul, neg_add_cancel, zero_smul]
    have key : z + (-1 : k) • z' = 0 := by
      obtain ⟨V, W, hV, hW, t, ht⟩ := exists_coefficient_tensor (z + (-1 : k) • z')
      rw [← ht]
      refine eq_zero_of_mulGenerators 𝓡 V W hV hW t ?_
      rw [ht, map_add, map_smul, h, neg_one_smul, add_neg_cancel]
    calc z = z + ((-1 : k) • z' + z') := by rw [h₀, add_zero]
      _ = z' := by rw [← add_assoc, key, zero_add]
  · have h : d ∈ copyRange 𝓡 false * copyRange 𝓡 true := copyRange_mul_eq_top 𝓡 ▸ trivial
    induction h using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c ⊗ₜ[k] c', rfl⟩
    | add x _ y _ hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c + c', map_add _ _ _⟩

end FurtherTheory

end
