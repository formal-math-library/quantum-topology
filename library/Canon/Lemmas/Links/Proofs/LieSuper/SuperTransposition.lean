import Canon.Lemmas.LieSuper.Ladder.BrauerTensor
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The signed exchange of two factors of a fourfold tensor

The symmetric group acts on the tensor powers of a super vector space with Koszul signs,
`TensorPower.superPermAction`. In the coefficients of a fourfold tensor in a homogeneous basis,
functions of four indices, the exchange of the third and the fourth factor is the operator
`LieSuper.FormData.s₃`.

## Main results

* `Published.Links.SuperTransposition.coeff_superPermAction`: the coefficients of a tensor after the
  exchange. The coefficients determine a tensor (`coeff_injective`), and for a finite basis every
  function of four indices occurs (`coeff_surjective`).
* `Published.Links.SuperTransposition.functional_s₃`: for an infinite basis the functions of four
  indices are the linear functionals on the fourfold tensors, and the operator is the transpose of
  the exchange.
* `Published.Links.SuperTransposition.exists_homogeneous_basis`: the degrees of the basis vectors
  are those of a super vector space.
-/

open scoped TensorProduct DirectSum
open LieSuper Module

noncomputable section

namespace Published.Links.SuperTransposition

variable {K I L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The coefficients of a fourfold tensor in a basis. -/
def coeff (b : Basis I K L) : ⨂[K]^4 L →ₗ[K] Tensor₄ K I where
  toFun t := fun a₁ a₂ a₃ a₄ => (Basis.piTensorProduct fun _ => b).repr t ![a₁, a₂, a₃, a₄]
  map_add' s t := by ext; simp
  map_smul' c t := by ext; simp

/-- The coefficients of a pure tensor. -/
theorem coeff_tprod (b : Basis I K L) (v : Fin 4 → L) (a₁ a₂ a₃ a₄ : I) :
    coeff b (PiTensorProduct.tprod K v) a₁ a₂ a₃ a₄ =
      b.repr (v 0) a₁ * b.repr (v 1) a₂ * b.repr (v 2) a₃ * b.repr (v 3) a₄ := by
  simp [coeff, Fin.prod_univ_four]

/-- Four indices as a function on `Fin 4`. -/
private theorem eq_vecCons (p : Fin 4 → I) : p = ![p 0, p 1, p 2, p 3] := by
  ext i
  fin_cases i <;> rfl

/-- The coefficients determine the tensor. -/
theorem coeff_injective (b : Basis I K L) : Function.Injective (coeff b) := by
  intro s t h
  refine (Basis.piTensorProduct fun _ => b).ext_elem fun p => ?_
  rw [eq_vecCons p]
  exact congrFun (congrFun (congrFun (congrFun h (p 0)) (p 1)) (p 2)) (p 3)

/-- For a finite basis every function of four indices gives the coefficients of a tensor. -/
theorem coeff_surjective [Finite I] (b : Basis I K L) : Function.Surjective (coeff b) := by
  intro T
  refine ⟨(Basis.piTensorProduct fun _ => b).repr.symm
    (Finsupp.equivFunOnFinite.symm fun p => T (p 0) (p 1) (p 2) (p 3)), ?_⟩
  ext a₁ a₂ a₃ a₄
  simp [coeff]

/-- The linear functional on fourfold tensors that has given values on the tensors of basis
vectors. -/
def functional (b : Basis I K L) (T : Tensor₄ K I) : ⨂[K]^4 L →ₗ[K] K :=
  (Basis.piTensorProduct fun _ => b).constr K fun p => T (p 0) (p 1) (p 2) (p 3)

/-- The functions of four indices are the linear functionals on fourfold tensors. -/
theorem functional_bijective (b : Basis I K L) : Function.Bijective (functional (K := K) b) := by
  refine ⟨fun S T h => ?_, fun φ => ⟨fun a₁ a₂ a₃ a₄ => φ (PiTensorProduct.tprod K
    fun i => b (![a₁, a₂, a₃, a₄] i)), (Basis.piTensorProduct fun _ => b).ext fun p => ?_⟩⟩
  · ext a₁ a₂ a₃ a₄
    have h' := LinearMap.congr_fun h (Basis.piTensorProduct (fun _ => b) ![a₁, a₂, a₃, a₄])
    rwa [functional, functional, Basis.constr_basis, Basis.constr_basis] at h'
  · rw [functional, Basis.constr_basis, ← eq_vecCons p, Basis.piTensorProduct_apply]

variable (𝓛 : ZMod 2 → Submodule K L) [DirectSum.Decomposition 𝓛]

/-- On homogeneous vectors a permutation moves the factors, with the Koszul sign. -/
theorem superPermAction_tprod {m : ℕ} (σ : Equiv.Perm (Fin m)) (q : Fin m → ZMod 2)
    (v : Fin m → L) (hv : ∀ a, v a ∈ 𝓛 (q a)) :
    TensorPower.superPermAction 𝓛 σ (PiTensorProduct.tprod K v) =
      (((σ.superKoszulSign q : ℤˣ) : ℤ) : K) • PiTensorProduct.tprod K (fun a => v (σ.symm a)) := by
  have hπ : ∀ (p : ZMod 2) (a : Fin m), ((𝓛 p).subtype ∘ₗ
      DirectSum.component K (ZMod 2) (fun i => 𝓛 i) p ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap) (v a) = if q a = p then v a else 0 :=
    fun p a => by
      split_ifs with h
      · exact DirectSum.decompose_of_mem_same 𝓛 (h ▸ hv a)
      · exact DirectSum.decompose_of_mem_ne 𝓛 (hv a) h
  have hp : ∀ p : Fin m → ZMod 2, ((PiTensorProduct.reindex K (fun _ => L) σ).toLinearMap ∘ₗ
      PiTensorProduct.map fun a => (𝓛 (p a)).subtype ∘ₗ
        DirectSum.component K (ZMod 2) (fun i => 𝓛 i) (p a) ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap) (PiTensorProduct.tprod K v) =
      if q = p then PiTensorProduct.tprod K (fun a => v (σ.symm a)) else 0 := fun p => by
    rw [LinearMap.comp_apply, PiTensorProduct.map_tprod]
    simp only [hπ]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
      rw [(PiTensorProduct.tprod K).map_coord_zero a (if_neg ha), map_zero]
  rw [TensorPower.superPermAction, LinearMap.sum_apply]
  refine (Finset.sum_congr rfl fun p _ => (LinearMap.smul_apply _ _ _).trans
    (congrArg _ (hp p))).trans ?_
  simp

variable {𝓛} (F : FormData K I) {b : Basis I K L}

/-- The exchange of the third and the fourth factor on tensors of homogeneous basis vectors. -/
theorem superPermAction_basis (hb : ∀ a, b a ∈ 𝓛 (F.ε a)) (p : Fin 4 → I) :
    TensorPower.superPermAction 𝓛 (Equiv.swap 2 3) (PiTensorProduct.tprod K fun i => b (p i)) =
      F.κ (p 2) (p 3) • PiTensorProduct.tprod K fun i => b (![p 0, p 1, p 3, p 2] i) := by
  have hs : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (2 : Fin 4) 3).superKoszulSign q =
      if q 2 = 1 ∧ q 3 = 1 then -1 else 1 := by decide
  have hp : (fun i => b (p ((Equiv.swap (2 : Fin 4) 3).symm i))) =
      fun i => b (![p 0, p 1, p 3, p 2] i) := by
    ext i
    fin_cases i <;> rfl
  rw [superPermAction_tprod 𝓛 _ (fun i => F.ε (p i)) _ fun i => hb _, hs, hp, FormData.κ]
  split_ifs <;> simp

/-- **The signed exchange of the third and the fourth factor.** Let `L` be a super vector space with
a homogeneous basis whose degrees are those of `F`. On the coefficients of fourfold tensors, the
action `TensorPower.superPermAction` of the transposition of the last two factors is the operator
`LieSuper.FormData.s₃`. -/
theorem coeff_superPermAction (hb : ∀ a, b a ∈ 𝓛 (F.ε a)) (t : ⨂[K]^4 L) :
    coeff b (TensorPower.superPermAction 𝓛 (Equiv.swap 2 3) t) = F.s₃ (coeff b t) := by
  classical
  refine LinearMap.congr_fun (f := coeff b ∘ₗ TensorPower.superPermAction 𝓛 (Equiv.swap 2 3))
    (g := F.s₃ ∘ₗ coeff b) ((Basis.piTensorProduct fun _ => b).ext fun p => ?_) t
  ext a₁ a₂ a₃ a₄
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.piTensorProduct_apply,
    superPermAction_basis F hb, map_smul, F.s₃_apply]
  by_cases h₃ : p 3 = a₃
  · by_cases h₄ : p 2 = a₄
    · simp [coeff_tprod, Finsupp.single_apply, h₃, h₄, F.κ_comm]
    · simp [coeff_tprod, Finsupp.single_apply, h₄]
  · simp [coeff_tprod, Finsupp.single_apply, h₃]

/-- **The signed exchange as a transpose.** When functions of four indices are read as linear
functionals on fourfold tensors, the operator `LieSuper.FormData.s₃` is the transpose of the action
`TensorPower.superPermAction` of the transposition of the last two factors. -/
theorem functional_s₃ (hb : ∀ a, b a ∈ 𝓛 (F.ε a)) (T : Tensor₄ K I) :
    functional b (F.s₃ T) =
      functional b T ∘ₗ TensorPower.superPermAction 𝓛 (Equiv.swap 2 3) := by
  refine (Basis.piTensorProduct fun _ => b).ext fun p => ?_
  rw [LinearMap.comp_apply, Basis.piTensorProduct_apply, superPermAction_basis F hb, map_smul,
    ← Basis.piTensorProduct_apply, ← Basis.piTensorProduct_apply, functional, functional,
    Basis.constr_basis, Basis.constr_basis]
  rfl

/-- The vector space with a basis indexed by `I` is a super vector space in which the basis vectors
are homogeneous of the degrees of `F`. -/
theorem exists_homogeneous_basis : ∃ (𝓛 : ZMod 2 → Submodule K (I →₀ K))
    (_ : DirectSum.Decomposition 𝓛), ∀ a, Finsupp.basisSingleOne a ∈ 𝓛 (F.ε a) := by
  have h : DirectSum.IsInternal fun i => Finsupp.supported K K {a | F.ε a = i} := by
    refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
      (Set.ext fun x => ?_)).2 ⟨Finsupp.disjoint_supported_supported ?_, ?_⟩
    · simpa using (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    · exact Set.disjoint_left.2 fun a h₀ h₁ => zero_ne_one ((h₀ : F.ε a = 0).symm.trans h₁)
    · rw [codisjoint_iff, ← Finsupp.supported_union, ← Finsupp.supported_univ]
      exact congrArg _ (Set.eq_univ_of_forall F.ε_cases)
  exact ⟨_, h.chooseDecomposition, fun a => by
    simpa using Finsupp.single_mem_supported K (1 : K) (show a ∈ {c | F.ε c = F.ε a} from rfl)⟩

end Published.Links.SuperTransposition
