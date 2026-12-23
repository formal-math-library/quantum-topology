import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticModel
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensors with four indices and the supercommutator with lowered indices

The proofs about the orthosymplectic Lie superalgebras write the tensors over a super vector space
`V` in coordinates. This file compares two of their operations with the official ones.

## Main results

* `hbr_eq`: lowering the second index of matrices, a linear isomorphism, carries the
  supercommutator `LieSuper.superCommutator` of matrices to `LieSuper.FormData.hbr`.
* `s₁_coords`, `s₂_coords`, `s₃_coords`: in the coordinates of a homogeneous basis of `V` the
  operators `LieSuper.FormData.s₁`, `s₂` and `s₃` are the actions
  `TensorPower.superPermAction` of the exchanges of two neighbouring places of `V ⊗ V ⊗ V ⊗ V`.
-/

open LieSuper PiTensorProduct

open scoped TensorProduct DirectSum

noncomputable section

namespace Published3.Links.SuperTensor

variable {K : Type*} [Field K] {I : Type*} (F : FormData K I)

/-! ### The supercommutator -/

/-- Lowering the second index of a matrix is a linear isomorphism onto the tensors with two
indices. -/
def lowerEquiv : Matrix I I K ≃ₗ[K] (I → I → K) :=
  LinearEquiv.ofBijective F.hat
    ⟨F.hat_injective, fun x => ⟨Matrix.of fun a b => x a (F.bar b) * F.γ (F.bar b), by
      funext a b
      rw [FormData.hat_apply, Matrix.of_apply, F.bar_bar, mul_assoc, F.γ_mul_self, mul_one]⟩⟩

/-- **The supercommutators agree**: with lowered indices the supercommutator of two matrices over a
super vector space is `LieSuper.FormData.hbr`. -/
theorem hbr_eq [Fintype I] [DecidableEq I] (x y : I → I → K) :
    F.hbr x y = lowerEquiv F (superCommutator (Matrix.parityPart (R := K) F.ε)
      ((lowerEquiv F).symm x) ((lowerEquiv F).symm y)) := by
  have h := F.hat_superCommutator ((lowerEquiv F).symm x) ((lowerEquiv F).symm y)
  have hx : ∀ z, F.hat ((lowerEquiv F).symm z) = z := (lowerEquiv F).apply_symm_apply
  rw [hx, hx] at h
  exact h.symm

/-! ### The exchanges of two places -/

section Exchange

variable {V : Type*} [AddCommGroup V] [Module K V] (𝓥 : ZMod 2 → Submodule K V)
  [DirectSum.Decomposition 𝓥]

/-- On homogeneous vectors a permutation of the places moves the vectors and multiplies by the
Koszul sign. -/
theorem superPermAction_tprod_of_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) {q : Fin m → ZMod 2}
    {v : Fin m → V} (hv : ∀ a, v a ∈ 𝓥 (q a)) :
    TensorPower.superPermAction 𝓥 σ (PiTensorProduct.tprod K v) =
      (((σ.superKoszulSign q : ℤˣ) : ℤ) : K) •
        PiTensorProduct.tprod K (fun b => v (σ.symm b)) := by
  have hp : ∀ p : Fin m → ZMod 2, ((PiTensorProduct.reindex K (fun _ => V) σ).toLinearMap ∘ₗ
      PiTensorProduct.map fun a => (𝓥 (p a)).subtype ∘ₗ
        DirectSum.component K (ZMod 2) (fun i => 𝓥 i) (p a) ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝓥).toLinearMap) (PiTensorProduct.tprod K v) =
      if p = q then PiTensorProduct.tprod K (fun b => v (σ.symm b)) else 0 := by
    intro p
    rw [LinearMap.comp_apply, PiTensorProduct.map_tprod]
    split_ifs with h
    · subst h
      refine (congrArg (fun w => PiTensorProduct.reindex K (fun _ => V) σ
        (PiTensorProduct.tprod K w)) (funext fun a =>
          DirectSum.decompose_of_mem_same 𝓥 (hv a))).trans ?_
      exact PiTensorProduct.reindex_tprod σ v
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
      rw [(PiTensorProduct.tprod K).map_coord_zero a
        (DirectSum.decompose_of_mem_ne 𝓥 (hv a) (Ne.symm ha)), map_zero]
  rw [TensorPower.superPermAction, LinearMap.sum_apply, Finset.sum_eq_single q]
  · exact congrArg (fun w => (((σ.superKoszulSign q : ℤˣ) : ℤ) : K) • w)
      ((hp q).trans (if_pos rfl))
  · intro p _ h
    exact (congrArg (fun w => (((σ.superKoszulSign p : ℤˣ) : ℤ) : K) • w)
      ((hp p).trans (if_neg h))).trans (smul_zero _)
  · exact fun h => absurd (Finset.mem_univ q) h

variable (b : Module.Basis I K V)

variable {𝓥 b} in
/-- The coordinates of a tensor with permuted places, for a homogeneous basis. -/
theorem repr_superPermAction {ε : I → ZMod 2} (hb : ∀ i, b i ∈ 𝓥 (ε i)) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (T : ⨂[K]^m V) (p : Fin m → I) :
    (Basis.piTensorProduct fun _ => b).repr (TensorPower.superPermAction 𝓥 σ T) p =
      (((σ.superKoszulSign fun a => ε (p (σ a)) : ℤˣ) : ℤ) : K) *
        (Basis.piTensorProduct fun _ => b).repr T fun a => p (σ a) := by
  classical
  have h := (Basis.piTensorProduct fun _ : Fin m => b).ext
    (f₁ := Finsupp.lapply p ∘ₗ (Basis.piTensorProduct fun _ => b).repr.toLinearMap ∘ₗ
      TensorPower.superPermAction 𝓥 σ)
    (f₂ := (((σ.superKoszulSign fun a => ε (p (σ a)) : ℤˣ) : ℤ) : K) •
      Finsupp.lapply (fun a => p (σ a)) ∘ₗ
        (Basis.piTensorProduct fun _ => b).repr.toLinearMap) fun q => by
    have hq : (fun c => q (σ.symm c)) = p ↔ q = fun a => p (σ a) :=
      ⟨fun h => h ▸ by simp, fun h => h ▸ by simp⟩
    have h1 : TensorPower.superPermAction 𝓥 σ (Basis.piTensorProduct (fun _ => b) q) =
        (((σ.superKoszulSign fun a => ε (q a) : ℤˣ) : ℤ) : K) •
          Basis.piTensorProduct (fun _ => b) fun c => q (σ.symm c) := by
      rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
      exact superPermAction_tprod_of_mem 𝓥 σ fun a => hb (q a)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, h1, map_smul,
      Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, hq, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun h T

/-- The coordinates of the tensors in `V ⊗ V ⊗ V ⊗ V` with respect to a basis of `V`. -/
def coords : (⨂[K]^4 V) →ₗ[K] Tensor₄ K I where
  toFun T := fun i j k l => (Basis.piTensorProduct fun _ : Fin 4 => b).repr T ![i, j, k, l]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {𝓥 b F}

/-- **The exchanges of the places `1` and `2` agree**: in the coordinates of a homogeneous basis
`LieSuper.FormData.s₁` is the action of the transposition on `V ⊗ V ⊗ V ⊗ V`. -/
theorem s₁_coords (hb : ∀ i, b i ∈ 𝓥 (F.ε i)) (T : ⨂[K]^4 V) :
    F.s₁ (coords b T) = coords b (TensorPower.superPermAction 𝓥 (Equiv.swap 0 1) T) := by
  funext i j k l
  refine Eq.trans ?_ (repr_superPermAction hb (Equiv.swap 0 1) T ![i, j, k, l]).symm
  have h : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (0 : Fin 4) 1).superKoszulSign q =
      if q 0 = 1 ∧ q 1 = 1 then -1 else 1 := by decide
  have h' : (fun a => ![i, j, k, l] (Equiv.swap (0 : Fin 4) 1 a)) = ![j, i, k, l] := by
    funext a; fin_cases a <;> rfl
  rw [h, h', FormData.s₁_apply, FormData.κ]
  congr 1
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> simp_all

/-- **The exchanges of the places `2` and `3` agree.** -/
theorem s₂_coords (hb : ∀ i, b i ∈ 𝓥 (F.ε i)) (T : ⨂[K]^4 V) :
    F.s₂ (coords b T) = coords b (TensorPower.superPermAction 𝓥 (Equiv.swap 1 2) T) := by
  funext i j k l
  refine Eq.trans ?_ (repr_superPermAction hb (Equiv.swap 1 2) T ![i, j, k, l]).symm
  have h : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (1 : Fin 4) 2).superKoszulSign q =
      if q 1 = 1 ∧ q 2 = 1 then -1 else 1 := by decide
  have h' : (fun a => ![i, j, k, l] (Equiv.swap (1 : Fin 4) 2 a)) = ![i, k, j, l] := by
    funext a; fin_cases a <;> rfl
  rw [h, h', FormData.s₂_apply, FormData.κ]
  congr 1
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> simp_all

/-- **The exchanges of the places `3` and `4` agree.** -/
theorem s₃_coords (hb : ∀ i, b i ∈ 𝓥 (F.ε i)) (T : ⨂[K]^4 V) :
    F.s₃ (coords b T) = coords b (TensorPower.superPermAction 𝓥 (Equiv.swap 2 3) T) := by
  funext i j k l
  refine Eq.trans ?_ (repr_superPermAction hb (Equiv.swap 2 3) T ![i, j, k, l]).symm
  have h : ∀ q : Fin 4 → ZMod 2, (Equiv.swap (2 : Fin 4) 3).superKoszulSign q =
      if q 2 = 1 ∧ q 3 = 1 then -1 else 1 := by decide
  have h' : (fun a => ![i, j, k, l] (Equiv.swap (2 : Fin 4) 3 a)) = ![i, j, l, k] := by
    funext a; fin_cases a <;> rfl
  rw [h, h', FormData.s₃_apply, FormData.κ]
  congr 1
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> simp_all

end Exchange

end Published3.Links.SuperTensor
