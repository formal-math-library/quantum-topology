/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.KTheory.TwistingLifts

/-!
# The other bracketing of a triple product of twistings

Let `τ` be the product of three twistings, the first two multiplied first.  If the last two have a
product as well, `τ` is the product of the first twisting with it, and the two bracketings agree.

## Main results

* `KTheory.exists_tensor_assoc`: the other bracketing of a tensor product of Hilbert spaces.
* `KTheory.CompactOperatorBundle.Pairing.exists_isAssociated`: that of a product of twistings.
-/

open Set Topology

noncomputable section

namespace KTheory

section tensor

variable {E₁ E₂ E₃ E₁₂ E₂₃ E : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [CompleteSpace E₃]
  [NormedAddCommGroup E₁₂] [InnerProductSpace ℂ E₁₂] [CompleteSpace E₁₂]
  [NormedAddCommGroup E₂₃] [InnerProductSpace ℂ E₂₃] [CompleteSpace E₂₃]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace E₃] [CompleteSpace E₁₂]
  [CompleteSpace E] in
/-- Operators that agree on triple tensors are equal. -/
theorem ext_of_tripleTensor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T₁₂ : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E₁₂} {T : E₁₂ →ₗ[ℂ] E₃ →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₁₂ : (Submodule.span ℂ (range fun q : E₁ × E₂ => T₁₂ q.1 q.2)).topologicalClosure = ⊤)
    (hd : (Submodule.span ℂ (range fun q : E₁₂ × E₃ => T q.1 q.2)).topologicalClosure = ⊤)
    {A B : E →L[ℂ] F} (h : ∀ x y z, A (T (T₁₂ x y) z) = B (T (T₁₂ x y) z)) : A = B := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
    (forall_mem_range.2 fun q => ?_)
  let S : E₁₂ →L[ℂ] E := (T.flip q.2).mkContinuous ‖q.2‖ fun v => by
    rw [LinearMap.flip_apply, norm_tensor_eq hT, mul_comm]
  exact congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on (f := A ∘L S) (g := B ∘L S)
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hd₁₂)
    (forall_mem_range.2 fun r => h r.1 r.2 q.2))) q.1

omit [CompleteSpace E₂₃] in
/-- **The other bracketing of a tensor product of Hilbert spaces.** -/
theorem exists_tensor_assoc [Nontrivial E₁] {T₁₂ : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E₁₂}
    {T : E₁₂ →ₗ[ℂ] E₃ →ₗ[ℂ] E} {T₂₃ : E₂ →ₗ[ℂ] E₃ →ₗ[ℂ] E₂₃}
    (hT₁₂ : ∀ v v' w w', inner ℂ (T₁₂ v w) (T₁₂ v' w') = inner ℂ v v' * inner ℂ w w')
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hT₂₃ : ∀ v v' w w', inner ℂ (T₂₃ v w) (T₂₃ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₁₂ : (Submodule.span ℂ (range fun q : E₁ × E₂ => T₁₂ q.1 q.2)).topologicalClosure = ⊤)
    (hd : (Submodule.span ℂ (range fun q : E₁₂ × E₃ => T q.1 q.2)).topologicalClosure = ⊤)
    (hd₂₃ : (Submodule.span ℂ (range fun q : E₂ × E₃ => T₂₃ q.1 q.2)).topologicalClosure = ⊤) :
    ∃ T' : E₁ →ₗ[ℂ] E₂₃ →ₗ[ℂ] E,
      (∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : E₁ × E₂₃ => T' q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ x y z, T' x (T₂₃ y z) = T (T₁₂ x y) z := by
  obtain ⟨e, he⟩ := exists_norm_eq E₁ zero_le_one
  obtain ⟨L₁₂, -, hL₁₂, -⟩ := exists_tensorOperators hT₁₂ hd₁₂
  obtain ⟨L, -, hL, -⟩ := exists_tensorOperators hT hd
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (fun q : E₂ × E₃ => T₂₃ q.1 q.2)
    (fun q => T (T₁₂ e q.1) q.2) hd₂₃ fun q r => by
      rw [hT₂₃, hT, hT₁₂, inner_self_eq_norm_sq_to_K, he]
      simp
  let S : E₁ → E₂₃ →L[ℂ] E := fun x =>
    L (L₁₂ (InnerProductSpace.rankOne ℂ x e)) ∘L J.toContinuousLinearMap
  have hS : ∀ x y z, S x (T₂₃ y z) = T (T₁₂ x y) z := fun x y z => by
    change L (L₁₂ (InnerProductSpace.rankOne ℂ x e)) (J (T₂₃ y z)) = _
    rw [hJ (y, z), hL, hL₁₂, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he]
    simp
  have hext : ∀ {A B : E₂₃ →L[ℂ] E}, (∀ y z, A (T₂₃ y z) = B (T₂₃ y z)) → A = B := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd₂₃)
      (forall_mem_range.2 fun q => h q.1 q.2)
  let T' : E₁ →ₗ[ℂ] E₂₃ →ₗ[ℂ] E :=
    { toFun := fun x => (S x).toLinearMap
      map_add' := fun x x' => congrArg ContinuousLinearMap.toLinearMap
        (hext (A := S (x + x')) (B := S x + S x') fun y z => by simp [hS])
      map_smul' := fun c x => congrArg ContinuousLinearMap.toLinearMap
        (hext (A := S (c • x)) (B := c • S x) fun y z => by simp [hS]) }
  have h₁ : ∀ x x' y z w, inner ℂ (S x (T₂₃ y z)) (S x' w) = inner ℂ x x' * inner ℂ (T₂₃ y z) w :=
    fun x x' y z w => congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (S x (T₂₃ y z)) ∘L S x') (g := inner ℂ x x' • innerSL ℂ (T₂₃ y z))
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hd₂₃) (forall_mem_range.2 fun q => by
        simp [hS, hT, hT₁₂, hT₂₃, mul_assoc]))) w
  refine ⟨T', fun x x' v w => ?_, ?_, hS⟩
  · change inner ℂ (S x v) (S x' w) = _
    rw [← inner_conj_symm]
    have h := congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (S x' w) ∘L S x) (g := inner ℂ x' x • innerSL ℂ w)
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hd₂₃) (forall_mem_range.2 fun q => by
        change inner ℂ (S x' w) (S x (T₂₃ q.1 q.2)) = inner ℂ x' x * inner ℂ w (T₂₃ q.1 q.2)
        rw [← inner_conj_symm, h₁, map_mul, inner_conj_symm, inner_conj_symm]))) v
    change inner ℂ (S x' w) (S x v) = inner ℂ x' x * inner ℂ w v at h
    rw [h, map_mul, inner_conj_symm, inner_conj_symm]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have hm : ∀ x y z, S x (T₂₃ y z) ∈ Submodule.span ℂ (range fun q : E₁ × E₂₃ => T' q.1 q.2) :=
      fun x y z => Submodule.subset_span ⟨(x, T₂₃ y z), rfl⟩
    have h := ext_of_tripleTensor hT hd₁₂ hd (A := innerSL ℂ v) (B := 0) fun x y z => by
      rw [innerSL_apply_apply, ← hS, zero_apply]
      exact Submodule.inner_left_of_mem_orthogonal (hm x y z) hv
    exact inner_self_eq_zero.1 (congrFun (congrArg DFunLike.coe h) v)

end tensor

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X₃ X₁₂ X₂₃ X H₁ H₂ H₃ H₁₂ H₂₃ H P₁ P₂ P₃ P₁₂ P₂₃ P : Type}
  [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  [TopologicalSpace X₁₂] [MulAction G X₁₂] [ContinuousSMul G X₁₂]
  [TopologicalSpace X₂₃] [MulAction G X₂₃] [ContinuousSMul G X₂₃]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] [Nontrivial H₁₂]
  [NormedAddCommGroup H₂₃] [InnerProductSpace ℂ H₂₃] [CompleteSpace H₂₃] [Nontrivial H₂₃]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace P₁₂] [MulAction G P₁₂]
  [TopologicalSpace P₂₃] [MulAction G P₂₃] [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₃ : CompactOperatorBundle G X₃ H₃ P₃} {τ₁₂ : CompactOperatorBundle G X₁₂ H₁₂ P₁₂}
  {τ₂₃ : CompactOperatorBundle G X₂₃ H₂₃ P₂₃} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X₁₂} {g : EquivariantMap G (X₁₂ × X₃) X}
  {f' : EquivariantMap G (X₂ × X₃) X₂₃} {g' : EquivariantMap G (X₁ × X₂₃) X}

/-- Moving the last two factors of a triple product of frames. -/
theorem frame_act_middle_last (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g) (p : P₁) (q : P₂)
    (r : P₃) (a : unitary (H₂ →L[ℂ] H₂)) (b : unitary (H₃ →L[ℂ] H₃)) :
    ∃ w : unitary (H →L[ℂ] H),
      (∀ x y z, (w : H →L[ℂ] H) (ν.tensor (μ.tensor x y) z) =
        ν.tensor (μ.tensor x ((a : H₂ →L[ℂ] H₂) y)) ((b : H₃ →L[ℂ] H₃) z)) ∧
      ν.frame (μ.frame p (τ₂.act q a)) (τ₃.act r b) = τ.act (ν.frame (μ.frame p q) r) w := by
  obtain ⟨c, hc, h⟩ := μ.frame_act_right p q a
  obtain ⟨w, hw, h'⟩ := ν.exists_frame_act (μ.frame p q) r c b
  exact ⟨w, fun x y z => by
    rw [hw, hc, mul_apply_eq_comp, ν.right_tensor, ν.left_tensor, μ.right_tensor], by rw [h, h']⟩

variable {T : H₁ →ₗ[ℂ] H₂₃ →ₗ[ℂ] H}
  {θ : unitary (H₁ →L[ℂ] H₁) × unitary (H₂₃ →L[ℂ] H₂₃) →* unitary (H →L[ℂ] H)}

/-- The product of a frame of the first twisting with one of the product of the other two. -/
theorem exists_tripleFrame (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (μ' : Pairing τ₂ τ₃ τ₂₃ f') (hf' : IsHomeomorph f'.1)
    (hTe : ∀ x y z, T x (μ'.tensor y z) = ν.tensor (μ.tensor x y) z)
    (hθ : ∀ u v x y, (θ (u, v) : H →L[ℂ] H) (T x y) =
      T ((u : H₁ →L[ℂ] H₁) x) ((v : H₂₃ →L[ℂ] H₂₃) y))
    (hθp : ∀ a b u v, θ (phase a * u, phase b * v) = phase (a + b) * θ (u, v)) :
    ∃ F : P₁ → P₂₃ → P, ∀ p q r u, F p (τ₂₃.act (μ'.frame q r) u) =
      τ.act (ν.frame (μ.frame p q) r) (θ (1, u)) := by
  have hwell : ∀ p q r u q' r' u', τ₂₃.act (μ'.frame q r) u = τ₂₃.act (μ'.frame q' r') u' →
      τ.act (ν.frame (μ.frame p q) r) (θ (1, u)) =
        τ.act (ν.frame (μ.frame p q') r') (θ (1, u')) := by
    intro p q r u q' r' u' he
    have hx := congrArg τ₂₃.proj he
    rw [τ₂₃.proj_act, τ₂₃.proj_act, μ'.proj_frame, μ'.proj_frame] at hx
    have hx' := hf'.injective hx
    obtain ⟨a, rfl⟩ := τ₂.exists_act_eq q q' (congrArg Prod.fst hx')
    obtain ⟨b, rfl⟩ := τ₃.exists_act_eq r r' (congrArg Prod.snd hx')
    obtain ⟨w, hw, hwf⟩ := μ'.exists_frame_act q r a b
    obtain ⟨w', hw', hwf'⟩ := frame_act_middle_last μ ν p q r a b
    rw [hwf, τ₂₃.act_mul] at he
    obtain ⟨e, rfl⟩ := τ₂₃.exists_phase_of_act_eq he
    have hww : w' = θ (1, w) := Subtype.ext (ext_of_tripleTensor ν.inner_tensor μ.dense_tensor
      ν.dense_tensor fun x y z => by
        rw [hw', ← hTe, ← hTe x y z, hθ, hw, mul_apply_eq_comp, μ'.right_tensor, μ'.left_tensor]
        rfl)
    have h1 := hθp 0 e 1 (w * u')
    rw [phase_zero, one_mul, zero_add] at h1
    rw [h1, τ.act_phase_mul, hwf', τ.act_mul, hww, ← map_mul, Prod.mk_mul_mk, one_mul]
  choose q r u hu using μ'.exists_act_frame_eq hf'.surjective
  exact ⟨fun p s => τ.act (ν.frame (μ.frame p (q s)) (r s)) (θ (1, u s)),
    fun p q r u => hwell _ _ _ _ _ _ _ (hu _)⟩

/-- This product of frames is continuous. -/
theorem continuous_tripleFrame (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (μ' : Pairing τ₂ τ₃ τ₂₃ f') (hf' : IsHomeomorph f'.1)
    (hθs : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (H₁ →L[ℂ] H₁))
      (v : Y → unitary (H₂₃ →L[ℂ] H₂₃)) (s : Set Y), IsStrongOn u s → IsStrongOn v s →
        IsStrongOn (fun y => θ (u y, v y)) s) {F : P₁ → P₂₃ → P}
    (hF : ∀ p q r u, F p (τ₂₃.act (μ'.frame q r) u) =
      τ.act (ν.frame (μ.frame p q) r) (θ (1, u))) : Continuous fun z : P₁ × P₂₃ => F z.1 z.2 := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  let e := hf'.homeomorph
  let c : P₁ × P₂₃ → X₂ × X₃ := fun z => e.symm (τ₂₃.proj z.2)
  have hc : Continuous c := e.symm.continuous.comp (τ₂₃.continuous_proj.comp continuous_snd)
  obtain ⟨U, hU, hzU, σ, hσ, hσp⟩ := τ₂.exists_section (c z₀).1
  obtain ⟨V, hV, hzV, ρ, hρ, hρp⟩ := τ₃.exists_section (c z₀).2
  have hW : IsOpen (c ⁻¹' (U ×ˢ V)) := (hU.prod hV).preimage hc
  have hσc : ContinuousOn (fun z => σ (c z).1) (c ⁻¹' (U ×ˢ V)) :=
    hσ.comp hc.fst.continuousOn fun z hz => hz.1
  have hρc : ContinuousOn (fun z => ρ (c z).2) (c ⁻¹' (U ×ˢ V)) :=
    hρ.comp hc.snd.continuousOn fun z hz => hz.2
  obtain ⟨O, hO, hzO, hOW, u, hu, hu'⟩ := τ₂₃.exists_act_lift_near (f := Prod.snd)
    (g := fun z : P₁ × P₂₃ => μ'.frame (σ (c z).1) (ρ (c z).2)) hW continuous_snd.continuousOn
    (μ'.continuous_frame.comp_continuousOn (hσc.prodMk hρc)) (fun z hz => by
      rw [μ'.proj_frame, hσp _ hz.1, hρp _ hz.2, Prod.mk.eta]
      exact (e.apply_symm_apply _).symm) (y₀ := z₀) ⟨hzU, hzV⟩
  refine (ContinuousOn.congr (τ.continuousOn_act_of_strong
    (hθs (fun _ => 1) u O (isStrongOn_const 1 O) hu) (ν.continuous_frame.comp_continuousOn
      ((μ.continuous_frame.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (hσc.mono hOW))).prodMk (hρc.mono hOW)))) fun z hz => ?_).continuousAt (hO.mem_nhds hzO)
  rw [← hu' z hz, hF]
  rfl

/-- **The other bracketing of a triple product.** -/
theorem exists_isAssociated (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (μ' : Pairing τ₂ τ₃ τ₂₃ f') (hf' : IsHomeomorph f'.1)
    (h : ∀ x₁ x₂ x₃, g'.1 (x₁, f'.1 (x₂, x₃)) = g.1 (f.1 (x₁, x₂), x₃)) :
    ∃ ν' : Pairing τ₁ τ₂₃ τ g', IsAssociated μ ν μ' ν' := by
  obtain ⟨T, hT, hd, hTe⟩ := exists_tensor_assoc μ.inner_tensor ν.inner_tensor μ'.inner_tensor
    μ.dense_tensor ν.dense_tensor μ'.dense_tensor
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨θ, hθ, hθp, hθs⟩ := exists_tensorUnitary hT hd
  obtain ⟨F, hF⟩ := exists_tripleFrame μ ν μ' hf' hTe hθ hθp
  have hext : ∀ {A B : H →L[ℂ] H}, (∀ x y z, A (ν.tensor (μ.tensor x y) z) =
      B (ν.tensor (μ.tensor x y) z)) → A = B := fun h' =>
    ext_of_tripleTensor ν.inner_tensor μ.dense_tensor ν.dense_tensor h'
  have hθL : ∀ a, (θ (a, 1) : H →L[ℂ] H) = L (a : H₁ →L[ℂ] H₁) := fun a => hext fun x y z => by
    rw [← hTe, hθ, hL]
    rfl
  have hθR : ∀ b, (θ (1, b) : H →L[ℂ] H) = R (b : H₂₃ →L[ℂ] H₂₃) := fun b => hext fun x y z => by
    rw [← hTe, hθ, hR]
    rfl
  have hlift := μ'.exists_act_frame_eq hf'.surjective
  have hFl : ∀ p s a, F (τ₁.act p a) s = τ.act (F p s) (θ (a, 1)) := fun p s a => by
    obtain ⟨q, r, u, rfl⟩ := hlift s
    obtain ⟨c, hc, h₁⟩ := μ.frame_act_left p q a
    obtain ⟨w, hw, h₂⟩ := ν.frame_act_left (μ.frame p q) r c
    have hww : w = θ (a, 1) := Subtype.ext (hext fun x y z => by
      rw [hw, hc, ν.left_tensor, μ.left_tensor, ← hTe, ← hTe x y z, hθ]
      rfl)
    rw [hF, hF, h₁, h₂, τ.act_mul, τ.act_mul, hww, ← map_mul, ← map_mul, Prod.mk_mul_mk,
      Prod.mk_mul_mk, one_mul, one_mul, mul_one, mul_one]
  have hFr : ∀ p s b, F p (τ₂₃.act s b) = τ.act (F p s) (θ (1, b)) := fun p s b => by
    obtain ⟨q, r, u, rfl⟩ := hlift s
    rw [τ₂₃.act_mul, hF, hF, τ.act_mul, ← map_mul, Prod.mk_mul_mk, one_mul]
  refine ⟨{
    tensor := T
    inner_tensor := hT
    dense_tensor := hd
    left := L
    left_tensor := hL
    right := R
    right_tensor := hR
    frame := F
    continuous_frame := continuous_tripleFrame μ ν μ' hf' hθs hF
    proj_frame := fun p s => ?_
    frame_smul := fun k p s => ?_
    frame_act_left := fun p s a => ⟨θ (a, 1), hθL a, hFl p s a⟩
    frame_act_right := fun p s b => ⟨θ (1, b), hθR b, hFr p s b⟩ }, ⟨fun p q r => ?_,
      fun A => hext fun x y z => ?_, fun A => hext fun x y z => ?_, fun A => hext fun x y z => ?_⟩⟩
  · obtain ⟨q, r, u, rfl⟩ := hlift s
    rw [hF, τ.proj_act, ν.proj_frame, μ.proj_frame, τ₂₃.proj_act, μ'.proj_frame, h]
  · obtain ⟨q, r, u, rfl⟩ := hlift s
    rw [τ₂₃.smul_act, ← μ'.frame_smul, hF, hF, μ.frame_smul, ν.frame_smul, τ.smul_act]
  · have h₁ := hF p q r 1
    rw [τ₂₃.act_one, Prod.mk_one_one, map_one, τ.act_one] at h₁
    exact h₁.symm
  · rw [ν.left_tensor, μ.left_tensor, ← hTe, ← hTe, hL]
  · rw [ν.left_tensor, μ.right_tensor, ← hTe, ← hTe, hR, μ'.left_tensor]
  · rw [ν.right_tensor, ← hTe, ← hTe, hR, μ'.right_tensor]

end CompactOperatorBundle.Pairing

end KTheory
