/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.FurtherNotions.TwistedPairing.TensorFrames

/-!
# The pairing of two twistings by projective representations

The tensor product of two projective unitary representations of a group is one, and the twistings
that they give pair with that of the tensor product.  So twistings by central extensions add.

## Main results

* `FurtherNotions.TwistedPairing.exists_tensorPairing`: the pairing.
* `FurtherNotions.TwistedPairing.exists_pauliPairing`: the twisting of the Pauli matrices, which does
  not come from a representation, pairs with itself to one that does.
-/

noncomputable section

open Set KTheory CompactOperatorBundle

namespace FurtherNotions.TwistedPairing

variable {G E₁ E₂ E X₁ X₂ X : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [Nontrivial E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [Nontrivial E₂]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **The twistings by two projective representations pair with that by their tensor product.** -/
theorem exists_tensorPairing {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (s₁ : ProjectiveRep G E₁) (hs₁ : Continuous fun q : G × Frame E₁ => q.2.conj (s₁.1 q.1))
    (s₂ : ProjectiveRep G E₂) (hs₂ : Continuous fun q : G × Frame E₂ => q.2.conj (s₂.1 q.1)) :
    ∃ (s : ProjectiveRep G E) (hs : Continuous fun q : G × Frame E => q.2.conj (s.1 q.1)),
      (∀ g v w, (s.1 g : E →L[ℂ] E) (T v w) =
        T ((s₁.1 g : E₁ →L[ℂ] E₁) v) ((s₂.1 g : E₂ →L[ℂ] E₂) w)) ∧
      ∀ f : EquivariantMap G (X₁ × X₂) X,
        ∃ μ : Pairing (s₁.twisting (X := X₁) hs₁) (s₂.twisting (X := X₂) hs₂)
          (s.twisting (X := X) hs) f, μ.tensor = T := by
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hext : ∀ {A B : E →L[ℂ] E}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => h q.1 q.2)
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨θ, hθ, -, -⟩ := exists_tensorUnitary hT hd
  obtain ⟨F, hF, hFc⟩ := exists_tensorFrame hT hd hθ
  let s : ProjectiveRep G E := ⟨fun g => θ (s₁.1 g, s₂.1 g), by
    obtain ⟨z, hz⟩ := s₁.2.1
    obtain ⟨z', hz'⟩ := s₂.2.1
    refine ⟨z * z', hext fun x y => ?_⟩
    rw [hθ, hz, hz']
    simp [smul_smul, mul_comm], fun g h => by
    obtain ⟨z, hz, hgh⟩ := s₁.2.2 g h
    obtain ⟨z', hz', hgh'⟩ := s₂.2.2 g h
    refine ⟨z * z', by rw [norm_mul, hz, hz', one_mul], hext fun x y => ?_⟩
    rw [hθ, hgh, hgh']
    simp [smul_smul, mul_comm, hθ]⟩
  have hconj : ∀ ψ₁ ψ₂ u v, F (Frame.conj ψ₁ u) (Frame.conj ψ₂ v) = (F ψ₁ ψ₂).conj (θ (u, v)) :=
    fun ψ₁ ψ₂ u v => by
      obtain ⟨w₁, rfl⟩ := exists_one_act_eq ψ₁
      obtain ⟨w₂, rfl⟩ := exists_one_act_eq ψ₂
      rw [one_act_conj, one_act_conj, hF, hF, one_act_conj, ← map_mul]
      rfl
  have hact : ∀ ψ₁ ψ₂ u v, F (Frame.act ψ₁ u) (Frame.act ψ₂ v) = (F ψ₁ ψ₂).act (θ (u, v)) :=
    fun ψ₁ ψ₂ u v => by
      obtain ⟨w₁, rfl⟩ := exists_one_act_eq ψ₁
      obtain ⟨w₂, rfl⟩ := exists_one_act_eq ψ₂
      rw [Frame.act_mul, Frame.act_mul, hF, hF, Frame.act_mul, ← map_mul]
      rfl
  have hs : Continuous fun q : G × Frame E => q.2.conj (s.1 q.1) := by
    have h : Continuous fun g : G => (Frame.one : Frame E).act (s.1 g) := by
      have h₁ : Continuous fun g : G => (Frame.one : Frame E₁).act (s₁.1 g) :=
        (hs₁.comp (continuous_id.prodMk (continuous_const (y := Frame.one)))).congr fun _ => rfl
      have h₂ : Continuous fun g : G => (Frame.one : Frame E₂).act (s₂.1 g) :=
        (hs₂.comp (continuous_id.prodMk (continuous_const (y := Frame.one)))).congr fun _ => rfl
      exact (hFc.comp (h₁.prodMk h₂)).congr fun g => hF _ _
    refine Frame.continuous_iff_apply.2 fun K hK => ?_
    exact Frame.continuous_apply_comp (f := fun q : G × Frame E => (Frame.one.act (s.1 q.1)).1 K)
      continuous_snd
      (((Frame.continuous_apply hK).comp h).comp continuous_fst)
      fun q => Frame.isCompactOperator _ hK
  refine ⟨s, hs, fun g v w => hθ _ _ _ _, fun f => ⟨
    { tensor := T
      inner_tensor := hT
      dense_tensor := hd
      left := L
      left_tensor := hL
      right := R
      right_tensor := hR
      frame := fun p q => (f.1 (p.1, q.1), F p.2 q.2)
      continuous_frame := (f.1.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (hFc.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
      proj_frame := fun p q => rfl
      frame_smul := fun g p q => Prod.ext (f.2 g (p.1, q.1)) (hconj _ _ _ _)
      frame_act_left := fun p q u => ⟨θ (u, 1), hext fun x y => by rw [hθ, hL]; rfl,
        Prod.ext rfl (by
          have := hact p.2 q.2 u 1
          rwa [Frame.act_one] at this)⟩
      frame_act_right := fun p q v => ⟨θ (1, v), hext fun x y => by rw [hθ, hR]; rfl,
        Prod.ext rfl (by
          have := hact p.2 q.2 1 v
          rwa [Frame.act_one] at this)⟩ }, rfl⟩⟩

/-- The Pauli matrices multiply up to signs. -/
theorem exists_pauliUnitary_mul (g h : ℤˣ × ℤˣ) :
    ∃ c : ℂ, c * c = 1 ∧
      (pauliUnitary (g * h) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        c • ((pauliUnitary g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          pauliUnitary h) := by
  obtain ⟨c, hc, hcomm⟩ := signPower_pauliZ_mul_signPower_pauliX g.2 h.1
  refine ⟨c, hc, ?_⟩
  rw [coe_pauliUnitary, coe_pauliUnitary, coe_pauliUnitary, ← map_mul, ← map_smul, Prod.fst_mul,
    Prod.snd_mul, signPower_mul pauliX_mul_pauliX, signPower_mul pauliZ_mul_pauliZ]
  congr 1
  rw [Matrix.mul_assoc (signPower pauliX g.1) (signPower pauliZ g.2),
    ← Matrix.mul_assoc (signPower pauliZ g.2) (signPower pauliX h.1), hcomm, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hc, one_smul]
  simp only [Matrix.mul_assoc]

/-- **Example.** The twisting of the Pauli matrices pairs with itself to the twisting of a
representation, though it is not itself one: its class has order two. -/
theorem exists_pauliPairing {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) =>
      T q.1 q.2)).topologicalClosure = ⊤)
    {X₁ X₂ X : Type*} [TopologicalSpace X₁] [MulAction (ℤˣ × ℤˣ) X₁] [ContinuousSMul (ℤˣ × ℤˣ) X₁]
    [TopologicalSpace X₂] [MulAction (ℤˣ × ℤˣ) X₂] [ContinuousSMul (ℤˣ × ℤˣ) X₂]
    [TopologicalSpace X] [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X]
    (f : EquivariantMap (ℤˣ × ℤˣ) (X₁ × X₂) X) :
    ∃ (s : ProjectiveRep (ℤˣ × ℤˣ) E)
      (hs : Continuous fun q : (ℤˣ × ℤˣ) × Frame E => q.2.conj (s.1 q.1))
      (φ : ℤˣ × ℤˣ →* unitary (E →L[ℂ] E)), (∀ g, s.1 g = φ g) ∧
      Nonempty (Pairing (pauliTwisting X₁) (pauliTwisting X₂) (s.twisting (X := X) hs) f) := by
  obtain ⟨s, hs, h, hμ⟩ := exists_tensorPairing (X₁ := X₁) (X₂ := X₂) (X := X) hT hd
    pauliProjectiveRep pauliProjectiveRep.continuous_conj_of_discreteTopology
    pauliProjectiveRep pauliProjectiveRep.continuous_conj_of_discreteTopology
  obtain ⟨μ, -⟩ := hμ f
  have hmul : ∀ g k, s.1 (g * k) = s.1 g * s.1 k := fun g k => by
    obtain ⟨c, hc, hgk⟩ := exists_pauliUnitary_mul g k
    refine Subtype.ext (ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hd) (forall_mem_range.2 fun q => ?_))
    have hgk' : (pauliProjectiveRep.1 (g * k) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = _ := hgk
    rw [h, hgk']
    change T (c • _) (c • _) = (s.1 g : E →L[ℂ] E) ((s.1 k : E →L[ℂ] E) (T q.1 q.2))
    rw [h, h, map_smul, map_smul, LinearMap.smul_apply, smul_smul, hc, one_smul]
    rfl
  exact ⟨s, hs, MonoidHom.mk' s.1 hmul, fun _ => rfl, ⟨μ⟩⟩

end FurtherNotions.TwistedPairing
