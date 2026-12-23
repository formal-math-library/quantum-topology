/-
Spectral flows of two operators which are related by an exchange.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FourfoldFlow

/-!
# Exchange of spectral flows

Isometries `J` and `J'` carry the operator `A` on one space to `B` and the operator `A'` on another
one to `B'`.  Let the maps `Q` and `Q'` between the spaces, adjoint to each other, carry `J` to `J'`
and commute with `A` and `A'` up to bounded terms, and let the complements `P` and `P'` do so, too,
but not see `J` and `J'`.  Then the flow from `A` to `B` is the flow from `A'` to `B'`.

## Main result

* `FurtherProofs.Orbifold.boundedFlow_eq_of_exchange`: the flows agree.
-/

open scoped RealInnerProductSpace
open FarTopology.InstantonClosed Module FurtherProofs.InstantonKnot
open SpectralFlow (CompactResolvent)
open SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherProofs.Orbifold

variable {X X' 𝓗 𝓗' S S' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']
  [CompleteSpace 𝓗'] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {c : S → X} {c' : S' → X'}
  {t : S →ₗᵢ[ℝ] 𝓗} {t' : S' →ₗᵢ[ℝ] 𝓗'} {K L : 𝓗 →L[ℝ] 𝓗} {K' L' : 𝓗' →L[ℝ] 𝓗'}
  {A B : End ℝ S} {A' B' : End ℝ S'} {J : S ≃ₗᵢ[ℝ] S} {J' : S' ≃ₗᵢ[ℝ] S'} {P : End ℝ S}
  {Q : S' →ₗ[ℝ] S} {Q' : S →ₗ[ℝ] S'} {P' : End ℝ S'}

/-- The exchange of the parts of a pair. -/
private def exchange (P : End ℝ S) (Q : S' →ₗ[ℝ] S) (Q' : S →ₗ[ℝ] S') (P' : End ℝ S') :
    End ℝ (WithLp 2 (S × S')) :=
  (WithLp.linearEquiv 2 ℝ (S × S')).symm.conj ((P.coprod Q).prod (Q'.coprod (-P')))

/-- The first part of the exchange. -/
private theorem exchange_fst (z : WithLp 2 (S × S')) :
    (exchange P Q Q' P' z).fst = P z.fst + Q z.snd := rfl

/-- The second part of the exchange. -/
private theorem exchange_snd (z : WithLp 2 (S × S')) :
    (exchange P Q Q' P' z).snd = Q' z.fst - P' z.snd := (sub_eq_add_neg _ _).symm

/-- The exchange is an isometry. -/
private theorem exists_exchange (hP : P.IsSymmetric) (hP' : P'.IsSymmetric)
    (hQ : ∀ a b, ⟪Q a, b⟫ = ⟪a, Q' b⟫) (h₁ : ∀ a, P (P a) + Q (Q' a) = a)
    (h₂ : ∀ a, P' (P' a) + Q' (Q a) = a) (h₃ : ∀ a, P (Q a) = Q (P' a)) :
    ∃ f : WithLp 2 (S × S') ≃ₗᵢ[ℝ] WithLp 2 (S × S'), ∀ z, f z = exchange P Q Q' P' z := by
  have h₄ (a : S) : Q' (P a) = P' (Q' a) := ext_inner_left ℝ fun b ↦ by
    rw [← hQ, ← hP, h₃, hQ, hP']
  have hinv (z) : exchange P Q Q' P' (exchange P Q Q' P' z) = z := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ((exchange_fst _).trans ?_)
      ((exchange_snd _).trans ?_)) <;>
      rw [exchange_fst, exchange_snd, map_add, map_sub]
    · rw [h₃, add_add_sub_cancel]
      exact h₁ _
    · rw [h₄, add_sub_sub_cancel, add_comm]
      exact h₂ _
  have hsymm (z w) : ⟪exchange P Q Q' P' z, w⟫ = ⟪z, exchange P Q Q' P' w⟫ := by
    have h5 : ⟪Q' z.fst, w.snd⟫ = ⟪z.fst, Q w.snd⟫ := by
      rw [real_inner_comm, ← hQ, real_inner_comm]
    refine (congrArg₂ (· + ·) ((congrArg (⟪·, w.fst⟫) (exchange_fst z)).trans
      (inner_add_left _ _ _)) ((congrArg (⟪·, w.snd⟫) (exchange_snd z)).trans
      (inner_sub_left _ _ _))).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      ((congrArg (⟪z.fst, ·⟫) (exchange_fst w)).trans (inner_add_right _ _ _))
      ((congrArg (⟪z.snd, ·⟫) (exchange_snd w)).trans (inner_sub_right _ _ _))).symm)
    rw [hP, hP', hQ, h5]
    ring
  refine ⟨.mk (.ofInvolutive _ hinv) fun z ↦ ?_, fun _ ↦ rfl⟩
  have h6 := hsymm z (exchange P Q Q' P' z)
  rw [hinv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h6
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h6

/-- **Exchange of flows.** -/
theorem boundedFlow_eq_of_exchange (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : ∀ s, perturbed j T L (c s) = t (B s)) (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s))
    (hB' : ∀ s, perturbed j' T' L' (c' s) = t' (B' s)) (hJA : ∀ s, B (J s) = J (A s))
    (hJA' : ∀ s, B' (J' s) = J' (A' s)) (hP : P.IsSymmetric) (hP' : P'.IsSymmetric)
    (hQ : ∀ a b, ⟪Q a, b⟫ = ⟪a, Q' b⟫) (h₁ : ∀ a, P (P a) + Q (Q' a) = a)
    (h₂ : ∀ a, P' (P' a) + Q' (Q a) = a) (h₃ : ∀ a, P (Q a) = Q (P' a))
    (hAP : ∃ C : ℝ, ∀ s, ‖A (P s) - P (A s)‖ ≤ C * ‖s‖)
    (hAQ : ∃ C : ℝ, ∀ s, ‖A (Q s) - Q (A' s)‖ ≤ C * ‖s‖)
    (hAQ' : ∃ C : ℝ, ∀ s, ‖A' (Q' s) - Q' (A s)‖ ≤ C * ‖s‖)
    (hAP' : ∃ C : ℝ, ∀ s, ‖A' (P' s) - P' (A' s)‖ ≤ C * ‖s‖) (hJP : ∀ s, P (J s) = P s)
    (hJQ : ∀ s, J' (Q' s) = Q' (J s)) (hJP' : ∀ s, J' (P' s) = P' s) :
    boundedFlow j T K L = boundedFlow j' T' K' L' := by
  obtain ⟨f, hf⟩ := exists_exchange hP hP' hQ h₁ h₂ h₃
  have hfA : ∃ C : ℝ, ∀ z, ‖pairEnd A A' (f z) - f (pairEnd A A' z)‖ ≤ C * ‖z‖ := by
    obtain ⟨C₁, hC₁⟩ := hAP
    obtain ⟨C₂, hC₂⟩ := hAQ
    obtain ⟨C₃, hC₃⟩ := hAQ'
    obtain ⟨C₄, hC₄⟩ := hAP'
    refine ⟨|C₁| + |C₂| + (|C₃| + |C₄|), fun z ↦ ?_⟩
    have hw (w : WithLp 2 (S × S')) : ‖w‖ ≤ ‖w.fst‖ + ‖w.snd‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg w.fst, norm_nonneg w.snd]
    have h₄ {a b C : ℝ} (h : a ≤ C * b) (hb : 0 ≤ b) (hz : b ≤ ‖z‖) : a ≤ |C| * ‖z‖ :=
      h.trans (mul_le_mul (le_abs_self C) hz hb (abs_nonneg C))
    have h₅ : ‖z.fst‖ ≤ ‖z‖ := WithLp.norm_fst_le ..
    have h₆ : ‖z.snd‖ ≤ ‖z‖ := WithLp.norm_snd_le ..
    rw [hf, hf, add_mul, add_mul, add_mul]
    refine (hw _).trans (add_le_add ?_ ?_)
    · refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans (add_le_add
        (h₄ (hC₁ z.fst) (norm_nonneg _) h₅) (h₄ (hC₂ z.snd) (norm_nonneg _) h₆)))
      show A (P z.fst + Q z.snd) - (P (A z.fst) + Q (A' z.snd)) = _
      rw [map_add, add_sub_add_comm]
    · refine (congrArg norm ?_).trans_le ((norm_sub_le _ _).trans (add_le_add
        (h₄ (hC₃ z.fst) (norm_nonneg _) h₅) (h₄ (hC₄ z.snd) (norm_nonneg _) h₆)))
      show A' (exchange P Q Q' P' z).snd - (exchange P Q Q' P' (pairEnd A A' z)).snd = _
      rw [exchange_snd, exchange_snd, map_sub, sub_sub_sub_comm]
      rfl
  have hfJ (z) : pairIsometry (.refl ℝ S) J' (f z) = f (pairIsometry J (.refl ℝ S') z) := by
    rw [hf, hf]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · exact congrArg (· + Q z.snd) (hJP z.fst).symm
    · refine (congrArg J' (exchange_snd (P := P) (Q := Q) z)).trans
        (Eq.trans ?_ (exchange_snd _).symm)
      exact (map_sub J' _ _).trans (congrArg₂ (· - ·) (hJQ _) (hJP' _))
  have hTT := compactResolvent_pairOp hT hT'
  have hcc := hasCore_pair hT hT' hc hc' ht ht'
  have htt := pairOp_eq ht ht'
  have h₄ := pairEnd_pairIsometry hJA (J' := .refl ℝ S') (A' := A') fun _ ↦ rfl
  have h₅ := pairEnd_pairIsometry (J := .refl ℝ S) (A := A) (fun _ ↦ rfl) hJA'
  have h := boundedFlow_eq_of_norm_sub_le hTT hTT hcc hcc htt htt (pairBounded_mem_symmOps hK hK')
    (pairBounded_mem_symmOps hL hK') (pairBounded_mem_symmOps hK hK')
    (pairBounded_mem_symmOps hK hL') (perturbed_pairOp_eq hA hA') (perturbed_pairOp_eq hB hA')
    (perturbed_pairOp_eq hA hA') (perturbed_pairOp_eq hA hB') f hfA ?_ hfJ h₄ h₅
  · rw [boundedFlow_pair hT hT' hK hK hK' hL', boundedFlow_pair hT hT' hK hL hK' hK',
      boundedFlow_self hT hK, boundedFlow_self hT' hK', zero_add, add_zero] at h
    exact h.symm
  · obtain ⟨C, hC⟩ := hfA
    refine ⟨C, fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (pairIsometry J (.refl ℝ S')).surjective z
    rw [← hfJ, h₄, h₅, ← hfJ, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact hC z

end FurtherProofs.Orbifold
