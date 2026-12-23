/-
Terms which run along a path and switch from one kind to another.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SquareTerms

/-!
# Switched terms

Let `K` and `N` be converging terms on `[-∞, ∞]`.  The terms `K q + θ p (N q - K q)` depend on two
times: in the second one they run along the path, and in the first one they switch between the two
kinds.  They are continuous in both times, in every order.

## Main result

* `FurtherProofs.MonopoleKnot.exists_isSquareTerm`
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace IsConverging

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : EReal → X}

/-- Converging functions are continuous. -/
theorem continuous (hf : IsConverging f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  induction a with
  | bot =>
    rw [continuousAt_iff_punctured_nhds, EReal.nhdsWithin_bot]
    exact hf.tendsto_atBot
  | coe t =>
    exact (EReal.isOpenEmbedding_coe.continuousAt_iff).1 (hf.isBddSmooth 0).continuous.continuousAt
  | top =>
    rw [continuousAt_iff_punctured_nhds, EReal.nhdsWithin_top]
    exact hf.tendsto_atTop

/-- The function from another time on. -/
theorem isBddSmooth_add (hf : IsConverging f) (q : EReal) (j : ℕ) :
    IsBddSmooth j fun t : ℝ => f (t + q) := by
  induction q with
  | bot => simpa using (const (f ⊥)).isBddSmooth j
  | coe c => simpa only [sub_neg_eq_add, EReal.coe_add] using (hf.isBddSmooth j).comp_sub_const (-c)
  | top => simpa using (const (f ⊤)).isBddSmooth j

end IsConverging

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K K' N : EReal → End ℝ S}

/-- The lifts of converging terms are converging functions. -/
private theorem HasConvergingLifts.exists_isConverging
    (h : HasConvergingLifts hT (K ⊥) (K ⊤) fun t : ℝ => K t) {n : ℕ} (hn : 2 ≤ n) :
    ∃ L : EReal → Completion S →L[ℝ] Completion S, IsConverging L ∧
      ∀ a v, L a (hT.embed n v) = hT.embed n (K a v) := by
  obtain ⟨L, L₀, L₁, hL, h₀, h₁, hv⟩ := h n hn
  refine ⟨EReal.rec (motive := fun _ => Completion S →L[ℝ] Completion S) L₀ L L₁, ⟨hL, h₀, h₁⟩,
    fun a v => ?_⟩
  induction a with
  | bot => exact (hv v).2.1
  | coe t => exact (hv v).1 t
  | top => exact (hv v).2.2

/-- Converging terms have formal adjoints at both ends. -/
private theorem IsConvergingTerm.inner_apply (h : IsConvergingTerm hT (K ⊥) (K ⊤) (K' ⊥) (K' ⊤)
    (fun t : ℝ => K t) fun t : ℝ => K' t) (a : EReal) (v w : S) : ⟪K a v, w⟫ = ⟪v, K' a w⟫ := by
  obtain ⟨L, hL, hLK⟩ := h.left.exists_isConverging le_rfl
  obtain ⟨L', hL', hLK'⟩ := h.right.exists_isConverging le_rfl
  have h1 (t : ℝ) : HasAdjointLifts hT (K t) (K' t) (L t, L' t) :=
    ⟨h.inner_eq t, hLK t, hLK' t⟩
  induction a with
  | bot => exact (HasAdjointLifts.of_tendsto h1 (hL.tendsto_atBot.prodMk_nhds hL'.tendsto_atBot)
      (hLK ⊥) (hLK' ⊥)).inner_eq v w
  | coe t => exact h.inner_eq t v w
  | top => exact (HasAdjointLifts.of_tendsto h1 (hL.tendsto_atTop.prodMk_nhds hL'.tendsto_atTop)
      (hLK ⊤) (hLK' ⊤)).inner_eq v w

/-- **Switched terms** are continuous in both times, and so are their formal adjoints. -/
theorem exists_isSquareTerm (hK : K ∈ convergingTerms hT) (hN : N ∈ convergingTerms hT)
    {θ : EReal → ℝ} (hθ : IsConverging θ) :
    ∃ (k' : EReal → EReal → End ℝ S) (B : C(EReal × EReal, Completion S →L[ℝ] Completion S)),
      IsSquareTerm hT (fun p q => K q + θ p • (N q - K q)) B ∧
        ∀ p q (v : S), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v := by
  obtain ⟨K', hK⟩ := hK
  obtain ⟨N', hN⟩ := hN
  have hl {K N : EReal → End ℝ S} (h : HasConvergingLifts hT (K ⊥) (K ⊤) fun t : ℝ => K t)
      (h' : HasConvergingLifts hT (N ⊥) (N ⊤) fun t : ℝ => N t) {n : ℕ} (hn : 2 ≤ n) :
      ∃ L : C(EReal × EReal, Completion S →L[ℝ] Completion S),
        (∀ p q j, IsBddSmooth j (diagonal L p q)) ∧
          ∀ p q v, L (p, q) (hT.embed n v) = hT.embed n ((K q + θ p • (N q - K q)) v) := by
    obtain ⟨L, hL, hLK⟩ := h.exists_isConverging hn
    obtain ⟨L', hL', hLN⟩ := h'.exists_isConverging hn
    refine ⟨⟨fun z => L z.2 + θ z.1 • (L' z.2 - L z.2), ?_⟩, fun p q j => ?_, fun p q v => ?_⟩
    · exact (hL.continuous.comp continuous_snd).add ((hθ.continuous.comp continuous_fst).smul
        ((hL'.continuous.comp continuous_snd).sub (hL.continuous.comp continuous_snd)))
    · exact (hL.isBddSmooth_add q j).add ((hθ.isBddSmooth_add p j).bilinear
        ((hL'.isBddSmooth_add q j).sub (hL.isBddSmooth_add q j)) (ContinuousLinearMap.lsmul ℝ ℝ))
    · simp [hLK, hLN]
  obtain ⟨L, -, hL⟩ := hl hK.left hN.left le_rfl
  obtain ⟨L', -, hL'⟩ := hl hK.right hN.right le_rfl
  have h (z : EReal × EReal) : HasAdjointLifts hT (K z.2 + θ z.1 • (N z.2 - K z.2))
      (K' z.2 + θ z.1 • (N' z.2 - K' z.2)) (L z, L' z) :=
    ⟨fun v w => by simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hK.inner_apply, hN.inner_apply],
      hL z.1 z.2, hL' z.1 z.2⟩
  refine ⟨fun p q => K' q + θ p • (N' q - K' q), ⟨fun z => (h z).extension, ?_⟩,
    ⟨fun p q => (h (p, q)).extension_coe, hl hK.left hN.left⟩, fun p q v => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun z' => (h z').norm_extension_sub_le (h z)) ?_)
    exact tendsto_iff_norm_sub_tendsto_zero.1 (L.continuous.prodMk L'.continuous).continuousAt
  · refine ext_inner_left ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (h (p, q)).inner_extension x v

end FurtherProofs.MonopoleKnot
