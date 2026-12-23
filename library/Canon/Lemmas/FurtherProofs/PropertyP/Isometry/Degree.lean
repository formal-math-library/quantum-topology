/-
The degree of isometric halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDegree
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.CirclePieces

/-!
# The degree of isometric halves

If an isometry of two halves of twisted spaces preserves the time on the necks, then both halves
have the same degree.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.gradientTerm_push`: the terms of weights.
* `FurtherProofs.PropertyP.IsIsometry.degree_eq`: the degree.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold

open SeibergWitten (coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP.IsIsometry

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)} {ζ : M → ℝ} {ζ' : N → ℝ}

/-- The terms of corresponding weights correspond. -/
theorem gradientTerm_push (h : IsIsometry G he e' f φ) (ht : IsTwist e q) (htf : IsTwist f q)
    (hT : ∀ J, ∀ᵐ x ∂frameVolume e,
      ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1)
    (hS : ∀ F, ∀ᵐ x ∂frameVolume e,
      (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x))
    (hζ : IsWeightFunction e G ζ) (hζ' : IsWeightFunction f G ζ') (hζζ : ∀ x, ζ' (φ x) = ζ x)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    gradientTerm htf hf hζ' (twistedValue (twistForm q) imaginaryForms hf (T J)) =
      S (gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he J)) := by
  refine Subtype.ext (Lp.ext (h.ae_comp_iff.1 ?_))
  filter_upwards [h.ae_comp_iff.2 (coeFn_twistedField (hζ'.memLp_top hf) (hζ'.isTwistedField htf)
      (twistedValue (twistForm q) imaginaryForms hf (T J))),
    h.ae_comp_iff.2 (coeFn_jetValue hf (T J).1), hT J,
    hS (gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he J)),
    coeFn_twistedField (hζ.memLp_top he) (hζ.isTwistedField ht)
      (twistedValue (twistForm q) imaginaryForms he J), coeFn_jetValue he J.1]
    with x h1 h2 h3 h4 h5 h6
  have h7 : ∀ k, frameDeriv f k ζ' (φ x) = frameDeriv e' k ζ x := fun k => by
    rw [← funext hζζ]
    exact (h.isFrameIdentification.frameDeriv_comp (x := x) (mem_univ x) k
      (hζ'.contMDiff.mdifferentiableAt (by simp))).symm
  have h8 : symbolAt f deformationSymbol ζ' (φ x) = symbolAt e' deformationSymbol ζ x := by
    simp only [symbolAt, h7]
  refine h1.trans ?_
  have h9 : (twistedValue (twistForm q) imaginaryForms hf (T J)).1 (φ x) = _ := h2.trans h3
  have h10 : (twistedValue (twistForm q) imaginaryForms he J).1 x = _ := h6
  have h11 : (gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he J)).1 x = _ := h5
  rw [h4, h11, h9, h10, h8, symbolAt_turned e' (h.mem x)]

end Weight

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [MulAction (Fin 2 → ℤˣ) N'] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {f' : Fin 3 → (y : N') → TangentSpace (𝓡 3) y} {A' : N' → Matrix (Fin 4) (Fin 4) ℝ}
  {c' : N' → ℍ[ℝ]} {L : TwistedHalf f A c} {L' : TwistedHalf f' A' c'} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece]
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x}
  {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}

/-- **The degree of isometric halves.** -/
theorem degree_eq (h : IsIsometry (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn e' L'.toPiece.frame φ)
    (he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ) (ht' : IsTwist e' pairTwist)
    (hR : ∀ i j, IsBoundedFunction L.toPiece.frame fun x =>
      frameMatrix L.toPiece.isLocalFrameOn e' x i j)
    (ht : ∀ x, L'.neckTime (φ x) = L.neckTime x) {δ : ℝ}
    (hF : (L.weightedOperator δ).IsFredholm) : L'.degree δ = L.degree δ := by
  obtain ⟨S, hS⟩ := h.exists_pushLp L.toPiece.isTwist ht' fun i j => isBoundedFunction_valueTurn
    L.toPiece.isLocalFrameOn hR i j
  obtain ⟨T, hT⟩ := h.exists_pushJets he' L.toPiece.isTwist ht' L'.toPiece.isLocalFrameOn hR
  have h0 : IsPushedTerm L.toPiece.isLocalFrameOn e' φ
      (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (0 : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist) :=
    ⟨fun i x _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm,
      fun i x _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).symm⟩
  have h1 : pushForm L.toPiece.isLocalFrameOn e' φ 0 = 0 := by
    funext i y
    simp [pushForm, formIn]
  have h2 := (h.isLinearization_push_iff he' h0 L.toPiece.isTwist L'.toPiece.isTwist hT hS
    (isConnection_zero _)).2 (isLinearization_deformationOperator L.toPiece.isTwist
      (isConnection_zero _) L.memLp_top_deformationPotential_zero)
  rw [h1] at h2
  have h3 := h2.eq (denseRange_smoothJet L'.toPiece.isTwist
    L'.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L'.isExhaustion)
      (isLinearization_deformationOperator L'.toPiece.isTwist (isConnection_zero _)
        L'.memLp_top_deformationPotential_zero)
  have h4 : L'.weightedOperator δ =
      S.toContinuousLinearMap ∘L L.weightedOperator δ ∘L T.symm.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun J' => ?_
    obtain ⟨J, rfl⟩ : ∃ J, T J = J' := ⟨_, T.apply_symm_apply J'⟩
    have h5 := h.gradientTerm_push L.toPiece.isTwist L'.toPiece.isTwist hT hS
      (L.isNeckTimeFunction.isWeightFunction δ) (L'.isNeckTimeFunction.isWeightFunction δ)
      (fun x => congrArg (δ * ·) (ht x)) J
    refine (congrArg₂ (· + ·) (DFunLike.congr_fun h3 (T J)).symm h5).trans ?_
    refine (map_add S _ _).symm.trans (congrArg S ?_)
    simp [TwistedHalf.weightedOperator, TwistedHalf.neckTerm]
  rw [TwistedHalf.degree, h4]
  exact (EllipticFredholm.isFredholm_conj hF T S).2.1

end FurtherProofs.PropertyP.IsIsometry
