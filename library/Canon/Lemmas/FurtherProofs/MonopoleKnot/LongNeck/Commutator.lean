/-
The linearised Seiberg-Witten equations and slowly varying cut-offs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior

/-!
# Cut-offs and the linearised Seiberg-Witten equations

On the long neck of a four-manifold the metric does not change and the perturbation only depends on
the slices.  So the linearised equations commute with a slowly varying cut-off, up to a term of
order zero which is given by the gradient of the cut-off.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.norm_cutJets_sub_le`: operators with a parallel
  symbol commute with slowly varying cut-offs.
* `FurtherProofs.MonopoleKnot.hasDerivAt_sliceEquation_smul`: the Leibniz rule for the linearised
  equations with gauge fixing.
* `FurtherProofs.MonopoleKnot.norm_cutJets_sub_le`: the derivative of the equations with gauge
  fixing commutes with slowly varying cut-offs.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A symbol as a pairing with one-forms. -/
private def slopePairing (γ : Fin n → V →L[ℝ] W) : (PiLp 2 fun _ : Fin n => ℝ) →ₗ[ℝ] V →ₗ[ℝ] W :=
  (mapForm n ∘ₗ (LinearMap.lsmul ℝ V).flip).flip.compr₂ (symbolMap γ).toLinearMap

private theorem slopePairing_apply (γ : Fin n → V →L[ℝ] W) (a : PiLp 2 fun _ : Fin n => ℝ) (p : V) :
    slopePairing γ a p = ∑ k, a k • γ k p := by
  simp [slopePairing]

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}

private theorem isParallelPairing_slopePairing [FiniteDimensional ℝ V]
    (h : IsParallelSymbol F F' γ) : IsParallelPairing (MetricBundle.trivial T ℝ).forms F F'
      (slopePairing γ) :=
  (isParallelSymbol_iff.1 h).comp_pairing F.isParallelPairing_smul.flip.forms.flip

private theorem norm_slopePairing_le (h : PropertyP.IsDiracSymbol γ) (a : PiLp 2 fun _ : Fin n => ℝ)
    (p : V) : ‖slopePairing γ a p‖ ≤ ‖a‖ * ‖p‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [slopePairing_apply, h.norm_sum_smul_sq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {χ : M → ℝ} {δ c : ℝ} {A : F.secondJets →L[ℝ] F'.jets}

/-- The commutator of such an operator with a cut-off, on smooth sections. -/
private theorem sub_cutJets_eq (hγ : IsParallelSymbol F F' γ)
    (h : T.IsSharedCutoff T (.refl M) δ χ χ) (hc : T.HasHessianBound χ c)
    (hF : F.IsIdentification F (.refl M)) (hF' : F'.IsIdentification F' (.refl M))
    (hA : ∀ {w : M → V} {J J' : F.secondJets}, F.IsSecondJet J.1 w →
      F.IsSecondJet J'.1 (fun x => χ x • w x) → ∀ᵐ x ∂T.volume, F'.jetValue (A J') x =
        χ x • F'.jetValue (A J) x + ∑ k, frameDeriv T.frame k χ x • γ k (w x))
    {J : F.secondJets} {w : M → V} (hJ : F.IsSecondJet J.1 w) :
    A (h.cutSecondJets hc hF J) - h.cutJets hF' (A J) = MetricBundle.pairJets
      (isParallelPairing_slopePairing hγ) (h.isBounded_gradient hc) (F.toJet J) := by
  have h1 := map_sub F'.jetValue (A (h.cutSecondJets hc hF J)) (h.cutJets hF' (A J))
  refine F'.injective_jetValue ((h1.trans (congrArg (_ - ·) (h.jetValue_cutJets hF' _))).trans
    (Lp.ext ?_))
  filter_upwards [hA hJ (h.isSecondJet_cutSecondJets hc hF hJ),
    MetricBundle.coeFn_jetValue_pairJets (isParallelPairing_slopePairing hγ)
      (h.isBounded_gradient hc) (F.toJet J), hJ.fst.fst_ae_eq,
    Lp.coeFn_sub (F'.jetValue (A (h.cutSecondJets hc hF J))) (h.cutLp W (F'.jetValue (A J))),
    h.coeFn_cutLp (F'.jetValue (A J))] with x h2 h3 h4 h5 h6
  have h7 (k : Fin n) : frameDeriv T.frame k χ x • γ k (w x) =
      (MetricBundle.trivial T ℝ).gradient χ x k • γ k (w x) :=
    congrArg (· • γ k (w x)) (MetricBundle.deriv_trivial k χ x).symm
  exact h5.trans ((congrArg₂ (· - ·) h2 h6).trans ((add_sub_cancel_left _ _).trans
    ((Finset.sum_congr rfl fun k _ => h7 k).trans ((slopePairing_apply γ _ _).symm.trans
      ((congrArg (slopePairing γ _) h4.symm).trans h3.symm)))))

/-- **Operators with a parallel symbol commute with slowly varying cut-offs** up to the slope. -/
theorem IsParallelSymbol.norm_cutJets_sub_le (hγ : IsParallelSymbol F F' γ)
    (hγ' : PropertyP.IsDiracSymbol γ) (h : T.IsSharedCutoff T (.refl M) δ χ χ)
    (hc : T.HasHessianBound χ c) (hF : F.IsIdentification F (.refl M))
    (hF' : F'.IsIdentification F' (.refl M))
    (hA : ∀ {w : M → V} {J J' : F.secondJets}, F.IsSecondJet J.1 w →
      F.IsSecondJet J'.1 (fun x => χ x • w x) → ∀ᵐ x ∂T.volume, F'.jetValue (A J') x =
        χ x • F'.jetValue (A J) x + ∑ k, frameDeriv T.frame k χ x • γ k (w x))
    (J : F.secondJets) : ‖h.cutJets hF' (A J) - A (h.cutSecondJets hc hF J)‖ ≤ (δ + c) * ‖J‖ := by
  have key := MetricBundle.secondJets_induction
    (P := fun J => (A ∘L h.cutSecondJets hc hF - h.cutJets hF' ∘L A) J =
      (MetricBundle.pairJets (isParallelPairing_slopePairing hγ) (h.isBounded_gradient hc) ∘L
        F.toJet) J)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
    (fun J w _ hJ => sub_cutJets_eq hγ h hc hF hF' hA hJ) J
  rw [norm_sub_rev]
  refine (congrArg norm key).trans_le ((norm_pairJet_le (norm_slopePairing_le hγ')
    (h.isBounded_gradient hc) h.nonneg h.norm_gradient_le hc.nonneg hc.norm_le _).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ J.1) (add_nonneg h.nonneg hc.nonneg)))

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace} {x : M} {χ : M → ℝ}

/-- The Leibniz rule for another metric, which does not change where the function does. -/
private theorem linearisation_stretch_smul {G : T.Stretch} (u : M → PairSpace)
    (hv : S.pairs.IsSmooth v) (hχ : MDifferentiableAt I 𝓘(ℝ) χ x)
    (hG : G.toFun x ≠ 1 → ∀ᶠ y in 𝓝 x, χ y = χ x) :
    (S.stretch G).linearisation u (stretchPair G fun y => χ y • v y) x =
      χ x • (S.stretch G).linearisation u (stretchPair G v) x +
        ∑ k, frameDeriv T.frame k χ x • pairSymbol k (v x) := by
  rw [stretchPair_smul, SpincBundle.linearisation_smul u hχ
    ((isSmooth_stretchPair G hv).isDiffAt x)]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  by_cases h : G.toFun x = 1
  · have h1 : stretchPair G v x = v x := by
      refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
      show G.components (fun y => (v y).fst) x i = _
      simp [G.components_apply, h, Matrix.one_apply]
    rw [h1, frameDeriv_stretch, h]
    simp [Matrix.one_apply]
  · have h1 (e : Fin 4 → (x : M) → TangentSpace I x) : frameDeriv e k χ x = 0 := by
      have h2 : χ =ᶠ[𝓝 x] fun _ => χ x := hG h
      rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
      rfl
    rw [h1, h1, zero_smul, zero_smul]

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Problem S.theory Λ Φ}
  {z : Λ × (M → PairSpace)}

/-- The derivative of the perturbation in the direction of a pair. -/
private theorem hasDerivAt_term (hz : S.pairs.IsSmooth z.2) (hv : S.pairs.IsSmooth v)
    {q : PairSpace} (h : HasDerivAt (fun σ : ℝ => P.sliceEquation z (σ • ((0 : Λ), v)) x) q 0) :
    HasDerivAt (fun σ : ℝ => P.term z.1 (z.2 + σ • v) x) (q - (S.stretch
      (P.metric z.1)).linearisation (stretchPair (P.metric z.1) z.2)
        (stretchPair (P.metric z.1) v) x) 0 := by
  obtain ⟨Q, hQ, hQ0⟩ : ∃ Q : Problem S.theory Λ Φ, Q.metric = P.metric ∧ Q.term = fun _ _ _ => 0 :=
    ⟨⟨P.metric, fun _ _ _ => 0, P.condition⟩, rfl, rfl⟩
  have h1 := hasDerivAt_sliceEquation_zero (P := Q) (z := z) (p := 0) (x := x) hz hv
    (by simpa only [hQ0] using hasDerivAt_const (0 : ℝ) (0 : PairSpace))
  rw [add_zero, hQ] at h1
  refine (h.sub h1).congr_of_eventuallyEq (.of_forall fun σ => ?_)
  simp [Problem.sliceEquation, Problem.equation, hQ, hQ0]

/-- **The linearised equations at the product with a function** which does not change where the
metric does and where the perturbation acts. -/
theorem hasDerivAt_sliceEquation_smul (hz : S.pairs.IsSmooth z.2) (hv : S.pairs.IsSmooth v)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hG : (P.metric z.1).toFun x ≠ 1 → ∀ᶠ y in 𝓝 x, χ y = χ x)
    (hA : ∀ u w : M → PairSpace, (∀ y, χ y = χ x → u y = w y) → P.term z.1 u x = P.term z.1 w x)
    {q : PairSpace} (h : HasDerivAt (fun σ : ℝ => P.sliceEquation z (σ • ((0 : Λ), v)) x) q 0) :
    HasDerivAt (fun σ : ℝ => P.sliceEquation z (σ • ((0 : Λ), fun y => χ y • v y)) x)
      (χ x • q + ∑ k, frameDeriv T.frame k χ x • pairSymbol k (v x)) 0 := by
  have h1 : HasDerivAt (fun σ : ℝ => σ * χ x) (χ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (χ x)
  have h2 := ((hasDerivAt_term hz hv h).scomp_of_eq 0 h1 (zero_mul _).symm).congr_of_eventuallyEq
    (f₁ := fun σ : ℝ => P.term z.1 (z.2 + σ • fun y => χ y • v y) x) (.of_forall fun σ =>
      hA _ _ fun y hy => by simp [hy, mul_smul])
  refine (hasDerivAt_sliceEquation_zero hz (.smul hχ hv) h2).congr_deriv ?_
  rw [linearisation_stretch_smul _ hv (hχ.mdifferentiableAt (by simp)) hG, smul_sub]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {F : Λ × S.pairs.secondJets → S.targets.jets × Φ}
  {D : Λ × S.pairs.secondJets →L[ℝ] S.targets.jets × Φ} {δ c : ℝ}

/-- **The derivative of the equations with gauge fixing commutes with slowly varying cut-offs.** -/
theorem norm_cutJets_sub_le (h : T.IsSharedCutoff T (.refl M) δ χ χ) (hc : T.HasHessianBound χ c)
    (hp : S.pairs.IsIdentification S.pairs (.refl M))
    (ht : S.targets.IsIdentification S.targets (.refl M))
    (hF : P.IsSecondSliceMap S.targets z F) (hD : HasFDerivAt F D 0) (hz : S.pairs.IsSmooth z.2)
    (hG : ∀ x, (P.metric z.1).toFun x ≠ 1 → ∀ᶠ y in 𝓝 x, χ y = 1)
    (hA : ∀ x, ∃ A : Set M, (∀ y ∈ A, χ y = χ x) ∧ ∀ u v : M → PairSpace, (∀ y ∈ A, u y = v y) →
      P.term z.1 u x = P.term z.1 v x)
    (hd : ∀ w, S.pairs.IsSmooth w → ∀ x,
      DifferentiableAt ℝ (fun t : ℝ => P.term z.1 (fun y => z.2 y + t • w y) x) 0)
    (J : S.pairs.secondJets) :
    ‖h.cutJets ht (D (0, J)).1 - (D (0, h.cutSecondJets hc hp J)).1‖ ≤ (δ + c) * ‖J‖ := by
  refine S.isParallelSymbol_pairSymbol.norm_cutJets_sub_le isDiracSymbol_pairSymbol h hc hp ht
    (A := .fst ℝ _ Φ ∘L D ∘L .inr ℝ Λ _) (fun {w J J'} hJ hJ' => ?_) J
  have h1 (x : M) := hasDerivAt_sliceEquation_zero (P := P) hz hJ.fst.isSmooth
    (hd w hJ.fst.isSmooth x).hasDerivAt
  have h2 (x : M) := hasDerivAt_sliceEquation_smul hz hJ.fst.isSmooth h.contMDiff
    (fun hx => (hG x hx).mono fun y hy => hy.trans (hG x hx).self_of_nhds.symm)
    (fun u v huv => by
      obtain ⟨A, hA1, hA2⟩ := hA x
      exact hA2 u v fun y hy => huv y (hA1 y hy)) (h1 x)
  filter_upwards [hF.ae_fderiv_eq_of_field hD hJ (.of_forall h1),
    hF.ae_fderiv_eq_of_field hD hJ' (.of_forall h2)] with x h3 h4
  exact h4.trans (congrArg (χ x • · + _) h3.symm)

end FurtherProofs.MonopoleKnot
