/-
Perturbations near a given one for which there is a solution near a given connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CloseTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PersistentSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LocalSum

/-!
# Solutions for perturbations near a given one

Perturbations near a given one, which are terms of the slices of a time, are considered for which
there is a solution near a given connection.  If these solutions are regular, the same is true after
small further terms.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.IsNearTerm P P₀ τ t₁ θ`: the perturbations near `P₀`.
* `FurtherProofs.PropertyP.Perturbation.IsSolvableNear he P P₀ τ t₁ θ A₀`: there is a solution.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsSolvableNear.eventually_addTerms`: further terms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The perturbation `P` is a term of the slices of `τ` after the time `t₁` and vanishes before, and
it is within `θ` of `P₀`. -/
structure IsNearTerm (P P₀ : Perturbation (I := I) e q) (τ : M → ℝ) (t₁ : ℝ) (θ : ℝ≥0) : Prop where
  isLocalOver : P.IsLocalOver τ
  support_subset : P.support ⊆ {x | t₁ < τ x}
  exists_isClose : ∃ c < θ, P.IsClose P₀ c

variable {P P₀ : Perturbation (I := I) e q} {τ : M → ℝ} {t₁ : ℝ} {θ : ℝ≥0} {κ : Type*} [Fintype κ]
  {R : κ → Perturbation (I := I) e q}

/-- **Small further terms.** -/
theorem IsNearTerm.eventually_addTerms (h : P.IsNearTerm P₀ τ t₁ θ) (hR : ∀ m, (R m).IsLocalOver τ)
    (hR' : ∀ m, (R m).support ⊆ {x | t₁ < τ x}) (hRv : ∀ m, frameVolume e (R m).support ≠ ⊤) :
    ∀ᶠ w in 𝓝 (0 : κ → ℝ), (P.addTerms R w).IsNearTerm P₀ τ t₁ θ := by
  obtain ⟨c, hc, h1⟩ := h.exists_isClose
  obtain ⟨c', hc', hc''⟩ := exists_between hc
  filter_upwards [h1.eventually_addTerms hc' hRv] with w hw
  exact ⟨addTerms_induction (p := fun P => P.IsLocalOver τ) h.isLocalOver
    fun m c _ h => ((hR m).smul c).add h,
    support_addTerms_subset.trans (union_subset h.support_subset (iUnion_subset hR')), c', hc'', hw⟩

variable [BoundarylessManifold I M]

/-- There is a solution near `A₀` for the perturbation `P` near `P₀`, and the linearised equation at
`A₀` is invertible. -/
structure IsSolvableNear (he : IsLocalFrameOn I E ∞ e univ) (P P₀ : Perturbation (I := I) e q)
    (τ : M → ℝ) (t₁ : ℝ) (θ : ℝ≥0) (A₀ : Fin 4 → M → ℍ[ℝ]) : Prop
    extends P.IsNearTerm P₀ τ t₁ θ where
  isRegularSolution : IsRegularSolution he P A₀
  nonempty : (solutionsNear he P A₀).Nonempty

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- **Small further terms.** -/
theorem IsSolvableNear.eventually_addTerms (h : IsSolvableNear he P P₀ τ t₁ θ A₀)
    (hA₀ : IsConnection I q A₀) (hA₀' : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (ht : IsTwist e q)
    (hE : finrank ℝ E = 4) (hτ : IsExhaustion e τ) (hτt : HasTranslations e τ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hreg : ∀ A ∈ solutionsNear he P A₀, IsRegularSolution he P A)
    (hR : ∀ m, (R m).IsLocalOver τ) (hR' : ∀ m, (R m).support ⊆ {x | t₁ < τ x})
    (hRv : ∀ m, frameVolume e (R m).support ≠ ⊤) :
    ∀ᶠ w in 𝓝 (0 : κ → ℝ), IsSolvableNear he (P.addTerms R w) P₀ τ t₁ θ A₀ := by
  have hP : IsPerturbationPath (P.addTerms R) R fun m w => w m :=
    ⟨fun w w' _ hA => by
      simp only [addTerms_toFun, sub_smul, Finset.sum_sub_distrib]
      abel, fun m => contDiff_apply ℝ ℝ m, hRv⟩
  have h0 : ∀ A, (P.addTerms R 0).toFun A = P.toFun A := fun A => by simp [addTerms_toFun]
  obtain ⟨N, hN⟩ := hτt.exists_structureFunction_le he (hτ.isCompact_le 1)
  have hC : IsEmbedded he q _ := fun J => hτ.eLpNorm_four_le hS J.1
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) := denseRange_smoothJet ht
    ht.isIsometricAction_twistForm.isTwistedProjection hτ
  have hm : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun hA ⟨K, hK⟩ =>
    memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN hK
  -- the linearised equation without further terms
  have h1 : ∀ {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
      (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)), IsRegularSolution he P A →
        (sliceDeriv (P.addTerms R 0) ht hA hm hC hd 0).IsInvertible := fun hA hm ⟨T, hT, hT'⟩ => by
    rw [hT.eq hd (isLinearization_sliceDeriv ht hA hm hC hd)] at hT'
    rwa [sliceDeriv, perturbationDeriv_congr ht hA hC hd (P := P) fun _ => h0 _]
  have h2 : ∀ᶠ w in 𝓝 (0 : κ → ℝ), IsRegularSolution he (P.addTerms R w) A₀ := by
    have h3 : Tendsto (fun w => sliceDeriv (P.addTerms R w) ht hA₀ (hm hA₀ hA₀') hC hd 0) (𝓝 0)
        (𝓝 (sliceDeriv (P.addTerms R 0) ht hA₀ (hm hA₀ hA₀') hC hd 0)) := by
      have h3 : ∀ w, sliceDeriv (P.addTerms R w) ht hA₀ (hm hA₀ hA₀') hC hd 0 =
          sliceDeriv (P.addTerms R 0) ht hA₀ (hm hA₀ hA₀') hC hd 0 +
            ∑ m, w m • perturbationDeriv (R m) hA₀ hC ht hd 0 := fun w => by
        rw [sliceDeriv, perturbationDeriv_eq_add ht hA₀ hC hd hP 0 w, ← add_assoc]
        simp [sliceDeriv]
      rw [funext h3]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨T, hT⟩ := h1 hA₀ (hm hA₀ hA₀') h.isRegularSolution
    filter_upwards [h3 (hT ▸ ContinuousLinearEquiv.nhds T)] with w ⟨T', hT'⟩
    exact ⟨_, isLinearization_sliceDeriv ht hA₀ (hm hA₀ hA₀') hC hd, T', hT'⟩
  obtain ⟨A, hA, hn⟩ := h.nonempty
  have hA' := hm hA.isConnection (hn.exists_norm_le_of_bounded hA₀')
  have h3 := SolutionSpace.eventually_exists_time_eq hP hA₀' ⟨0, A, hA.congr (h0 A), hn⟩ ht hE hτ
    hτt hS (isLinearization_sliceDeriv ht hA.isConnection hA' hC hd)
    (h1 hA.isConnection hA' (hreg A ⟨hA, hn⟩)).bijective.2
  filter_upwards [h.toIsNearTerm.eventually_addTerms hR hR' hRv, h2, h3] with w h4 h5 ⟨y, hy⟩
  exact ⟨h4, h5, y.form, hy ▸ y.isSolution, y.isNear⟩

end FurtherProofs.PropertyP.Perturbation
