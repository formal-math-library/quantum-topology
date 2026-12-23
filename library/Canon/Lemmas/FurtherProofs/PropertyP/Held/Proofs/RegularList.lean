/-
Lists of regular solutions with an insertion between held ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.SignSum
import Canon.Lemmas.FurtherProofs.PropertyP.Held.GenericWeights
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.FiniteClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.RegularEnds

/-!
# Lists of regular solutions between held ends

On the product of the line with a closed three-manifold let the ends be held, and let the insertion
be one point at which a sum of transports vanishes.  For generic weights the solutions are finitely
many modulo gauge transformations, they are regular, and their signs do not add up to zero.  These
solutions belong to the equation without perturbation, so that the list is one for all perturbations
which hold the ends.

## Main definition

* `FurtherProofs.PropertyP.IsRegularList`: lists of regular solutions.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.eventually_exists_isRegularList`: generic insertions have
  such lists.
* `FurtherProofs.PropertyP.IsRegularList.eventually_exists_isSignedList`: lists for small
  multiples of a perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed Module
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section List

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {σ : M → ℝ} {δ : ℝ}
  {ι κ Φ α : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]}

/-- **Lists of regular solutions**: up to gauge transformations the pairs `(A k, x k)` are the
anti-self-dual connections near `A₀` with the insertions `C`.  They are exponentially close to `A₀`,
and the linearised problems with the weight `exp (δ σ)` are invertible and have the signs `ε`. -/
structure IsRegularList (ht : IsTwist e q) (hσ : IsExhaustion e σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) (hδ : 0 ≤ δ) (hs : IsComplexField he G s)
    (τ : M → ℝ) (m : ℝ) (C : Insertions e G ι κ Φ) (A₀ : Fin 4 → M → ℍ[ℝ])
    (A : α → Fin 4 → M → ℍ[ℝ]) (x : α → ι → M) (ε : α → ℤ) : Prop where
  mem (k : α) : (A k, x k) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀
  exists_norm_le (k : α) : ∃ D : ℝ, ∀ z, ‖toForm (A k - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|))
  eq_of_isGaugeEquivalent (k l : α) : IsGaugeEquivalent e q (A k) (A l) → x k = x l → k = l
  exists_isGaugeEquivalent (z : (Fin 4 → M → ℍ[ℝ]) × (ι → M)) :
    z ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀ →
      ∃ k, IsGaugeEquivalent e q z.1 (A k) ∧ z.2 = x k
  exists_isInvertible (k : α) : ∃ (hA : IsConnection I q (A k))
    (hm : MemLp (deformationPotential he (A k)) ∞ (frameVolume e))
    (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
    IsInsertionLinearization 0 C (A k) (x k) (deformationOperator ht hA hm) l ∧
    (weightedProblem l (C.derivPoints q (A k) (x k)) ht hA hm hσ hσG hδ).IsInvertible ∧
    weightedSign l (C.derivPoints q (A k) (x k)) ht hA hm hσ hσG hδ hs = ε k

end List

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [ConnectedSpace N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ σ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ρ ρ' : ℝ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Form N} {c d m δ : ℝ}
  {ι K : Type*} [Unique ι] [Fintype K] {C : Insertions e G ι K ℂ} {ϱ : M → ℂ}
  {v : Fin 4 → M → ℂ} {μ : ℂ → M → M} {s : M → ℍ[ℝ]}

/-- **Generic insertions have lists of regular solutions** between held ends. -/
theorem IsHeldEnd.eventually_exists_isRegularList (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
    (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
    (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
    (hA₀ : IsConnection I q A₀) (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
    (hcG : charge he A₀ < Nat.card G) (hch : charge he A₀ ≠ 0)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A₀ i j x = 0)
    (hex : (solutionsNear he (0 : Perturbation (I := I) e q) A₀).Nonempty) (hc1 : 1 < c)
    (hP : P.IsEndTerm S (fun x => τ x - 1) R (fun p => j (p.1 + 1, p.2)) fun t => ρ (t + 1))
    (hP' : P.IsEndTerm S' (fun x => -τ x - 1) R' (fun p => j' (p.1 + 1, p.2)) fun t => ρ' (t + 1))
    (hP0 : P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1})
    (hS : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hE.isConnection +
        S.operator hE.isConnection)))
    (hS' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (connectionTerm ht'' f'.isFrame hE'.isConnection +
        S'.operator hE'.isConnection)))
    (hσ : IsExhaustion e σ) (hσT : HasTranslations e σ)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : G) (x : M), σ (g • x) = σ x) (hδ : 0 < δ) (hδm : δ < m)
    (hgap : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f.isFrame) (sliceOperator ht' f.isFrame)
        (connectionTerm ht' f.isFrame hE.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hgap' : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f'.isFrame) (sliceOperator ht'' f'.isFrame)
        (connectionTerm ht'' f'.isFrame hE'.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hμ : IsPlaneMotion G e v ϱ μ) (hs : IsComplexField he G s)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hF : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ K : ℝ, ∀ i k x,
      ‖curvature he A i k x‖ ≤ K * Real.exp (-(m * |τ x|)))
    (hAm : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ g ∈ gaugeGroup I q,
      ∃ K : ℝ, ∀ x, ‖toForm (gaugeTransform e g A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|)))
    (hker : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀,
      (∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) →
        ∀ (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
          Function.Surjective (weightedDeformation ht hA hm hσ hσG δ) ∧
            finrank ℝ (weightedDeformation ht hA hm hσ hσG δ).ker = 2)
    -- the insertions
    {n : ℕ} {u : Fin n → K → M → ℝ} (hu : ∀ k, IsTransportWeight (C.path default) (u k))
    (hC : ∀ c : Fin n → ℝ, (C.withWeight fun _ => C.weight default + ∑ k, c k • u k).IsAdmissible P)
    (hR : ∀ x ∈ C.region default, |τ x| < c - 3)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hplace : C.place default = fun x => ϱ x - 1) (hdom : ∀ x, ϱ x = 1 → x ∈ C.domain default)
    (hne : ∀ y, ϱ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q (C.path default) (C.weight default) (fun i x => A₀ i (μ t x)) y ≠ 0)
    (hu0 : ∀ k y, ϱ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q (C.path default) (u k) (fun i x => A₀ i (μ t x)) y = 0)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hspan : ∀ c ∈ U, ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∀ y, ϱ y = 1 →
      transportSum q (C.path default) (C.weight default + ∑ k, c k • u k) A y = 0 →
        Submodule.span ℝ (range fun k => transportSum q (C.path default) (u k) A y) = ⊤)
    (hno : ∀ c ∈ U, ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
      ∀ t, IsConstantAt R' j' X γ' t) → ∀ y, ϱ y = 1 →
        transportSum q (C.path default) (C.weight default + ∑ k, c k • u k) X y ≠ 0) :
    ∀ᶠ c in residual (Fin n → ℝ), c ∈ U →
      ∃ (l : ℕ) (A : Fin l → Fin 4 → M → ℍ[ℝ]) (x : Fin l → ι → M) (ε : Fin l → ℤ),
        IsRegularList ht hσ hσG hδ.le hs τ m
          (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀ A x ε ∧ ∑ k, ε k ≠ 0 := by
  have h4 : Module.finrank ℝ E₄ = 4 := finrank_euclideanSpace_fin
  have hm0 : 0 < m := hδ.trans hδm
  -- the manifold
  obtain ⟨S₀, hS₀⟩ := hσT.exists_isSobolevPiece_univ he h4 hσ
  have hK₀ := hσ.isEmbedded he hS₀ q
  have hdense : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hσ
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff f.isFrame he hσ hσG hσt
  have hw : ∀ c : Fin n → ℝ, IsTransportWeight (C.path default)
      (C.weight default + ∑ k, c k • u k) := fun c => (hC c).isTransportWeight default
  -- representatives which are exponentially close
  have hrep : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ g ∈ gaugeGroup I q,
      gaugeTransform e g A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀ ∧
      (∃ K : ℝ, ∀ x, ‖toForm (gaugeTransform e g A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) ∧
      ∀ i, Tendsto (fun x => gaugeTransform e g A i x - A₀ i x) (cocompact M) (𝓝 0) :=
    fun A hA => by
    obtain ⟨g, hg, K, hK⟩ := hAm A hA
    have h1 := hA.1.gaugeTransform hg ht
    exact ⟨g, hg, ⟨h1, h.isNear_of_norm_le_exp hm0 hK f.isFrame he h1.isConnection hA₀⟩, ⟨K, hK⟩,
      h.tendsto_sub_of_norm_le_exp hm0 hK⟩
  -- regular solutions
  have hreg : ∀ c : Fin n → ℝ, ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q)
      (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀,
      quaternionBasis.det (movedDeriv e ϱ q (C.path default) (C.weight default + ∑ k, c k • u k) μ
        z.1 (z.2 default)) ≠ 0 → ∃ B, IsGaugeEquivalent e q z.1 B ∧
          (∃ K : ℝ, ∀ x, ‖toForm (B - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) ∧
          (∀ i, Tendsto (fun x => B i x - A₀ i x) (cocompact M) (𝓝 0)) ∧
          IsRegularWithWeight ht hK₀ hdense hσ hσG hδ.le P
            (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀ B z.2 :=
    fun c z hz hdet => by
    obtain ⟨g, hg, hB, hK, hlim⟩ := hrep z.1 hz.1
    refine ⟨_, ⟨g, hg, rfl⟩, hK, hlim, ?_⟩
    have hz0 : transportSum q (C.path default) (C.weight default + ∑ k, c k • u k) z.1
      (z.2 default) = 0 := congrArg Prod.fst (congrFun hz.2.2 default)
    refine hE.isRegularWithWeight h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hi hch (hC c)
      hc1 hP hP' hP0 hS hS' hσT hσt hδ hδm hgap hgap' hμ hs h0 hI (hw c) hplace hF
      ⟨hB, hz.2.1, ?_⟩ hK (fun hA hm => hker _ hB hK hA hm) ?_
    · exact ((hC c).zero.isFamily (Λ := ℝ) 0).value_gaugeTransform_eq_zero ht he
        hz.1.1.isConnection hg (z := 0) hz.2.2
    · have h1 := funext (hμ.movedDeriv_gaugeTransform he (hw c) ht hz.1.1.isConnection hg hz0)
      refine fun h2 => hdet (sign_eq_zero_iff.1 ?_)
      have h3 := ne_zero_of_mem_gaugeGroup hg
      rw [← sign_det_mul_mul (inv_ne_zero (h3 (z.2 default))) (h3 (C.base default)), ← h1]
      exact (congrArg SignType.sign h2).trans sign_zero
  filter_upwards [hμ.eventually_hasRegularZeros h4 hσT hS₀ hχ hA₀ hA₀b hflat hch hu hC hrun hplace
    hdom hne hu0 (fun A hA => by
      obtain ⟨g, hg, hB, -, hlim⟩ := hrep A hA
      exact ⟨_, hB, ⟨g, hg, rfl⟩, hlim⟩) hU hUb hspan (fun c _ z hz hdet => by
        obtain ⟨B, hB, -, -, h1⟩ := hreg c z hz hdet
        exact ⟨B, hB, h1⟩)] with c hcr hcU
  have hdet : ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q)
      (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀,
      quaternionBasis.det (movedDeriv e ϱ q (C.path default) (C.weight default + ∑ k, c k • u k) μ
        z.1 (z.2 default)) ≠ 0 := fun z hz => by
    have h1 := congrFun hz.2.2 default
    have h2 : C.place default (z.2 default) = 0 := congrArg Prod.snd h1
    rw [hplace] at h2
    have h3 := hcr hcU z.1 hz.1 0 (z.2 default) (sub_eq_zero.1 h2)
    simp only [hμ.zero] at h3
    exact h3 (congrArg Prod.fst h1)
  have hL : ∀ i : ι, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0} := fun i => by
    rw [Unique.eq_default i]
    convert hμ.isCompact_place using 3 with x
    rw [hplace]
    exact ⟨fun h1 => sub_eq_zero.1 h1.2, fun h1 => ⟨hdom x h1, sub_eq_zero.2 h1⟩⟩
  obtain ⟨l, B, x, hB, hBne, hBall⟩ := hE.exists_finite_list h h' hE' ht ht' ht'' hd hl hl' hc hc'
    hγ hγ' hA₀ hA₀b hi hcd hcG (hC c) hL (fun i => Unique.eq_default i ▸ hR) hrun
    (fun X hX hXc x hx hx0 => by
      have h1 := congrFun hx0 default
      have h2 : C.place default (x default) = 0 := congrArg Prod.snd h1
      rw [hplace] at h2
      exact hno c hcU X hX hXc _ (sub_eq_zero.1 h2) (congrArg Prod.fst h1))
    hσT hχ hS₀ (fun z hz => (hreg c z hz (hdet z hz)).imp fun _ h1 => ⟨h1.1, h1.2.2.2⟩)
  choose A hBA hA hlim hAr using fun k => hreg c (B k, x k) (hB k).mem (hdet _ (hB k).mem)
  have hAc : ∀ k, IsConnection I q (A k) := fun k => (hAr k).mem.1.1.isConnection
  have hAne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → x k = x j → k = j := fun k j h1 =>
    hBne k j (((hBA k).trans h1).trans (hBA j).symm)
  have hAall : ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q)
      (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀,
        ∃ k, IsGaugeEquivalent e q z.1 (A k) ∧ z.2 = x k := fun z hz =>
    (hBall z hz).imp fun k h1 => ⟨h1.1.trans (hBA k), h1.2⟩
  obtain ⟨N₀, hN₀⟩ := hσT.exists_structureFunction_le he (hσ.isCompact_le 1)
  have hAm' : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e) := fun k => by
    obtain ⟨K, hK⟩ := (hAr k).mem.1.2.exists_norm_le_of_bounded hA₀b
    exact memLp_top_deformationPotential (fun i => (hAc k i).1.continuous) hN₀ hK
  choose L hL' hT using fun k => (hAr k).exists_isInvertible (hAc k) (hAm' k)
  refine ⟨l, A, x, _, ⟨fun k => (hAr k).mem, hA, hAne, hAall, fun k => ⟨hAc k, hAm' k, L k, hL' k,
    hT k, rfl⟩⟩, ?_⟩
  have hne' : ∀ y, ϱ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ, transportSum q (C.path default)
      (C.weight default + ∑ k, c k • u k) (fun i x => A₀ i (μ t x)) y ≠ 0 := fun y hy => by
    filter_upwards [hne y hy, eventually_all.2 fun k => hu0 k y hy] with t h1 h2
    rw [transportSum_add_sum_smul, Finset.sum_eq_zero fun k _ => by rw [h2, smul_zero], add_zero]
    exact h1
  have : Nonempty (Fin l) := by
    obtain ⟨A', hA'⟩ := hex
    obtain ⟨g, hg, hB', -, hlim'⟩ := hrep A' hA'
    obtain ⟨z, y, hy, hz⟩ := hμ.exists_transportSum_eq_zero he ht (hw c) hA₀ hflat hch hne' hB'
      hlim'
    obtain ⟨v, hv, hX⟩ := hμ.exists_mem_solutionsNear he hA₀ z ht hflat hB'
    obtain ⟨k, -⟩ := hAall (_, fun _ => y) ⟨hX, fun i => Unique.eq_default i ▸ hdom y hy,
      funext fun i => by
        rw [Unique.eq_default i]
        exact Prod.ext (((hw c).transportSum_eq_zero_iff ht he (hμ.isConnection_comp
          hB'.1.isConnection z) ⟨v, hv, rfl⟩).2 hz) ((congrFun hplace y).trans (sub_eq_zero.2 hy))⟩
    exact ⟨k⟩
  refine hμ.sum_weightedSign_ne_zero ht hAc hAm' hK₀ hdense hσ hσG hδ.le hs (hw c) hplace hdom h0 hI
    hA₀ hflat hch hne' (fun k => (hAr k).mem) hAne hAall hlim (fun k i j => ?_) hL'
    hT
  obtain ⟨D, hD⟩ := hF (A k) (hAr k).mem.1
  exact h.memLp_exp_smul f.isFrame he hσt hσ.contMDiff.continuous hδ.le hδm two_ne_zero
    ENNReal.ofNat_ne_top (contMDiff_curvature he (fun i => (hAc k i).1) i
      j).continuous.aestronglyMeasurable (hD i j)

/-- **Lists of regular solutions** give the solutions for small multiples of every perturbation
which holds the ends. -/
theorem IsRegularList.eventually_exists_isSignedList {ι K Φ α : Type*} [Fintype ι] [Fintype K]
    [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ] [Finite α]
    {C : Insertions e G ι K Φ} {A : α → Fin 4 → M → ℍ[ℝ]} {x : α → ι → M} {ε : α → ℤ}
    {ht : IsTwist e q} {hσ : IsExhaustion e σ} {hσG : ∀ (g : G) (x : M), σ (g • x) = σ x}
    {hδ : 0 < δ} {hs : IsComplexField he G s}
    (hA : IsRegularList ht hσ hσG hδ.le hs τ m C A₀ A x ε)
    (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht' : IsTwist f.toFun q)
    (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
    (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
    (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
    (hA₀ : IsConnection I q A₀) (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
    (hcG : charge he A₀ < Nat.card G) (hC : C.IsAdmissible P)
    (hL : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    (hR : ∀ i, ∀ x ∈ C.region i, |τ x| < c - 3)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hno : ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
      ∀ t, IsConstantAt R' j' X γ' t) → ∀ x, (∀ i, x i ∈ C.domain i) → C.value q X x ≠ 0)
    (hc1 : 1 < c)
    (hP : P.IsEndTerm S (fun x => τ x - 1) R (fun p => j (p.1 + 1, p.2)) fun t => ρ (t + 1))
    (hP' : P.IsEndTerm S' (fun x => -τ x - 1) R' (fun p => j' (p.1 + 1, p.2)) fun t => ρ' (t + 1))
    (hP0 : P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1})
    (hS : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hE.isConnection +
        S.operator hE.isConnection)))
    (hS' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (connectionTerm ht'' f'.isFrame hE'.isConnection +
        S'.operator hE'.isConnection)))
    (hσT : HasTranslations e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hδm : δ < m)
    (hgap : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f.isFrame) (sliceOperator ht' f.isFrame)
        (connectionTerm ht' f.isFrame hE.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hgap' : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f'.isFrame) (sliceOperator ht'' f'.isFrame)
        (connectionTerm ht'' f'.isFrame hE'.isConnection + -s • ContinuousLinearMap.id ℝ _))) :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, ∃ (B : α → Fin 4 → M → ℍ[ℝ]) (y : α → ι → M),
      IsSignedList he (κ • P) C A₀ B y ε := by
  choose hAc hAm l hl₁ hT hε using hA.exists_isInvertible
  obtain rfl := funext hε
  exact hE.eventually_exists_isSignedList h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hA₀b hi
    hcd hcG hC hL hR hrun hno hc1 hP hP' hP0 hS hS' hσ hσT hσt hσG hδ hδm hgap hgap' hs hAc hAm
    hA.exists_norm_le hA.mem hA.eq_of_isGaugeEquivalent hA.exists_isGaugeEquivalent hl₁ hT

end FurtherProofs.PropertyP
