/-
Regular solutions with an insertion between held ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.RegularSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Held.FiniteKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Isolated
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldLink

/-!
# Regular solutions between held ends

On the product of the line with a closed three-manifold let the ends be held and let the insertion
consist of one point, at which a sum of transports vanishes.  If the kernel of the deformation
operator with a weight is that of the translations and the rotations, then the zeros of the moved
sum of transports which are not degenerate give regular solutions.

## Main result

* `FurtherProofs.PropertyP.IsHeldEnd.isRegularWithWeight`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed Module
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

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
  {ι K : Type*} [Unique ι] [Fintype K] {C : Insertions e G ι K ℂ} {v : Fin 4 → M → ℂ} {ϱ : M → ℂ}
  {μ : ℂ → M → M} {s : M → ℍ[ℝ]}

/-- **Regular solutions between held ends**: non-degenerate zeros of the moved sum of transports. -/
theorem IsHeldEnd.isRegularWithWeight (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
    (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
    (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
    (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
    (hA₀ : IsConnection I q A₀) (hi : Integrable (energyDensity he A₀) (frameVolume e))
    (hch : charge he A₀ ≠ 0) (hC : C.IsAdmissible P) (hc1 : 1 < c)
    (hP : P.IsEndTerm S (fun x => τ x - 1) R (fun p => j (p.1 + 1, p.2)) fun t => ρ (t + 1))
    (hP' : P.IsEndTerm S' (fun x => -τ x - 1) R' (fun p => j' (p.1 + 1, p.2)) fun t => ρ' (t + 1))
    (hP0 : P.support ⊆ {x | 0 < τ x - 1} ∪ {x | 0 < -τ x - 1})
    (hS : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (connectionTerm ht' f.isFrame hE.isConnection +
        S.operator hE.isConnection)))
    (hS' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht'' f'.isFrame) (connectionTerm ht'' f'.isFrame hE'.isConnection +
        S'.operator hE'.isConnection)))
    {K₀ : ℝ≥0} {hK₀ : IsEmbedded he q K₀}
    {hdense : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {hσ : IsExhaustion e σ}
    (hσT : HasTranslations e σ) (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    {hσG : ∀ (g : G) (x : M), σ (g • x) = σ x} (hδ : 0 < δ) (hδm : δ < m)
    (hgap : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f.isFrame) (sliceOperator ht' f.isFrame)
        (connectionTerm ht' f.isFrame hE.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hgap' : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms f'.isFrame) (sliceOperator ht'' f'.isFrame)
        (connectionTerm ht'' f'.isFrame hE'.isConnection + -s • ContinuousLinearMap.id ℝ _)))
    (hμ : IsPlaneMotion G e v ϱ μ) (hs : IsComplexField he G s)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hw : IsTransportWeight (C.path default) (C.weight default))
    (hplace : C.place default = fun x => ϱ x - 1)
    (hF : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ K : ℝ, ∀ i k x,
      ‖curvature he A i k x‖ ≤ K * Real.exp (-(m * |τ x|)))
    {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}
    (hAx : (A, x) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hAm : ∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|)))
    (hker : ∀ (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
      Function.Surjective (weightedDeformation ht hA hm hσ hσG δ) ∧
        finrank ℝ (weightedDeformation ht hA hm hσ hσG δ).ker = 2)
    (hdet : quaternionBasis.det
      (movedDeriv e ϱ q (C.path default) (C.weight default) μ A (x default)) ≠ 0) :
    IsRegularWithWeight ht hK₀ hdense hσ hσG hδ.le P C A₀ A x where
  mem := hAx
  exists_hasGap := hE.exists_hasGap h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hAx.1
  eventually_isSmallAt hA hm r hr := hE.eventually_isSmallAt h h' hE' ht ht' ht'' hA₀ hc1 hP hP'
    hP0 hS hS' hK₀ hdense hσ hσT hσt hσG hδ hδm hgap hgap' hA hm hAm hr
  exists_isInvertible hA hm := by
    obtain ⟨D, hD⟩ := hAm
    have hτ := h.contMDiff_time.continuous
    obtain ⟨N₀, hN₀⟩ := hσT.exists_structureFunction_le he (hσ.isCompact_le 1)
    obtain ⟨j₁, h₁, hj₁⟩ := h.exists_isProductEnd 1
    obtain ⟨j₂, h₂, hj₂⟩ := h'.exists_isProductEnd 1
    have := hσt.finiteDimensional_ker h₁ h₂ f.isFrame f'.isFrame ht ht' ht'' hσ hσG
      (hτ.sub continuous_const) (hτ.neg.sub continuous_const) (fun g x => by rw [h.time_smul_line])
      (fun g x => by rw [h.time_smul_line]) hK₀ hdense hN₀ hE.isConnection hE'.isConnection hA hm
      (h.hasFormLimit h₁ hj₁ hE.eventually_isConstantAt (hδ.trans hδm) hD)
      (h'.hasFormLimit h₂ hj₂ hE'.eventually_isConstantAt (hδ.trans hδm)
        fun z => by rw [abs_neg]; exact hD z)
    have hval := congrFun hAx.2.2 default
    have hF0 : ∀ i x, selfDualCurvature he A i x = 0 := fun i x =>
      (add_zero _).symm.trans (hAx.1.1.selfDualCurvature_add i x)
    obtain ⟨l, hl⟩ := exists_isInsertionLinearization ht hA hm hK₀ hdense hC.zero
      (fun i => hC.domain_subset i (hAx.2.1 i)) (isLinearization_deformationOperator ht hA hm)
    obtain ⟨D', hD'⟩ := hF A hAx.1
    refine ⟨l, hl, hμ.isInvertible_weightedProblem ht hA hm hK₀ hdense hσ hσG hδ.le hs h0 hw hF0 hI
      (fun i k => h.memLp_exp_smul f.isFrame he hσt hσ.contMDiff.continuous hδ.le hδm two_ne_zero
        ENNReal.ofNat_ne_top (contMDiff_curvature he (fun i => (hA i).1) i
          k).continuous.aestronglyMeasurable (hD' i k)) ?_ hl (hker hA hm).1 (hker hA hm).2
          (congrArg Prod.fst hval) hplace (sub_eq_zero.1 ?_) hdet⟩
    · by_contra! h2
      refine hch ((hAx.1.2.charge_eq hσ hA hA₀ hAx.1.1.integrable hi).symm.trans ?_)
      simp [charge, chargeDensity, h2]
    · have h2 : C.place default (x default) = 0 := congrArg Prod.snd hval
      rwa [hplace] at h2

end FurtherProofs.PropertyP
