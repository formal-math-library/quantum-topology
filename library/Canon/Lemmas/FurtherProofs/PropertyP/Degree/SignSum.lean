/-
The sum of the signs of the solutions with an insertion.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Charge
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Classes
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Near
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Sign
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCharge

/-!
# The sum of the signs of the solutions with an insertion

Let the anti-self-dual connections near a connection with flat ends have finitely many classes with
a point of the fibre over one at which a sum of transports vanishes, and let the linearised problems
with a weight be isomorphisms there.  The translates of one of these connections which belong to the
classes are the zeros of its moved sum of transports.  So the signs of the classes do not add up to
zero if the charge is not zero.

## Main results

* `FurtherProofs.PropertyP.weightedSign_ne_zero`: signs of isomorphisms.
* `FurtherProofs.PropertyP.IsPlaneMotion.sum_weightedSign_ne_zero`: the sum of the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {s : M → ℍ[ℝ]} {τ : M → ℝ} {δ : ℝ}

section Sign

variable {ι Φ : Type*} [Fintype ι] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ]
  {A : Fin 4 → M → ℍ[ℝ]} {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ) (hs : IsComplexField he G s)

/-- The sign of an isomorphism is not zero. -/
theorem weightedSign_ne_zero (h : (weightedProblem l m ht hA hm hτ hτG hδ).IsInvertible) :
    weightedSign l m ht hA hm hτ hτG hδ hs ≠ 0 := by
  have h1 := complexSign_eq_one_or (prodMap_comp_self (leftJets_comp_self (he := he) ht hs)
    (pointLeft_comp_self ι)) (prodMap_comp_self (leftLp_comp_self q hs) (valueLeft_comp_self ι Φ)) h
    ((isAlmostComplex_weightedDeformation (δ := δ) ht hA hm hτ hτG hs).border (pointLeft ι)
      (valueLeft ι Φ) (l ∘L expJets ht he hτ hτG hδ) m)
  rw [weightedSign]
  rcases h1 with h1 | h1 <;> rw [h1] <;> decide

end Sign

variable {K₀ : ℝ≥0} {ι κ α : Type*} [Unique ι] [Fintype κ] [Fintype α] [Nonempty α]
  {C : Insertions e G ι κ ℂ} {A₀ : Fin 4 → M → ℍ[ℝ]} {A : α → Fin 4 → M → ℍ[ℝ]} {x : α → ι → M}
  {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × ℂ} {v : Fin 4 → M → ℂ}
  {ρ : M → ℂ} {μ : ℂ → M → M} (ht : IsTwist e q) (hA : ∀ k, IsConnection I q (A k))
  (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ) (hs : IsComplexField he G s)

include hK₀ hd in
/-- **The sum of the signs of the solutions with an insertion** is not zero if the charge is not
zero. -/
theorem IsPlaneMotion.sum_weightedSign_ne_zero (h : IsPlaneMotion G e v ρ μ)
    (hw : IsTransportWeight (C.path default) (C.weight default))
    (hC : C.place default = fun x => ρ x - 1) (hdom : ∀ x, ρ x = 1 → x ∈ C.domain default)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hA₀ : IsConnection I q A₀) (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A₀ i j x = 0)
    (hc : charge he A₀ ≠ 0)
    (hγ : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q (C.path default) (C.weight default) (fun i x => A₀ i (μ t x)) y ≠ 0)
    (hAx : ∀ k, (A k, x k) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀)
    (hne : ∀ k j, IsGaugeEquivalent e q (A k) (A j) → x k = x j → k = j)
    (hall : ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀,
      ∃ k, IsGaugeEquivalent e q z.1 (A k) ∧ z.2 = x k)
    (hlim : ∀ k i, Tendsto (fun x => A k i x - A₀ i x) (cocompact M) (𝓝 0))
    (hF2 : ∀ k i j,
      MemLp (fun x => Real.exp (δ * τ x) • curvature he (A k) i j x) 2 (frameVolume e))
    (hl : ∀ k, IsInsertionLinearization 0 C (A k) (x k) (deformationOperator ht (hA k) (hm k))
      (l k))
    (hT : ∀ k, (weightedProblem (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG
      hδ).IsInvertible) :
    ∑ k, weightedSign (l k) (C.derivPoints q (A k) (x k)) ht (hA k) (hm k) hτ hτG hδ hs ≠ 0 := by
  have hval : ∀ k, transportSum q (C.path default) (C.weight default) (A k) (x k default) = 0 ∧
      ρ (x k default) = 1 := fun k => by
    have h1 := congrFun (hAx k).2.2 default
    refine ⟨congrArg Prod.fst h1, sub_eq_zero.1 ?_⟩
    have h2 : C.place default (x k default) = 0 := congrArg Prod.snd h1
    rwa [hC] at h2
  have hF : ∀ k i x, selfDualCurvature he (A k) i x = 0 := fun k i x =>
    (add_zero _).symm.trans ((hAx k).1.1.selfDualCurvature_add i x)
  have hE := hA₀.integrable_energyDensity hflat
  have hn : ∀ k, IsNear e (A k) A₀ := fun k => (hAx k).1.2
  have hEk : ∀ k, Integrable (energyDensity he (A k)) (frameVolume e) := fun k =>
    (hAx k).1.1.integrable
  have hLp : ∀ {p : ℝ≥0∞} k, MemLp (toForm (A k - A₀)) p (frameVolume e) → ∀ i,
      MemLp (fun x => A k i x - A₀ i x) p (frameVolume e) := fun k h1 i =>
    h1.mono ((hA k i).1.continuous.sub (hA₀ i).1.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => PiLp.norm_apply_le (toForm (A k - A₀) x) i)
  have h2 := fun k => hLp k (hn k).memLp_two
  have h4 := fun k => hLp k (hn k).memLp_four
  have hcharge : ∀ k, charge he A₀ = charge he (A k) := fun k =>
    charge_eq_of_memLp he hτ (fun i => (hA₀ i).1) (fun i => (hA₀ i).2.1) (fun i => (hA k i).1)
      (fun i => (hA k i).2.1) hE (hEk k) (h2 k) (h4 k)
  have hcurv : ∀ k, ∃ x i j, curvature he (A k) i j x ≠ 0 := fun k => by
    by_contra! h1
    refine hc ((hcharge k).trans ?_)
    simp [charge, chargeDensity, h1]
  have hsign := fun k => h.weightedSign_eq ht (hA k) (hm k) hK₀ hd hτ hτG hδ hs h0 hw (hF k) hI
    (hF2 k) (hcurv k) (hl k) (hT k) (hval k).1 hC (hval k).2
  have hreg : ∀ k, quaternionBasis.det
      (movedDeriv e ρ q (C.path default) (C.weight default) μ (A k) (x k default)) ≠ 0 :=
      fun k h1 => weightedSign_ne_zero ht (hA k) (hm k) hτ hτG hδ hs (hT k) (by
    rw [hsign k, h1, sign_zero, SignType.coe_zero])
  -- the translates
  have hall' : ∀ k z y, ρ y = 1 →
      transportSum q (C.path default) (C.weight default) (fun i x => A k i (μ z x)) y = 0 →
        ∃ j, IsGaugeEquivalent e q (fun i x => A k i (μ z x)) (A j) ∧ y = x j default :=
      fun k z y hy h1 => by
    obtain ⟨u, hu, hB⟩ := h.exists_mem_solutionsNear he hA₀ z ht hflat (hAx k).1
    have h3 : IsGaugeEquivalent e q (fun i x => A k i (μ z x))
      (gaugeTransform e u fun i x => A k i (μ z x)) := ⟨u, hu, rfl⟩
    have h4 : C.value q (gaugeTransform e u fun i x => A k i (μ z x)) (fun _ => y) = 0 :=
        funext fun i => by
      rw [Unique.eq_default i]
      refine Prod.ext ((hw.transportSum_eq_zero_iff ht he
        (h.isConnection_comp (hA k) z) h3).2 h1) ?_
      exact (congrFun hC y).trans (sub_eq_zero.2 hy)
    obtain ⟨j, hj, hj'⟩ := hall (_, fun _ => y) ⟨hB, fun i => Unique.eq_default i ▸ hdom y hy, h4⟩
    exact ⟨j, h3.trans hj, congrFun hj' default⟩
  have h3 := h.sum_sign_ne_zero he hw ht hA (fun k => (hval k).2) (fun k => (hval k).1)
    (fun k j h1 h2 => hne k j h1 (funext fun i => by rw [Unique.eq_default i, h2])) hall' hreg
      (c := -(2 * charge he A₀)) (by simpa using hc) fun k => ?_
  · refine fun h4 => h3 ?_
    have h5 := congrArg (Int.cast (R := ℝ)) h4
    simpa [hsign] using h5
  · rw [hcharge k, h.two_mul_charge he hw ht hA₀ (hA k) (hEk k) hflat (hlim k) (h2 k) (h4 k) hγ
      fun p => isRegularAt_of_det_ne_zero (h.rootData.isLocalFrameOn_liftFrame he) fun hp => ?_,
        neg_neg]
    obtain ⟨j, hj⟩ := hall' k _ _ (h.place_height p) hp
    have h5 := h.sign_det_frameDeriv_movedSum he hw ht (hA k) (hval j).1 (p := p) hj
    exact sign_ne_zero.1 (h5.trans_ne (sign_ne_zero.2 (hreg j)))

end FurtherProofs.PropertyP
