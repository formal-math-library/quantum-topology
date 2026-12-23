/-
Almost every height of the segment is regular for the discs over the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.SegmentHeights
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurnFormula

/-!
# Regular heights over the bigon

The discs over the bigon without pole meet the zeros of a function on a segment over the bigon.  If
these zeros are simple over a range of heights, then almost every height in this range is regular:
isolated discs have no zeros on the segment, and those along curves of discs have a sign.

## Main results

* `SeidelSmith.ae_hasRegularTurns`: **almost every height is regular.**
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
  [SecondCountableTopology X] {O : Set X} {f : X → ℂ} {O' : Set (X × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} {E : X × PlanePair → ℂ}
  {s₀ s₁ : ℝ} {b b' : ℂ}

/-- **Almost every height is regular** for the discs over the bigon without pole, if they are
regular and the zeros of `E` along them are simple over a range of heights. -/
theorem ae_hasRegularTurns [Finite ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
    (hE : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ E) (h0 : 0 < s₀) (h1 : s₁ < 1)
    (hreg : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ plainSections O f → ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧
        IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n)
    (hcorner : ∀ {x y v}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y v →
      (∃ b, ∀ z, (v z).2 = corners (true, b)) → (∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) →
        (∃ z z', v z ≠ v z') → deg y < deg x ∧ ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y v n)
    (hpole : ∀ {x y v}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y v →
      deg x - deg y = 1 → IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y v 1 →
        ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) {I : Set ℝ}
    (hz : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ plainSections O f → deg x - deg y ≤ 2 → ∀ q : ℂ, q.re ∈ Icc s₀ s₁ → q.im ∈ I →
        SymplecticKhovanov.planeForm E (stripForm w) q = 0 →
          deriv (SymplecticKhovanov.planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, τ ∈ I →
      (∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
        w ∈ plainSections O f → deg x - deg y ≤ 2 →
          0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re ∧
            0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re) →
      HasRegularTurns p o A deg O f E s₀ s₁ τ b b' := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hcut := fun {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (φ : WhitneyClass (restingSet L₀)
    (movingSet F L₁) (x : X × PlanePair) z) => hA.isCutOut_plainSections hf hO hL φ
  have hregular : ∀ {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} {k : ℕ}, deg x - deg z = k →
      ∀ φ, ∀ w ∈ plainSections O f ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
        (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z φ,
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w k ∧
            ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) 1, h.IsGermAt (moduliSpace
              𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z
                φ) (fun u => ![bigonTime u]) w ∧ h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A
                  (x : X × PlanePair) z w := fun {x z k} hxz φ w hw => by
    obtain ⟨n, hn, hr⟩ := hreg (hM.1 hw.2).1 hw.1
    obtain rfl : n = k := by omega
    obtain ⟨g, hg, hgv, hg'⟩ := hw.1.1.exists_isRegularAt hp hp' hT hJ (hM.1 hw.2).1 hr
    exact ⟨hr, g, ⟨hg, .of_forall fun v => (hgv v).symm⟩, hg'⟩
  have hclass := fun {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} {w : C(closedBall (0 : ℂ) 1, _)}
    (hw : IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w) =>
      (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩)
        ).eventually_class w hw.isWhitneyDisk
  have htwo : ∀ᵐ τ : ℝ, ∀ x z : ↥(restingSet L₀ ∩ movingSet F L₁), deg x - deg z = 2 →
      ∀ w ∈ plainSections O f ∩
        {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w},
        ∀ φ, w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
          (x : X × PlanePair) z φ → ∀ q : ℂ, q.re ∈ Icc s₀ s₁ ∧ q.im ∈ I → q.im = τ →
            SymplecticKhovanov.planeForm E (stripForm w) q = 0 →
              ∃ ε ≠ 0, HasHitSign o A φ (fun u => ![bigonTime u]) E q w ε := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun z => ?_
    by_cases hxz : deg x - deg z = 2
    swap
    · exact .of_forall fun τ h => absurd h hxz
    refine (ae_forall_mem_of_nhdsWithin fun w hw => ?_).mono fun τ hτ _ => hτ
    set φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z :=
      Quot.mk _ ⟨w, hw.2.isWhitneyDisk⟩
    refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hclass hw.2)),
      ((hcut φ).ae_exists_hasHitSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 (hregular hxz φ) hE
        (Q := {q | q.re ∈ Icc s₀ s₁ ∧ q.im ∈ I})
        (fun q hq => ⟨h0.trans_le hq.1.1, hq.1.2.trans_lt h1⟩)
        fun u hu q hq => hz (hM.1 hu.2).1 hu.1 hxz.le q hq.1 hq.2).mono fun τ hτ u hu φ' hu' => ?_⟩
    obtain rfl : φ' = φ := (hM.1 hu').2.symm.trans (hu.2 hu.1.2.isWhitneyDisk)
    exact hτ u ⟨hu.1.1, hu'⟩
  have hone : ∀ᵐ τ : ℝ, ∀ x z : ↥(restingSet L₀ ∩ movingSet F L₁), deg x - deg z = 1 → τ ∈ I →
      ∀ w ∈ plainSections O f ∩
        {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w},
          ∀ q ∈ Icc s₀ s₁ ×ℂ {τ - 0}, SymplecticKhovanov.planeForm E (stripForm w) q ≠ 0 := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun z => ?_
    by_cases hxz : deg x - deg z = 1
    swap
    · exact .of_forall fun τ h => absurd h hxz
    refine (ae_forall_planeForm_ne_zero (T := fun _ => 0) (fun w hw => ?_) fun w hw q hq hqI =>
      hz hw.2 hw.1 (by omega) q hq (by simpa using hqI)).mono fun τ hτ _ => hτ
    have hwM := hM.2 ⟨hw.2, (rfl : _ = (Quot.mk _ ⟨w, hw.2.isWhitneyDisk⟩ :
      WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z))⟩
    obtain ⟨hr, g, hg, hg'⟩ := hregular hxz _ w ⟨hw.1, hwM⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1
      ((hcut _).eventually_eq hp hp' hα hβ hT hJ hF ⟨hw.1, hwM⟩ hr hg hg')),
      mem_nhdsWithin_of_mem_nhds (hclass hw.2)] with u hu h3 h4
    exact h3 ⟨hu.1, hM.2 ⟨hu.2, h4 hu.2.isWhitneyDisk⟩⟩
  filter_upwards [htwo, hone] with τ h2 h3 hτ hre
  exact {
    exists_index := hreg
    re_pos := hre
    ne_zero := fun {x y w} hw hwP hxy a ha =>
      h3 ⟨x, hw.left_mem⟩ ⟨y, hw.right_mem⟩ hxy hτ w ⟨hwP, hw⟩ a ⟨ha.1, by simpa using ha.2⟩
    exists_hasHitSign := fun {x y φ} hxy w hw a ha =>
      h2 x y hxy w ⟨hw.1, (hM.1 hw.2).1⟩ φ hw.2 a ⟨ha.1, ha.2 ▸ hτ⟩ ha.2
    exists_index_corner := hcorner
    notMem_zeros := hpole }

end SeidelSmith
