/-
Almost every height of the segment is regular for the discs over the bigon with a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.SegmentHeights
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotTurns

/-!
# Regular heights over the bigon with a dot

The discs over translates of the bigon without pole and with a dot meet the zeros of a function on a
segment over the bigon.  If these zeros are simple over a range of heights, then almost every height
in this range is regular: isolated discs have no zeros on the segment, and those along curves of
discs have a sign.

## Main results

* `SeidelSmith.ae_hasRegularDotTurns`: **almost every height is regular.**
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
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} {E : X × PlanePair → ℂ}
  {s₀ s₁ : ℝ} {b b' : ℂ}

/-- **Almost every height is regular** for the discs over translates of the bigon without pole and
with a dot, if they are regular and the zeros of `E` along them are simple over a range of
heights. -/
theorem ae_hasRegularDotTurns [Finite ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
    (hE : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ E) (h0 : 0 < s₀) (h1 : s₁ < 1)
    (hH : ∀ q ∈ closure (H.fibre c), ¬(q.1 ∈ O ∧ f q.1 = 0) → q ∈ H.fibre c)
    (hs : ∀ q ∈ H.fibre c, Function.Surjective (H.form q))
    (hreg : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ H.discs c ∩ (movedPlainSections O f ∪ cornerDiscs O f) →
        (∃ n : ℕ, (n : ℤ) = deg x - deg y ∧
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y w n) ∧
            H.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y w) {I : Set ℝ} (hI : IsOpen I)
    (hz : ∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
      w ∈ H.discs c ∩ movedPlainSections O f → deg x - deg y ≤ 3 → ∀ q : ℂ, q.re ∈ Icc s₀ s₁ →
        q.im + bigonTime w ∈ I → SymplecticKhovanov.planeForm E (stripForm w) q = 0 →
          deriv (SymplecticKhovanov.planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, τ ∈ I →
      (∀ {x y w}, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w →
        w ∈ H.discs c ∩ movedPlainSections O f → deg x - deg y ≤ 3 →
          0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₀, τ - bigonTime w⟩ / b).re ∧
            0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₁, τ - bigonTime w⟩ / b').re) →
      (∀ q ∈ H.fibre c, q.2 = (rightCorner, stripForm planeBigon (1 / 2, τ)) →
        E q = 0 ∧ ∀ v, H.form q v = 0 → derivAt E q v = 0) →
      HasRegularDotTurns p o A deg O f E s₀ s₁ τ b b' H c := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hcut := fun {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (φ : WhitneyClass (restingSet L₀)
    (movingSet F L₁) (x : X × PlanePair) z) => hA.isCutOut_dottedPlainSections hf hO hL hs φ
  have hregular : ∀ {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} {k : ℕ}, deg x - deg z = k →
      ∀ φ, ∀ w ∈ H.discs c ∩ movedPlainSections O f ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
        (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z φ,
          IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w k ∧
            ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) 2, h.IsGermAt (moduliSpace
              𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z
                φ) H.conditions w ∧ h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A
                  (x : X × PlanePair) z w := fun {x z k} hxz φ w hw => by
    obtain ⟨⟨n, hn, hr⟩, hg⟩ := hreg (hM.1 hw.2).1 ⟨hw.1.1, .inl hw.1.2⟩
    obtain rfl : n = k := by omega
    exact ⟨hr, H.mean, ⟨PointCondition.isDefinedAt_mean.2 ⟨hw.1.1.1, hs _ hw.1.1⟩,
      .of_forall fun _ => PointCondition.value_mean.symm⟩, hg.mean hw.1.1.1⟩
  have hthree : ∀ᵐ τ : ℝ, ∀ x z : ↥(restingSet L₀ ∩ movingSet F L₁), deg x - deg z = 3 → τ ∈ I →
      ∀ φ, ∀ w ∈ H.discs c ∩ movedPlainSections O f ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
        (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z φ,
          ∀ q ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w},
            SymplecticKhovanov.planeForm E (stripForm w) q = 0 →
              ∃ ε ≠ 0, HasMovingHitSign o A φ H.conditions bigonTime E q w ε := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun z => ?_
    by_cases hxz : deg x - deg z = 3
    swap
    · exact .of_forall fun τ h => absurd h hxz
    refine (ae_exists_hasMovingHitSign hp hp' hα hβ hT hJ hF h𝒥 hcut (hregular hxz)
      (fun φ w hw => ?_) hE h0 h1 hI fun w hw hwd => hz hwd hw hxz.le).mono fun τ hτ _ => hτ
    obtain ⟨θ, hθ⟩ := hw.1.2.1
    obtain ⟨g, -, -, hg, hgv⟩ := exists_value_eq_bigonTime (d := d)
      (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
    exact ⟨g, hg, .of_forall fun v => ((hgv v).trans (Matrix.vec_single_eq_const _)).symm⟩
  have htwo : ∀ᵐ τ : ℝ, ∀ x z : ↥(restingSet L₀ ∩ movingSet F L₁), deg x - deg z = 2 → τ ∈ I →
      ∀ w ∈ H.discs c ∩ movedPlainSections O f ∩
        {w | IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w},
          ∀ q ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w},
            SymplecticKhovanov.planeForm E (stripForm w) q ≠ 0 := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun z => ?_
    by_cases hxz : deg x - deg z = 2
    swap
    · exact .of_forall fun τ h => absurd h hxz
    refine (ae_forall_planeForm_ne_zero (fun w hw => ?_) fun w hw =>
      hz hw.2 hw.1 (by omega)).mono fun τ hτ _ => hτ
    set φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z :=
      Quot.mk _ ⟨w, hw.2.isWhitneyDisk⟩
    have hwM := hM.2 ⟨hw.2, (rfl : _ = φ)⟩
    obtain ⟨hr, g, hg, hg'⟩ := hregular hxz φ w ⟨hw.1, hwM⟩
    have h2 := eventually_nhdsWithin_iff.1 ((hcut φ).eventually_eq hp hp' hα hβ hT hJ hF
      ⟨hw.1, hwM⟩ hr hg hg')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds
      ((hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 φ).eventually_class w hw.2.isWhitneyDisk)]
      with u hu h3 h4
    exact h3 ⟨hu.1, hM.2 ⟨hu.2, h4 hu.2.isWhitneyDisk⟩⟩
  filter_upwards [hthree, htwo] with τ h3 h2 hτ hre h4
  exact {
    mem_fibre := hH
    surjective_form := hs
    isRegularAt := hreg
    re_pos := hre
    ne_zero := fun {x y w} hw hwP hxy => h2 ⟨x, hw.left_mem⟩ ⟨y, hw.right_mem⟩ hxy hτ w ⟨hwP, hw⟩
    exists_hasMovingHitSign := fun {x y φ} hxy w hw a ha h0 =>
      ⟨hz (hM.1 hw.2).1 hw.1 hxy.le a ha.1 (by rwa [ha.2, sub_add_cancel]) h0,
        h3 x y hxy hτ φ w hw a ha h0⟩
    eq_zero := h4 }

end SeidelSmith
