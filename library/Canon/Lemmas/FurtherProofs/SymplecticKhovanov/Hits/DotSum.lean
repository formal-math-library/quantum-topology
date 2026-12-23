/-
The sum formula for the turns along discs with a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DotTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.MovingLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotFormula

/-!
# The sum formula for turns with a dot

The discs with a dot and further conditions that do not change under translation have a time.  On a
segment that moves with the disc a function turns about the origin, and the signed number of these
turns, less a step at the time of the dot, is a matrix.  It is a homotopy between the products of
the dot with the turns and with the turns less one, up to the zeros of the function on the segment.

## Main definitions

* `SeidelSmith.movingTurns`: the turns along a disc, less the step.

## Main results

* `SeidelSmith.sum_movingTurns`: **the formula**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

/-- The turns of `E` about the origin along the disc `u`, on the segment from `s₀` to `s₁` that
moves with the disc, less one if the time of the disc is larger than `τ`. -/
def movingTurns {X : Type*} [TopologicalSpace X] (E : X → ℂ) (T : C(closedBall (0 : ℂ) 1, X) → ℝ)
    (s₀ s₁ τ : ℝ) (b b' : ℂ) (u : C(closedBall (0 : ℂ) 1, X)) : ℤ :=
  turnsBetween b b' (fun t => SymplecticKhovanov.planeForm E (stripForm u)
    (segmentPoint s₀ s₁ (τ - T u) t)) - if τ < T u then 1 else 0

variable {d k l m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ}
  {G' : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ} {S S₀ S₁ : Set C(closedBall (0 : ℂ) 1, X)}
  {x z : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [MetricSpace W] {e : X → W} {T : C(closedBall (0 : ℂ) 1, X) → ℝ}

/-- **The sum formula for turns with a dot.**  Let `X` be the signed number of the discs with a dot
that stay on one side, `R` that of the turns of `E` along the discs with the conditions `G'`, and
`φ` the signed number of these discs.  Let `R'` be that of the turns along the discs of `S`, which
have both, less the step.  With `d` for the rigid discs, `d R' - R' d - X R + (R - φ) X`, with
signs, is the signed number of the zeros of `E` on the segment, other than the dot, along the discs
of `S` of index one more. -/
theorem sum_movingTurns [T2Space X] [SecondCountableTopology X] [Fintype ↥(Tα ∩ Tβ)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J G S x y)) (hS₀ : ∀ x y, Finite (SignedDiscs o J D S₀ x y))
    (hS₁ : ∀ x y, Finite (SignedDiscs o J G' S₁ x y))
    (hG : ∀ χ, IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (l + 1) ∧ ∃ h : MeanCondition d X l,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    -- the time
    {θ : X → ℝ} (hθ : ∀ w ∈ S ∪ S₁, (∀ c : ℝ, θ (stripForm w (1 / 2, c)) = T w + c) ∧
      ContinuousAt θ (stripForm w PointCondition.centre)) (hT₁ : ∀ w ∈ S₁, T w = 0)
    (hTg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ∃ g : MeanCondition d X 1,
        g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (fun w _ => T w) w)
    -- the ends
    (hends : ∀ χ, ∃ c : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕
        CutPairs o J D S₀ G' S₁ χ ⊕ CutPairs o J G' S₁ D S₀ χ ⊕ Empty →
          ℝ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      IsEndSystem c ∧
      (∀ i, ∀ t > 0, IsDirectedAt (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) (c i)
          (pairSign (dotPairSign Empty.elim) i) t) ∧
      (∀ i, ∃ v, ∀ ε > 0, ∀ᶠ t in atTop, c (.inl i) t ∈ laterDiscs e _ i.1.2.1.1.2 v ε) ∧
      (∀ i, ∃ u, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inl i)) t ∈
        earlierDiscs e _ u i.1.2.2.1.2 ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inr (.inl i))) t ∈
        laterDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, c (.inr (.inr (.inr (.inl i)))) t ∈
        earlierDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs₀' : s₀ < 1 / 2) (hs₁' : 1 / 2 < s₁) (hs₁ : s₁ < 1) {b b' : ℂ}
    -- the discs of the families
    (hhit : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₀, τ - T w⟩ / b).re ∧
      0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₁, τ - T w⟩ / b').re ∧
      ∀ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, SymplecticKhovanov.planeForm E (stripForm w) c = 0 →
        deriv (SymplecticKhovanov.planeForm E (stripForm w)) c ≠ 0 ∧
          ∃ ε ≠ 0, HasMovingHitSign o J χ G T E c w ε)
    (hdot : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ, T w = τ →
      SymplecticKhovanov.planeForm E (stripForm w) (1 / 2) = 0 ∧ ∃ h : MeanCondition d X l,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          ∀ v, h.slope (stripForm w) v = 0 → hitHeight E (stripForm w) (1 / 2) v = 0)
    -- the isolated discs
    (hE0 : ∀ x y, ∀ t : SignedDiscs o J G S x y, T t.1.2 ≠ τ ∧
      0 < (SymplecticKhovanov.planeForm E (stripForm t.1.2) ⟨s₀, τ - T t.1.2⟩ / b).re ∧
      0 < (SymplecticKhovanov.planeForm E (stripForm t.1.2) ⟨s₁, τ - T t.1.2⟩ / b').re ∧
      ∀ a ∈ Icc s₀ s₁ ×ℂ {τ - T t.1.2}, SymplecticKhovanov.planeForm E (stripForm t.1.2) a ≠ 0)
    (hE1 : ∀ x y, ∀ t : SignedDiscs o J G' S₁ x y,
      0 < (SymplecticKhovanov.planeForm E (stripForm t.1.2) ⟨s₀, τ⟩ / b).re ∧
      0 < (SymplecticKhovanov.planeForm E (stripForm t.1.2) ⟨s₁, τ⟩ / b').re ∧
      ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, SymplecticKhovanov.planeForm E (stripForm t.1.2) a ≠ 0) :
    (-1) ^ l * ∑ y, o.signedCount J x y (P x y) *
          weightedCount o J G S (movingTurns E T s₀ s₁ τ b b') y z -
        ∑ y, weightedCount o J G S (movingTurns E T s₀ s₁ τ b b') x y *
          o.signedCount J y z (P y z) -
        ∑ y, cutCount o J D S₀ x y * turnCount o J G' S₁ E s₀ s₁ τ b b' y z +
      (-1) ^ (k * m) * ∑ y, (turnCount o J G' S₁ E s₀ s₁ τ b b' x y - cutCount o J G' S₁ x y) *
        cutCount o J D S₀ y z = movingHitCount o J G T S E (Icc s₀ s₁ ×ℂ {τ}) x z := by
  set n₁ : C(closedBall (0 : ℂ) 1, X) → ℤ := fun u => turnsBetween b b' fun t =>
    SymplecticKhovanov.planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t)
  have key := sum_dotPairs (x := x) (z := z) hO hS hS₀ hS₁ (movingTurns E T s₀ s₁ τ b b') n₁
    (fun u => n₁ u - 1) (ι := fun _ => Empty) (fun _ => Empty.elim) (fun _ => Empty.elim)
    (H := fun χ => ∑ᶠ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ∑ᶠ c ∈ {c | c + T w * Complex.I ∈ Icc s₀ s₁ ×ℂ {τ} ∧
        SymplecticKhovanov.planeForm E (stripForm w) c = 0 ∧ c ≠ 1 / 2},
          movingHitSign o J χ G T E c w) fun χ => ?_
  · have h1 : ∀ y, weightedCount o J G' S₁ (fun u => n₁ u - 1) x y =
        turnCount o J G' S₁ E s₀ s₁ τ b b' x y - cutCount o J G' S₁ x y := fun y => by
      have := hS₁ x y
      rw [cutCount_eq_weightedCount, weightedCount_eq_finsum_signedDiscs,
        weightedCount_eq_finsum_signedDiscs, show turnCount o J G' S₁ E s₀ s₁ τ b b' x y =
          weightedCount o J G' S₁ n₁ x y from rfl, weightedCount_eq_finsum_signedDiscs,
        ← finsum_sub_distrib (toFinite _) (toFinite _)]
      exact finsum_congr fun t => mul_sub _ _ _
    simp only [h1, finsum_of_isEmpty (α := Empty), sub_zero] at key
    exact key
  have hs := hs₀'.trans hs₁'
  obtain ⟨c, hc, hd, h1, h2, h3, h4⟩ := hends χ
  have hw : ∀ i t, ∀ r : ℝ, θ (stripForm (c i t).1 (1 / 2, r)) = T (c i t).1 + r := fun i t =>
    (hθ _ (.inl (c i t).2.1)).1
  have hpath := (hG χ).sum_sign_mul_turnsBetween_sub hp hp' hα hβ hT hJ hF h𝒥 (hreg χ) (hTg χ) hc
    (pairSign_eq_one_or (dotPairSign_eq_one_or nofun))
    (fun i => (eventually_gt_atTop 0).mono (hd i)) hE hs₀ hs₀' hs₁' hs₁
    (fun w hw => (hhit χ w hw).2.2) (hdot χ) (fun w hw => (hhit χ w hw).1)
    (fun w hw => (hhit χ w hw).2.1)
    (δ := Sum.elim (fun i s => SymplecticKhovanov.planeForm E (stripForm i.1.2.1.1.2)
        (segmentPoint s₀ s₁ (τ - T i.1.2.1.1.2) s))
      (Sum.elim (fun i s => SymplecticKhovanov.planeForm E (stripForm i.1.2.2.1.2)
          (segmentPoint s₀ s₁ (τ - T i.1.2.2.1.2) s))
        (Sum.elim (fun i s => SymplecticKhovanov.planeForm E (stripForm i.1.2.2.1.2)
            (segmentPoint s₀ s₁ τ s))
          (Sum.elim (fun i s => SymplecticKhovanov.planeForm E (stripForm i.1.2.1.1.2)
            (segmentPoint s₀ s₁ τ s)) Empty.elim))))
    (m := Sum.elim (fun i => if τ < T i.1.2.1.1.2 then 1 else 0)
      (Sum.elim (fun i => if τ < T i.1.2.2.1.2 then 1 else 0)
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) Empty.elim)))) ?_ ?_
  · refine Eq.trans (finsum_congr fun i => congrArg _ ?_) hpath
    rcases i with i | i | i | i | i
    exacts [rfl, rfl, (sub_zero _).symm, rfl, i.elim]
  · have hpt : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (h : ℝ),
        0 < (SymplecticKhovanov.planeForm E (stripForm u) ⟨s₀, h⟩ / b).re →
        0 < (SymplecticKhovanov.planeForm E (stripForm u) ⟨s₁, h⟩ / b').re →
        (∀ a ∈ Icc s₀ s₁ ×ℂ {h}, SymplecticKhovanov.planeForm E (stripForm u) a ≠ 0) →
        let f := fun s => SymplecticKhovanov.planeForm E (stripForm u) (segmentPoint s₀ s₁ h s)
        ContinuousOn f (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0) ∧ 0 < (f 0 / b).re ∧
          0 < (f 1 / b').re := fun u h h5 h6 h7 => by
      refine ⟨(continuousOn_planeForm (τ := h) hE.continuous hs₀ hs hs₁ {u}).comp
        (f := fun s => ((⟨u, rfl⟩ : ({u} : Set C(closedBall (0 : ℂ) 1, X))), s)) (by fun_prop)
          fun s hs => ⟨mem_univ _, hs⟩, fun s h => h7 _ ((image_segmentPoint hs _ fun _ => True).le
            (mem_image_of_mem _ ⟨h, trivial⟩)).1, ?_, ?_⟩
      · simpa [segmentPoint] using h5
      · simpa [segmentPoint] using h6
    rintro (i | i | i | i | i)
    · obtain ⟨v, hv⟩ := h1 i
      obtain ⟨-, h5, h6, h7⟩ := hE0 _ _ i.1.2.1
      obtain ⟨g1, g2, g3, g4⟩ := hpt _ _ h5 h6 h7
      obtain ⟨h8, h9⟩ := hθ _ (.inl i.1.2.1.2.1.1)
      exact ⟨g1, g2, g3, g4, tendstoUniformlyOn_moving he h8 h9 τ hE.continuous hs₀ hs hs₁ (hw _)
        fun η hη => (hv _ (half_pos hη)).mono fun t ht =>
          ⟨0, (forall_dist_of_mem_laterDiscs hη ht).1⟩⟩
    · obtain ⟨u, hu⟩ := h2 i
      obtain ⟨-, h5, h6, h7⟩ := hE0 _ _ i.1.2.2
      obtain ⟨g1, g2, g3, g4⟩ := hpt _ _ h5 h6 h7
      obtain ⟨h8, h9⟩ := hθ _ (.inl i.1.2.2.2.1.1)
      exact ⟨g1, g2, g3, g4, tendstoUniformlyOn_moving he h8 h9 τ hE.continuous hs₀ hs hs₁ (hw _)
        fun η hη => (hu _ (half_pos hη)).mono fun t ht =>
          ⟨0, (forall_dist_of_mem_earlierDiscs hη ht).1⟩⟩
    · obtain ⟨h5, h6, h7⟩ := hE1 _ _ i.1.2.2
      obtain ⟨g1, g2, g3, g4⟩ := hpt _ _ h5 h6 h7
      obtain ⟨h8, h9⟩ := hθ _ (.inr i.1.2.2.2.1.1)
      refine ⟨g1, g2, g3, g4, ?_⟩
      have h10 := tendstoUniformlyOn_moving he h8 h9 τ hE.continuous hs₀ hs hs₁ (hw _)
        fun η hη => (h3 i _ (half_pos hη)).mono fun t ht =>
          let ⟨b, _, hb⟩ := (forall_dist_of_mem_laterDiscs hη ht).2
          ⟨b, hb⟩
      rwa [hT₁ _ i.1.2.2.2.1.1, sub_zero] at h10
    · obtain ⟨h5, h6, h7⟩ := hE1 _ _ i.1.2.1
      obtain ⟨g1, g2, g3, g4⟩ := hpt _ _ h5 h6 h7
      obtain ⟨h8, h9⟩ := hθ _ (.inr i.1.2.1.2.1.1)
      refine ⟨g1, g2, g3, g4, ?_⟩
      have h10 := tendstoUniformlyOn_moving he h8 h9 τ hE.continuous hs₀ hs hs₁ (hw _)
        fun η hη => (h4 i _ (half_pos hη)).mono fun t ht =>
          let ⟨b, _, hb⟩ := (forall_dist_of_mem_earlierDiscs hη ht).2
          ⟨-b, hb⟩
      rwa [hT₁ _ i.1.2.1.2.1.1, sub_zero] at h10
    · exact i.elim
  · rintro (i | i | i | i | i)
    · obtain ⟨v, hv⟩ := h1 i
      obtain ⟨h8, h9⟩ := hθ _ (.inl i.1.2.1.2.1.1)
      filter_upwards [eventually_lt_iff he h8 h9 τ (hw _) (hE0 _ _ i.1.2.1).1 fun η hη =>
        (hv _ (half_pos hη)).mono fun t ht => (forall_dist_of_mem_laterDiscs hη ht).1] with t ht
      simp only [ht]
      rfl
    · obtain ⟨u, hu⟩ := h2 i
      obtain ⟨h8, h9⟩ := hθ _ (.inl i.1.2.2.2.1.1)
      filter_upwards [eventually_lt_iff he h8 h9 τ (hw _) (hE0 _ _ i.1.2.2).1 fun η hη =>
        (hu _ (half_pos hη)).mono fun t ht => (forall_dist_of_mem_earlierDiscs hη ht).1] with t ht
      simp only [ht]
      rfl
    · obtain ⟨h8, h9⟩ := hθ _ (.inr i.1.2.2.2.1.1)
      exact (eventually_time_lt he h8 h9 τ (hw _) fun η hη => (h3 i _ (half_pos hη)).mono
        fun t ht => (forall_dist_of_mem_laterDiscs hη ht).2).mono fun t ht => if_neg ht.not_gt
    · obtain ⟨h8, h9⟩ := hθ _ (.inr i.1.2.1.2.1.1)
      exact (eventually_lt_time he h8 h9 τ (hw _) fun η hη => (h4 i _ (half_pos hη)).mono
        fun t ht => (forall_dist_of_mem_earlierDiscs hη ht).2).mono fun t ht => if_pos ht
    · exact i.elim

end SeidelSmith
