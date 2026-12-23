/-
The sum formula for the turns along isolated discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Turns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SumFormula

/-!
# The sum formula for turns

Conditions isolate discs along which a function has no zeros on a segment of the strip, and it turns
about the origin there.  The signed number of these turns is a matrix.  It commutes with the matrix
of the rigid discs up to the zeros of the function along the discs of index one more.

## Main results

* `SymplecticKhovanov.sum_signedCount_mul_turnCount_sub`: the formula.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt splice)

noncomputable section

namespace SymplecticKhovanov

/-- A continuous function of maps that converge uniformly on a compact set, seen in a metric space
in which their target is embedded, converges uniformly. -/
theorem tendstoUniformlyOn_comp_of_isEmbedding {ι X W : Type*} [TopologicalSpace X]
    [PseudoMetricSpace W] {e : X → W} (he : Topology.IsEmbedding e) {E : X → ℂ} (hE : Continuous E)
    {K : Set ℝ} (hK : IsCompact K) {l : Filter ι} {w : ι → ℝ → X} {u : ℝ → X}
    (hu : ContinuousOn u K) (h : TendstoUniformlyOn (fun i => e ∘ w i) (e ∘ u) l K) :
    TendstoUniformlyOn (fun i => E ∘ w i) (E ∘ u) l K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto] at h ⊢
  intro x hx
  have h1 : Tendsto (fun y : ι × ℝ => u y.2) (l ×ˢ 𝓝[K] x) (𝓝 (u x)) :=
    (hu x hx).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun y : ι × ℝ => w y.1 y.2) (l ×ˢ 𝓝[K] x) (𝓝 (u x)) :=
    he.tendsto_nhds_iff.2 (((he.continuous.tendsto _).comp h1).congr_uniformity (h x hx))
  exact (((hE.tendsto _).comp h1).prodMk_nhds ((hE.tendsto _).comp h2)).mono_right
    (nhds_le_uniformity _)

section Limits

variable {ι X W : Type*} [TopologicalSpace X] [MetricSpace W] {e : X → W}
  (he : Topology.IsEmbedding e) {E : X → ℂ} (hE : Continuous E) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
  (hs : s₀ < s₁) (hs₁ : s₁ < 1) (τ : ℝ) {l : Filter ι}
include he hE hs₀ hs hs₁

/-- The values on a segment along discs that converge near it. -/
theorem tendstoUniformlyOn_segment {w : ι → C(closedBall (0 : ℂ) 1, X)}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : ∀ ε > 0, ∀ᶠ i in l, ∀ s,
      dist (stripCurve e (w i) s τ) (stripCurve e u s τ) < ε) :
    TendstoUniformlyOn (fun i t => planeForm E (stripForm (w i)) (segmentPoint s₀ s₁ τ t))
      (fun t => planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t)) l (Icc 0 1) := by
  have hseg := fun t ht => segmentPoint_mem_openStrip (t := t) τ hs₀ hs hs₁ ht
  refine tendstoUniformlyOn_comp_of_isEmbedding he hE isCompact_Icc
    (w := fun i t => stripForm (w i) (Complex.equivRealProdCLM (segmentPoint s₀ s₁ τ t)))
    (u := fun t => stripForm u (Complex.equivRealProdCLM (segmentPoint s₀ s₁ τ t)))
    ((StripDisc.continuousOn_stripForm u).comp ?_ fun t ht => TR.openStrip_subset_strip
      (hseg t ht)) (tendstoUniformlyOn_iff.2 fun ε hε => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ => (s₀ + t * (s₁ - s₀), τ)).continuousOn
  · filter_upwards [h ε hε] with i hi t ht
    have h1 := hi ⟨s₀ + t * (s₁ - s₀), Ioo_subset_Icc_self (hseg t ht).1⟩
    rwa [dist_comm, stripCurve, stripCurve, GLUB.apply_stripPointIn, GLUB.apply_stripPointIn] at h1

/-- The values on a segment along discs near the disc `u`, followed by `v` later and later. -/
theorem tendstoUniformlyOn_of_laterDiscs {S : Set C(closedBall (0 : ℂ) 1, X)} {w : ι → S}
    {u v : C(closedBall (0 : ℂ) 1, X)} (h : ∀ ε > 0, ∀ᶠ i in l, w i ∈ laterDiscs e S u v ε) :
    TendstoUniformlyOn (fun i t => planeForm E (stripForm (w i).1) (segmentPoint s₀ s₁ τ t))
      (fun t => planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t)) l (Icc 0 1) := by
  refine tendstoUniformlyOn_segment he hE hs₀ hs hs₁ τ fun ε hε => ?_
  have hη : 0 < min ε (2 * |τ| + 1)⁻¹ := lt_min hε (by positivity)
  filter_upwards [h _ hη] with i ⟨b, δ, hδ, hb, hd⟩ s
  have h1 := (le_inv_comm₀ hη (by positivity)).1 (min_le_right ε _)
  have h2 := GLUB.splice_add_left (stripCurve e u) (stripCurve e v) (a := 0) (b := b) (t := τ)
    (by linarith [le_abs_self τ]) s
  rw [zero_add] at h2
  exact h2 ▸ ((hd s τ).trans_lt hδ).trans_le (min_le_left _ _)

/-- The values on a segment along discs near the disc `v`, preceded by `u` earlier and earlier. -/
theorem tendstoUniformlyOn_of_earlierDiscs {S : Set C(closedBall (0 : ℂ) 1, X)} {w : ι → S}
    {u v : C(closedBall (0 : ℂ) 1, X)} (h : ∀ ε > 0, ∀ᶠ i in l, w i ∈ earlierDiscs e S u v ε) :
    TendstoUniformlyOn (fun i t => planeForm E (stripForm (w i).1) (segmentPoint s₀ s₁ τ t))
      (fun t => planeForm E (stripForm v) (segmentPoint s₀ s₁ τ t)) l (Icc 0 1) := by
  refine tendstoUniformlyOn_segment he hE hs₀ hs hs₁ τ fun ε hε => ?_
  have hη : 0 < min ε (2 * |τ| + 1)⁻¹ := lt_min hε (by positivity)
  filter_upwards [h _ hη] with i ⟨b, δ, hδ, hb, hd⟩ s
  have h1 := (le_inv_comm₀ hη (by positivity)).1 (min_le_right ε _)
  have h2 := GLUB.splice_add_right (stripCurve e u) (stripCurve e v) (a := -b) (b := 0) (t := τ)
    (by linarith [neg_abs_le τ]) s
  rw [zero_add] at h2
  exact h2 ▸ ((hd s τ).trans_lt hδ).trans_le (min_le_left _ _)

end Limits

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {x z : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {W : Type*} [MetricSpace W] {e : X → W}

/-- **The sum formula for turns.**  Let `R` be the signed number of the turns of `E` on a segment,
along the discs of `S` that the `k` conditions `G` isolate, and `d` that of the rigid discs.  Then
`(-1) ^ k d R - R d` is the signed number of the zeros of `E` on the segment along the discs of `S`
of index one more. -/
theorem sum_signedCount_mul_turnCount_sub [T2Space X] [SecondCountableTopology X]
    [Fintype ↥(Tα ∩ Tβ)] (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S, ∃ z z', w z ≠ w z')
    (hO : ∀ x y, Finite (SignedOrbits o J P x y)) (hS : ∀ x y, Finite (SignedDiscs o J G S x y))
    (hG : ∀ χ, IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (ψ : WhitneyClass Tα Tβ (y : X) z) u v, IsLatePair k J p P S φ ψ u v →
        ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
            h.IsRegularAt p Tα Tβ J (x : X) y u ∧
            h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) G S
              u v)
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (ψ : WhitneyClass Tα Tβ (y : X) z) u v, IsEarlyPair k J p P S φ ψ u v →
        ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) G v ∧
            h.IsRegularAt p Tα Tβ J (y : X) z v ∧
            h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) G S
              u v)
    (hseq : ∀ χ, ∀ w : ℕ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧ ((∃ w', Tendsto (w ∘ j) atTop (𝓝 w')) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          ((IsLatePair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r (stripCurve e (w (j n)).1)) ∨
            IsEarlyPair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0 (stripCurve e (w (j n)).1))))
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1) {b b' : ℂ}
    -- the discs of the families
    (hhit : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      0 < (planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re ∧
      0 < (planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re ∧
      ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm w) a = 0 → ∃ ε ≠ 0, HasHitSign o J χ G E a w ε)
    -- the isolated discs
    (hE0 : ∀ x y, ∀ t : SignedDiscs o J G S x y,
      0 < (planeForm E (stripForm t.1.2) ⟨s₀, τ⟩ / b).re ∧
      0 < (planeForm E (stripForm t.1.2) ⟨s₁, τ⟩ / b').re ∧
      ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm t.1.2) a ≠ 0) :
    (-1) ^ k * ∑ y, o.signedCount J x y (P x y) * turnCount o J G S E s₀ s₁ τ b b' y z -
      ∑ y, turnCount o J G S E s₀ s₁ τ b b' x y * o.signedCount J y z (P y z) =
        hitCount o J G S E (Icc s₀ s₁ ×ℂ {τ}) x z := by
  set n : C(closedBall (0 : ℂ) 1, X) → ℤ := fun u =>
    turnsBetween b b' fun t => planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t)
  have key := sum_signedCount_mul_add_sum_mul_signedCount hO hS n ((-1) ^ k) (-1)
    (T := fun χ => ∑ᶠ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ∑ᶠ a ∈ {a ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm w) a = 0},
        hitSign o J χ G E a w) fun χ => ?_
  · rw [neg_one_mul, ← sub_eq_add_neg] at key
    exact key
  obtain ⟨l, hl, hd, h1, h2, -⟩ := exists_isEndSystem_of_pairs hp hp' hα hβ hT hJ hF he h𝒥 hP hne
    hO hS (hG χ) (hreg χ) (fun y φ ψ u v hχ h => by
      subst hχ
      exact hlate y φ ψ u v h)
    (fun y φ ψ u v hχ h => by
      subst hχ
      exact hearly y φ ψ u v h) (ι := Empty) (b := nofun) (L := nofun) (σ := nofun) nofun nofun
    nofun fun w => by
      obtain ⟨j, hj, h | h⟩ := hseq χ w
      exacts [⟨j, hj, .inl h⟩, ⟨j, hj, .inr (.inr h)⟩]
  have hlim : ∀ {x y} (t : SignedDiscs o J G S x y),
      ContinuousOn (fun s => planeForm E (stripForm t.1.2) (segmentPoint s₀ s₁ τ s)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, planeForm E (stripForm t.1.2) (segmentPoint s₀ s₁ τ s) ≠ 0) ∧
      0 < (planeForm E (stripForm t.1.2) (segmentPoint s₀ s₁ τ 0) / b).re ∧
      0 < (planeForm E (stripForm t.1.2) (segmentPoint s₀ s₁ τ 1) / b').re := fun {x y} t => by
    obtain ⟨h3, h4, h5⟩ := hE0 x y t
    refine ⟨(continuousOn_planeForm (τ := τ) hE.continuous hs₀ hs hs₁ S).comp
      (f := fun s => ((⟨t.1.2, t.2.1.1⟩ : S), s)) (by fun_prop) fun s hs => ⟨mem_univ _, hs⟩,
      fun s h => h5 _ ((image_segmentPoint hs τ fun _ => True).le
        (mem_image_of_mem _ ⟨h, trivial⟩)).1, ?_, ?_⟩
    · simpa [segmentPoint] using h3
    · simpa [segmentPoint] using h4
  refine Eq.trans ?_ ((hG χ).sum_sign_mul_turnsBetween_eq hp hp' hα hβ hT hJ hF h𝒥 (hreg χ) hl
    (pairSign_eq_one_or nofun) (fun i => (eventually_gt_atTop 0).mono (hd i)) hE hs₀ hs hs₁
    (fun w hw => (hhit χ w hw).2.2) (fun w hw => (hhit χ w hw).1) (fun w hw => (hhit χ w hw).2.1)
    (δ := Sum.elim (fun t s => planeForm E (stripForm t.1.2.1.1.2) (segmentPoint s₀ s₁ τ s))
      (Sum.elim (fun t s => planeForm E (stripForm t.1.2.2.1.2) (segmentPoint s₀ s₁ τ s)) nofun))
    ?_)
  · have h3 := finsum_pairSign_mul (χ := χ) hO hS (ι := Empty) nofun nofun n
    rw [finsum_of_isEmpty (α := Empty), add_zero] at h3
    refine h3.symm.trans (finsum_congr fun i => ?_)
    rcases i with i | i | i
    exacts [rfl, rfl, i.elim]
  · rintro (i | i | i)
    · obtain ⟨v, -, hv⟩ := h1 i
      obtain ⟨h3, h4, h5, h6⟩ := hlim i.1.2.1
      exact ⟨h3, h4, h5, h6, tendstoUniformlyOn_of_laterDiscs he hE.continuous hs₀ hs hs₁ τ hv⟩
    · obtain ⟨u, -, hu⟩ := h2 i
      obtain ⟨h3, h4, h5, h6⟩ := hlim i.1.2.2
      exact ⟨h3, h4, h5, h6, tendstoUniformlyOn_of_earlierDiscs he hE.continuous hs₀ hs hs₁ τ hu⟩
    · exact i.elim

end SymplecticKhovanov
