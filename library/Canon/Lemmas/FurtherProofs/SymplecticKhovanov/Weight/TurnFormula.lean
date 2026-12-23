/-
The boundary of the discs over the bigon without pole, and the turns of a function along them.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.SumFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionValues

/-!
# The sum formula for turns over the bigon

The discs over the bigon itself without pole are cut out by one condition, the time of the bigon.
Between points whose degrees differ by one they are isolated, and a function turns about the origin
along a segment; between points whose degrees differ by two they are curves, which end where a rigid
disc breaks off.  So the signed numbers of the turns are a homotopy, up to signs, between zero and
the signed numbers of the zeros of the function along these curves.

## Main definitions

* `SeidelSmith.plainSections O f`: the discs over the bigon itself without pole.
* `SeidelSmith.HasRegularTurns`: these discs are regular, and the function has regular zeros.

## Main results

* `SeidelSmith.IsSuspension.isCutOut_plainSections`: the time cuts out these discs.
* `SeidelSmith.hasLimits_plainSections`: their limits.
* `SeidelSmith.HasRegularTurns.sum_signedCount_mul_add`: **the formula**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open EmbeddedKahler (IsCutOutWithIndex)
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- The discs over the bigon itself without pole. -/
def plainSections {X : Type*} [TopologicalSpace X] (O : Set X) (f : X → ℂ) :
    Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  {u | IsOverBigon 0 u ∧ ∀ z, ¬((u z).1 ∈ O ∧ f (u z).1 = 0)}

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}

/-- **The limits of the discs over the bigon without pole.** -/
theorem hasLimits_plainSections {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    {Tα Tβ : Set (X × PlanePair)} {deg : X × PlanePair → ℤ}
    (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (he : Topology.IsInducing e)
    (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p.1 ∈ O ∧ f p.1 = 0))
    (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
      (plainSections O f ∩ {u | IsDiscBetween Tα Tβ A x z u}))
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → v ∈ plainSections O f → deg y' < deg y)
    (hrest : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → (∃ b, ∀ z, (v z).2 = corners (true, b)) →
      (∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) → (∃ z z', v z ≠ v z') → deg y' < deg y) :
    HasLimits Tα Tβ A e deg 1 (plainSections O f) (plainSections O f)
      {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)} := by
  have key : ∀ {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)},
      (∀ n z, ¬((u n z).1 ∈ O ∧ f (u n z).1 = 0)) → ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 →
        ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 c,
          ¬(stripForm (u p.1) (Complex.equivRealProdCLM p.2) ∈ Prod.fst ⁻¹' O ∧
            SymplecticKhovanov.planeForm (f ∘ Prod.fst) (stripForm (u p.1)) p.2 = 0) := by
    intro u hu c hc
    filter_upwards [((Complex.continuous_re.tendsto c).eventually
      (Icc_mem_nhds hc.1 hc.2)).prod_inr atTop] with p hp
    have h1 := hu p.1 (StripPath.stripPoint (p.2.im, ⟨p.2.re, hp⟩))
    rwa [show u p.1 _ = _ from StripPath.stripArc_eq_stripForm (u p.1) p.2.im ⟨p.2.re, hp⟩] at h1
  refine ⟨hc, fun {x z y y' v u} hu hv h => ?_, fun {y y' v} hv h => hdeg y y' v hv h,
    fun {x z y y' v u t} hu ht hv h => ?_, fun {y y' v} hv h => hrest y y' v hv h.1 h.2⟩
  · exact ⟨IsOverBigon.of_tendstoOnParts (fun n => (hu n).1.1) h he tendsto_const_nhds,
      h.forall_notMem_zeros he hf hA (fun n => (hu n).2.isHolomorphicDisk) hv hT
        (key fun n => (hu n).1.2)⟩
  · have hθ : ∀ n, IsOverBigon (t n) (translate (t n) (u n)) := fun n => by
      simpa using (hu n).1.1.translate (t n)
    exact ⟨IsOverBigon.eq_corners hθ h he ht, h.forall_notMem_zeros he hf hA
      (fun n => ((hu n).2.translate hA _).isHolomorphicDisk) hv hT
        (key (u := fun n => translate (t n) (u n)) fun n z => (hu n).1.2 _)⟩

/-- The discs over the bigon itself without pole are regular for the degrees `deg`.  If the degree
falls by at most two, then the function `E` maps the ends of the segment from `s₀` to `s₁`, at the
time `τ`, to the half planes about `b` and `b'`.  If it falls by two, the zeros on the segment have
signs, and if it falls by one, there are none.  The discs over a corner without pole are regular,
and so rigid discs have no pole. -/
structure HasRegularTurns (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
    {Tα Tβ : Set (X × PlanePair)} (o : CoherentOrientation 𝒥 Tα Tβ)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (deg : X × PlanePair → ℤ)
    (O : Set X) (f : X → ℂ) (E : X × PlanePair → ℂ) (s₀ s₁ τ : ℝ) (b b' : ℂ) : Prop where
  exists_index : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → w ∈ plainSections O f →
    ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧ IsRegularOfIndex p Tα Tβ A x y w n
  re_pos : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → w ∈ plainSections O f → deg x - deg y ≤ 2 →
    0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re ∧
      0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re
  ne_zero : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → w ∈ plainSections O f → deg x - deg y = 1 →
    ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, SymplecticKhovanov.planeForm E (stripForm w) a ≠ 0
  exists_hasHitSign : ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X × PlanePair) y},
    deg x - deg y = 2 → ∀ w ∈ plainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) y φ,
        ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, SymplecticKhovanov.planeForm E (stripForm w) a = 0 →
          ∃ ε ≠ 0, HasHitSign o A φ (fun u => ![bigonTime u]) E a w ε
  exists_index_corner : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v →
    (∃ b, ∀ z, (v z).2 = corners (true, b)) → (∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) →
      (∃ z z', v z ≠ v z') → deg y < deg x ∧
        ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧ IsRegularOfIndex p Tα Tβ A x y v n
  notMem_zeros : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v → deg x - deg y = 1 →
    IsRegularOfIndex p Tα Tβ A x y v 1 → ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)

section Suspension

variable {O' : Set (X × PlanePair)} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X}
  {L₀ L₁ : Set X} {u v : C(closedBall (0 : ℂ) 1, X × PlanePair)} (hA : IsSuspension K O' A)
  (hf : ∀ r, IsPoleFunction (K r) O f) (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))

namespace IsSuspension

include hA hL in
/-- Between the corners of the bigon the discs over it are those with the time zero. -/
theorem mem_plainSections_iff {x y : X × PlanePair}
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) (hx : x.2 = corners (true, false))
    (hy : y.2 = corners (true, true)) : u ∈ plainSections O f ↔ bigonTime u = 0 ∧
      ∀ q ∈ HeegaardFloer.strip, ¬((stripForm u q).1 ∈ O ∧ f (stripForm u q).1 = 0) := by
  have hval : ∀ t q, u (StripPath.stripPoint (t, q)) = stripForm u (q, t) := fun t q =>
    StripPath.stripArc_eq_stripForm u t q
  refine ⟨fun h => ⟨h.1.bigonTime_eq, fun q hq => hval q.2 ⟨q.1, hq.1⟩ ▸ h.2 _⟩, fun h => ⟨?_, ?_⟩⟩
  · have := hA.isOverBigon hu hx hy
    rwa [h.1] at this
  · intro z
    rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, q⟩, rfl⟩
    · exact (hu.notMem_ends hL).1
    · exact (hu.notMem_ends hL).2
    · exact hval t q ▸ h.2 _ ⟨q.2, mem_univ _⟩

include hA hf hO

/-- Near a disc over the bigon without pole, on bounded parts of the strip, the discs without pole
are those with the same time. -/
theorem eventually_iff_bigonTime_eq (hu : u ∈ plainSections O f)
    {l : Filter C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hl : IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} u l) :
    ∀ᶠ w in l, (bigonTime w = 0 ∧ ∀ q ∈ HeegaardFloer.strip,
      ¬((stripForm w q).1 ∈ O ∧ f (stripForm w q).1 = 0)) ↔
        (![bigonTime w] : Fin 1 → ℝ) = ![bigonTime u] := by
  filter_upwards [hl.eventually_forall_mem_of_mem (IsSheared.isPoleFunction hA
    (fun ζ => hf (bend ζ)) hO).isClosed isOpen_empty fun q hq h =>
      hu.2 (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) (by
        rwa [show u _ = _ from StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1⟩])] with w hw
  rw [hu.1.bigonTime_eq]
  exact ⟨fun h => by rw [h.1], fun h => ⟨congrFun h 0, hw⟩⟩

include hL

/-- **The discs over the bigon without pole are cut out** by the time. -/
theorem isCutOut_plainSections {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}
    (φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y) :
    IsCutOut A φ (fun u => ![bigonTime u]) (plainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) := by
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hA.isAlmostComplexPath x.2 y.2 (φ := φ)
  refine ⟨inter_subset_right, fun w hw => ?_, fun w hw => ?_⟩
  · have hwd := (hM.1 hw.2).1
    obtain ⟨hx, hy⟩ := hw.1.1.eq_corners_of_isWhitneyDisk hwd.isWhitneyDisk
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.eventually_iff_bigonTime_eq hf hO hw.1
      (isNearOff_nhds (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO).isClosed
        (hwd.notMem_ends hL).1 (hwd.notMem_ends hL).2)), self_mem_nhdsWithin] with u hu huM
    rw [mem_inter_iff, and_iff_left huM, hA.mem_plainSections_iff hL (hM.1 huM).1 hx hy, hu]
  · obtain ⟨h, -, -, hd, hv⟩ := exists_value_eq_bigonTime (d := d)
      (hw.1.1.bigonPlace_eq PointCondition.centre_mem_strip).1
    exact ⟨h, hd, .of_forall fun v => (hv v).symm⟩

/-- The time is transverse at a regular disc over the bigon, and near this disc and a disc without
pole that follows or precedes it the discs over the bigon without pole are those with this time. -/
theorem exists_isGermBefore_bigonTime [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*}
    [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) {x y : X × PlanePair} {n : ℕ}
    (hu : u ∈ plainSections O f) (hud : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hn : IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A x y u n)
    (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) {M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hM : ∀ w ∈ M, ∃ x y, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w ∧
      x.2 = corners (true, false) ∧ y.2 = corners (true, true)) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) 1,
      (∀ M, g.IsGermAt M (fun u => ![bigonTime u]) u) ∧
      g.IsRegularAt p (restingSet L₀) (movingSet F L₁) A x y u ∧
      g.IsGermBefore e M (fun u => ![bigonTime u]) (plainSections O f) u v ∧
      g.IsGermAfter e M (fun u => ![bigonTime u]) (plainSections O f) v u := by
  obtain ⟨g, hg, hgv, hr⟩ := hu.1.exists_isRegularAt hp hp' hT hJ hud hn
  have hoff : g.IsGermOff A {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0}
      (fun u => ![bigonTime u]) u := ⟨hg, fun l _ => .of_forall fun v _ => (hgv v).symm⟩
  have hD := (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO).isClosed
  obtain ⟨hb, ht⟩ := hud.notMem_ends hL
  have hlev := fun l hl => (hA.eventually_iff_bigonTime_eq hf hO (l := l) hu hl).mono fun w hw
    (_ : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w) => hw
  have hMA : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w := fun w hw =>
    (hM w hw).elim fun x h => h.elim fun y h => h.1.isHolomorphicDisk
  have hiff : ∀ w ∈ M, w ∈ plainSections O f ↔ _ := fun w hw => by
    obtain ⟨x, y, h, hx, hy⟩ := hM w hw
    exact hA.mem_plainSections_iff hL h hx hy
  obtain ⟨ε, hε, h1⟩ := hoff.isGermBefore hlev he hD hb ht hv hMA
  obtain ⟨ε', hε', h2⟩ := hoff.isGermAfter hlev he hD hb ht hv hMA
  exact ⟨g, fun M => ⟨hg, .of_forall fun v => (hgv v).symm⟩, hr,
    ⟨ε, hε, fun b w hw hs => ⟨(h1 b w hw hs).1, (hiff w hw).trans (h1 b w hw hs).2⟩⟩,
    ⟨ε', hε', fun b w hw hs => ⟨(h2 b w hw hs).1, (hiff w hw).trans (h2 b w hw hs).2⟩⟩⟩

end IsSuspension

namespace HasRegularTurns

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} {W : Type*} [MetricSpace W]
  {e : X × PlanePair → W} {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
  {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
  (h : HasRegularTurns p o A deg O f E s₀ s₁ τ b b') (hp : 2 < p) (hp' : p ≠ ⊤)
  (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
  (he : Topology.IsEmbedding e)
  (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
  (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (hs : s₀ < s₁)
  (h1 : s₁ < 1)
  (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
    HasChains (restingSet L₀) (movingSet F L₁) A e x z
      (plainSections O f ∩ {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))
include h hp hp' hT hJ

/-- The number of conditions that cut out a disc is the difference of the degrees. -/
theorem sub_eq {k : ℕ} {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z}
    (hu : u ∈ plainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hk : IsCutOutWithIndex A φ u k) : deg x - deg z = k := by
  obtain ⟨n, hn, hr⟩ := h.exists_index ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hu.2).1 hu.1
  rw [← hn, hr.eq_of_isCutOutWithIndex hp hp' hT hJ hu.2 hk]

/-- The discs that the time isolates lower the degree by one. -/
theorem sub_eq_one {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z}
    (hu : u ∈ plainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hs : cutSign o A φ (fun u => ![bigonTime u]) u ≠ 0) : deg x - deg z = 1 :=
  h.sub_eq hp hp' hT hJ hu (hasCutSign_cutSign hs).2.choose_spec.2.isCutOutWithIndex

/-- There are no turns to count if the degrees do not differ by one. -/
theorem turnCount_eq_zero (hxz : deg x - deg z ≠ 1) : turnCount o A (fun u => ![bigonTime u])
    (plainSections O f) E s₀ s₁ τ b b' x z = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => finsum_mem_eq_zero_of_forall_eq_zero fun _ hw =>
    mul_eq_zero_of_left (by_contra fun hs => hxz (h.sub_eq_one hp hp' hT hJ hw hs)) _

/-- There are no zeros to count if the degrees do not differ by two. -/
theorem hitCount_eq_zero (I : Set ℂ) (hxz : deg x - deg z ≠ 2) :
    hitCount o A (fun u => ![bigonTime u]) (plainSections O f) E I x z = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero
    fun w hw => finsum_mem_eq_zero_of_forall_eq_zero fun a ha => ?_
  rw [hitSign, if_neg fun h5 => ?_, if_neg fun h5 => ?_]
  all_goals exact hxz (h.sub_eq hp hp' hT hJ hw h5.choose_spec.2.isCutOutWithIndex)

include hA hf hO hL he hc

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The limits of the discs over the bigon without pole. -/
theorem hasLimits : HasLimits (restingSet L₀) (movingSet F L₁) A e deg 1 (plainSections O f)
    (plainSections O f)
      {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)} := by
  refine hasLimits_plainSections (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hJ.1
    he.isInducing hL hc (fun y y' v hv hvP => ?_) fun y y' v hv hb hv0 hvn =>
      (h.exists_index_corner hv hb hv0 hvn).1
  obtain ⟨n, hn, hr⟩ := h.exists_index hv hvP
  obtain ⟨g, hg, -, hg'⟩ := hvP.1.exists_isRegularAt hp hp' hT hJ hv hr
  have := hg'.le_index hp hp' hT hJ hv hg hr
  omega

include hα hβ hF

/-- The discs over the bigon without pole that the time isolates are finitely many. -/
theorem finite_signedDiscs :
    Finite (SignedDiscs o A (fun u => ![bigonTime u]) (plainSections O f) x z) := by
  refine (h.hasLimits hA hf hO hL hp hp' hT hJ he hc).finite_signedDiscs hJ one_pos he hT
    (fun _ _ => h.sub_eq_one hp hp' hT hJ) (fun v hv _ _ => hv) fun φ hxz w hw => ?_
  have hwd := ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hw.2).1
  obtain ⟨n, hn, hr⟩ := h.exists_index hwd hw.1
  obtain rfl : n = 1 := by omega
  obtain ⟨g, hg, hgv, hg'⟩ := hw.1.1.exists_isRegularAt hp hp' hT hJ hwd hr
  exact (hA.isCutOut_plainSections hf hO hL φ).eventually_eq hp hp' hα hβ hT hJ hF hw hr
    ⟨hg, .of_forall fun v => (hgv v).symm⟩ hg'

include h𝒥 hE h0 hs h1

/-- **The sum formula for the turns.**  Let `R` be the signed numbers of the turns of `E` on the
segment along the isolated discs over the bigon without pole, and `d` those of the rigid discs.
Then `d R + R d` is minus the signed number of the zeros of `E` on the segment along such discs of
index two. -/
theorem sum_signedCount_mul_add [SecondCountableTopology X]
    [Fintype ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hor : ∀ x y, Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x y))
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :
    ∑ y, o.signedCount A x y (fun _ => deg x - deg y = 1) *
        turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ b b' y z +
      ∑ y, turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ b b' x y *
        o.signedCount A y z (fun _ => deg y - deg z = 1) =
      -hitCount o A (fun u => ![bigonTime u]) (plainSections O f) E (Icc s₀ s₁ ×ℂ {τ}) x z := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  by_cases hxz : deg x - deg z = 2
  swap
  · have h3 : ∀ {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}, ¬deg x - deg y = 1 →
        o.signedCount A x y (fun _ => deg x - deg y = 1) = 0 := fun hxy =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg hxy
    rw [Finset.sum_eq_zero fun y _ => ?_, Finset.sum_eq_zero fun y _ => ?_,
      h.hitCount_eq_zero hp hp' hT hJ _ hxz, add_zero, neg_zero]
    · by_cases hxy : deg x - deg y = 1
      · exact mul_eq_zero_of_right _ (h3 (by omega))
      · exact mul_eq_zero_of_left (h.turnCount_eq_zero hp hp' hT hJ hxy) _
    · by_cases hxy : deg x - deg y = 1
      · exact mul_eq_zero_of_right _ (h.turnCount_eq_zero hp hp' hT hJ (by omega))
      · exact mul_eq_zero_of_left (h3 hxy) _
  have hsec : ∀ χ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z,
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ χ,
        ∃ x y, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w ∧
          x.2 = corners (true, false) ∧ y.2 = corners (true, true) := fun χ w hw =>
    ⟨x, z, (hM.1 hw).1, hx, hz⟩
  have key := SymplecticKhovanov.sum_signedCount_mul_turnCount_sub (o := o) (x := x) (z := z)
    (G := fun u => ![bigonTime u]) (S := plainSections O f) (b := b) (b' := b')
    (P := fun x y _ => deg x - deg y = 1) (τ := τ) hp hp' hα hβ hT hJ hF he h𝒥
    (fun x y φ h1 h2 => by simp [h2] at h1) (fun w hw => hw.1.exists_ne) hor
    (fun x z => h.finite_signedDiscs hA hf hO hL hp hp' hα hβ hT hJ hF he hc)
    (hA.isCutOut_plainSections hf hO hL) ?_ ?_ ?_ ?_ hE h0 hs h1 ?_ ?_
  · rw [← key]
    ring
  · intro χ w hw
    obtain ⟨n, hn, hr⟩ := h.exists_index (hM.1 hw.2).1 hw.1
    obtain rfl : n = 1 + 1 := by omega
    obtain ⟨g, hg, hgv, hg'⟩ := hw.1.1.exists_isRegularAt hp hp' hT hJ (hM.1 hw.2).1 hr
    exact ⟨hr, g, ⟨hg, .of_forall fun v => (hgv v).symm⟩, hg'⟩
  · intro y φ ψ u v huv
    obtain ⟨g, h2, h3, h4, -⟩ := hA.exists_isGermBefore_bigonTime hf hO hL he hp hp' hT hJ
      huv.mem_left.1 (hM.1 huv.mem_left.2).1 huv.regular_left
        (h.notMem_zeros (hM.1 huv.mem_right).1 huv.prop huv.regular_right) (hsec _)
    exact ⟨g, h2 _, h3, h4⟩
  · intro y φ ψ u v huv
    obtain ⟨g, h2, h3, -, h4⟩ := hA.exists_isGermBefore_bigonTime hf hO hL he hp hp' hT hJ
      huv.mem_right.1 (hM.1 huv.mem_right.2).1 huv.regular_right
        (h.notMem_zeros (hM.1 huv.mem_left).1 huv.prop huv.regular_left) (hsec _)
    exact ⟨g, h2 _, h3, h4⟩
  · intro χ w
    obtain ⟨j, hj, ⟨w', hw', hlim⟩ | h2⟩ := (h.hasLimits hA hf hO hL hp hp' hT hJ he
      hc).exists_subseq hJ one_pos he hT (k := 1) (p := p) (R := fun x y _ => deg x - deg y = 1)
        (fun y y' v hv hvd hyy => by
          obtain ⟨n, hn, hr⟩ := h.exists_index hvd hv
          obtain rfl : n = 1 := by omega
          exact ⟨hv, hr⟩) (fun y y' v hv hvQ hvn hyy => by
          obtain ⟨-, n, hn, hr⟩ := h.exists_index_corner hv hvQ.1 hvQ.2 hvn
          obtain rfl : n = 1 := by omega
          exact ⟨hr, hyy⟩) (by omega) w
    · exact ⟨j, hj, .inl ⟨⟨w', hw'⟩, tendsto_subtype_rng.2 hlim⟩⟩
    · exact ⟨j, hj, .inr h2⟩
  · intro χ w hw
    have h2 := h.re_pos (hM.1 hw.2).1 hw.1 hxz.le
    exact ⟨h2.1, h2.2, h.exists_hasHitSign hxz w hw⟩
  · intro x y t
    have h2 := h.sub_eq_one hp hp' hT hJ t.2.1 t.2.2
    have h3 := (hM.1 t.2.1.2).1
    have h4 := h.re_pos h3 t.2.1.1 (by omega)
    exact ⟨h4.1, h4.2, h.ne_zero h3 t.2.1.1 h2⟩

end HasRegularTurns

end Suspension

end SeidelSmith
