/-
The turns of a function along the discs over the bigon without pole and with a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DotSum
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LoneDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurnFormula

/-!
# The sum formula for turns over the bigon with a dot

The discs over translates of the bigon without pole, but with a dot, are curves between points whose
degrees differ by three.  A function turns about the origin along the segment that lies over a fixed
part of the bigon.  At one time the segment passes the centre of the disc, and there the dot is a
zero of the function.  The signed numbers of these turns along isolated discs, less a step at this
time, are a homotopy between two products: of the dot with the turns along the discs over the bigon
itself, and with these turns less one.  The other zeros of the function are what is left.

## Main definitions

* `SeidelSmith.movedPlainSections O f`: the discs over translates of the bigon without pole.
* `SeidelSmith.HasRegularDotTurns`: those with a dot are regular, and so are the zeros.

## Main results

* `SeidelSmith.HasRegularDotTurns.sum_signedCount_mul_sub`: **the formula**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

section Moved

variable {X : Type*} [TopologicalSpace X] {O : Set X} {f : X → ℂ}

/-- The discs over translates of the bigon without pole. -/
abbrev movedPlainSections (O : Set X) (f : X → ℂ) : Set C(closedBall (0 : ℂ) 1, X × PlanePair) :=
  {u | (∃ θ, IsOverBigon θ u) ∧ ∀ z, ¬((u z).1 ∈ O ∧ f (u z).1 = 0)}

theorem translate_mem_movedPlainSections_iff (t : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) :
    translate t u ∈ movedPlainSections O f ↔ u ∈ movedPlainSections O f := by
  have key : ∀ {t} {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}, u ∈ movedPlainSections O f →
      translate t u ∈ movedPlainSections O f := fun {t u} ⟨⟨θ, hθ⟩, h⟩ =>
    ⟨⟨θ + t, hθ.translate t⟩, fun z => h _⟩
  exact ⟨fun h => translate_neg_translate t u ▸ key h, key⟩

/-- The discs over the bigon itself are those with the time zero. -/
theorem setOf_movedPlainSections :
    {u ∈ movedPlainSections O f | bigonTime u = 0} = plainSections O f := by
  ext u
  constructor
  · rintro ⟨⟨⟨θ, hθ⟩, h⟩, h0⟩
    obtain rfl := hθ.bigonTime_eq.symm.trans h0
    exact ⟨hθ, h⟩
  · exact fun h => ⟨⟨⟨0, h.1⟩, h.2⟩, h.1.bigonTime_eq⟩

/-- A translate of such a disc lies over the bigon itself. -/
theorem translate_mem_plainSections {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hu : u ∈ movedPlainSections O f) : translate (-bigonTime u) u ∈ plainSections O f := by
  obtain ⟨⟨θ, hθ⟩, h⟩ := hu
  have h1 := hθ.translate (-bigonTime u)
  rw [hθ.bigonTime_eq, add_neg_cancel] at h1
  exact ⟨hθ.bigonTime_eq ▸ h1, fun z => h _⟩

end Moved

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}

/-- **The limits of the discs without pole and with a dot.** -/
theorem hasLimits_dottedPlainSections {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    {Tα Tβ : Set (X × PlanePair)} {deg : X × PlanePair → ℤ} {m : ℤ}
    (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A) (he : Topology.IsInducing e)
    (hT : ∀ p ∈ Tα ∪ Tβ, ¬(p.1 ∈ O ∧ f p.1 = 0))
    (hH : ∀ q ∈ closure (H.fibre c), ¬(q.1 ∈ O ∧ f q.1 = 0) → q ∈ H.fibre c)
    (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
      (movedPlainSections O f ∩ {u | IsDiscBetween Tα Tβ A x z u}))
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v → v ∈ H.discs c →
      v ∈ movedPlainSections O f ∪ cornerDiscs O f → deg y' + m ≤ deg y)
    (hlt : ∀ y y' v, IsDiscBetween Tα Tβ A y y' v →
      v ∈ movedPlainSections O f ∪ cornerDiscs O f → (∃ z z', v z ≠ v z') → deg y' < deg y) :
    HasLimits Tα Tβ A e deg m (H.discs c ∩ movedPlainSections O f)
      (H.discs c ∩ (movedPlainSections O f ∪ cornerDiscs O f))
      (movedPlainSections O f ∪ cornerDiscs O f) := by
  have key : ∀ {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)} {v x z y y'},
      (∀ n, u n ∈ movedPlainSections O f ∩ {u | IsDiscBetween Tα Tβ A x z u}) →
        IsDiscBetween Tα Tβ A y y' v → TendstoOnParts e u v →
          v ∈ movedPlainSections O f ∪ cornerDiscs O f := by
    intro u v x z y y' hu hv h
    have h0 := h.forall_notMem_zeros he hf hA (fun n => (hu n).2.isHolomorphicDisk) hv hT
      fun c hc => by
        filter_upwards [((Complex.continuous_re.tendsto c).eventually
          (Icc_mem_nhds hc.1 hc.2)).prod_inr atTop] with p hp
        have h1 := (hu p.1).1.2 (StripPath.stripPoint (p.2.im, ⟨p.2.re, hp⟩))
        rwa [show u p.1 _ = _ from StripPath.stripArc_eq_stripForm (u p.1) p.2.im ⟨p.2.re, hp⟩]
          at h1
    choose θ hθ using fun n => (hu n).1.1
    by_cases hb : Tendsto (fun n => |θ n|) atTop atTop
    · exact .inr ⟨IsOverBigon.eq_corners hθ h he hb, h0⟩
    · obtain ⟨R, hR⟩ : ∃ R : ℝ, ∃ᶠ n in atTop, θ n ∈ closedBall (0 : ℝ) R := by
        simp only [Filter.tendsto_atTop, not_forall, not_eventually, not_le] at hb
        exact hb.imp fun R hR => hR.mono fun n hn => mem_closedBall_zero_iff.2 hn.le
      obtain ⟨θ₀, -, k, hk, hlim⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hR
      exact .inl ⟨⟨θ₀, IsOverBigon.of_tendstoOnParts (fun n => hθ (k n)) (h.comp hk.tendsto_atTop)
        he hlim⟩, h0⟩
  refine ⟨fun x hx z hz u hu => hc x hx z hz u fun n => ⟨(hu n).1.2, (hu n).2⟩,
    fun {x z y y' v u} hu hv h => ?_, fun {y y' v} hv h => hdeg y y' v hv h.1 h.2,
    fun {x z y y' v u t} hu _ hv h => key (fun n =>
      ⟨(translate_mem_movedPlainSections_iff _ _).2 (hu n).1.2, (hu n).2.translate hA _⟩) hv h,
    fun {y y' v} hv h => hlt y y' v hv h⟩
  have h1 := key (fun n => ⟨(hu n).1.2, (hu n).2⟩) hv h
  have h2 : Tendsto (fun n : ℕ => (n, PointCondition.centre)) atTop
      (atTop ×ˢ 𝓝[HeegaardFloer.strip] PointCondition.centre) := tendsto_id.prodMk
    (tendsto_const_pure.mono_right (pure_le_nhdsWithin PointCondition.centre_mem_strip))
  refine ⟨hH _ (isClosed_closure.mem_of_tendsto ((h.tendsto he PointCondition.centre_mem_strip).comp
    h2) (.of_forall fun n => subset_closure (hu n).1.1)) ?_, h1⟩
  have h3 := h1.elim And.right And.right
    (StripPath.stripPoint (PointCondition.centre.2, ⟨_, PointCondition.centre_mem_strip.1⟩))
  rwa [show v _ = _ from StripPath.stripArc_eq_stripForm v _ _] at h3

/-- The discs over translates of the bigon without pole and with a dot are regular for the degrees
`deg`, and so are those over a corner.  The function `E` has regular zeros on the segment from `s₀`
to `s₁` over the time `τ` of the bigon, and there the dot is a zero.  If the degree falls by at most
three, then `E` maps the ends of the segment to the half planes about `b` and `b'`. -/
structure HasRegularDotTurns (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
    {Tα Tβ : Set (X × PlanePair)} (o : CoherentOrientation 𝒥 Tα Tβ)
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (deg : X × PlanePair → ℤ)
    (O : Set X) (f : X → ℂ) (E : X × PlanePair → ℂ) (s₀ s₁ τ : ℝ) (b b' : ℂ)
    (H : PointCondition (d + (1 + 1)) (X × PlanePair)) (c : ℂ) : Prop where
  mem_fibre : ∀ q ∈ closure (H.fibre c), ¬(q.1 ∈ O ∧ f q.1 = 0) → q ∈ H.fibre c
  surjective_form : ∀ q ∈ H.fibre c, Function.Surjective (H.form q)
  isRegularAt : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w →
    w ∈ H.discs c ∩ (movedPlainSections O f ∪ cornerDiscs O f) →
      (∃ n : ℕ, (n : ℤ) = deg x - deg y ∧ IsRegularOfIndex p Tα Tβ A x y w n) ∧
        H.IsRegularAt p Tα Tβ A x y w
  re_pos : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → w ∈ H.discs c ∩ movedPlainSections O f →
    deg x - deg y ≤ 3 →
      0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₀, τ - bigonTime w⟩ / b).re ∧
        0 < (SymplecticKhovanov.planeForm E (stripForm w) ⟨s₁, τ - bigonTime w⟩ / b').re
  ne_zero : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → w ∈ H.discs c ∩ movedPlainSections O f →
    deg x - deg y = 2 → ∀ a ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w},
      SymplecticKhovanov.planeForm E (stripForm w) a ≠ 0
  exists_hasMovingHitSign : ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X × PlanePair) y},
    deg x - deg y = 3 → ∀ w ∈ H.discs c ∩ movedPlainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) y φ,
        ∀ a ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w}, SymplecticKhovanov.planeForm E (stripForm w) a = 0 →
          deriv (SymplecticKhovanov.planeForm E (stripForm w)) a ≠ 0 ∧
            ∃ ε ≠ 0, HasMovingHitSign o A φ H.conditions bigonTime E a w ε
  eq_zero : ∀ q ∈ H.fibre c, q.2 = (rightCorner, stripForm planeBigon (1 / 2, τ)) →
    E q = 0 ∧ ∀ v, H.form q v = 0 → derivAt E q v = 0

section Suspension

variable {O' : Set (X × PlanePair)} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X}
  {L₀ L₁ : Set X} (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
  (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))

section CutOut

variable {u v : C(closedBall (0 : ℂ) 1, X × PlanePair)}

include hA hL in
/-- Between the corners of the bigon the discs over it without pole have no pole on the strip. -/
theorem IsSuspension.mem_movedPlainSections_iff {x y : X × PlanePair}
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u) (hx : x.2 = corners (true, false))
    (hy : y.2 = corners (true, true)) : u ∈ movedPlainSections O f ↔
      ∀ q ∈ HeegaardFloer.strip, ¬((stripForm u q).1 ∈ O ∧ f (stripForm u q).1 = 0) := by
  have hval : ∀ t q, u (StripPath.stripPoint (t, q)) = stripForm u (q, t) := fun t q =>
    StripPath.stripArc_eq_stripForm u t q
  refine ⟨fun h q hq => hval q.2 ⟨q.1, hq.1⟩ ▸ h.2 _, fun h =>
    ⟨⟨_, hA.isOverBigon hu hx hy⟩, fun z => ?_⟩⟩
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, q⟩, rfl⟩
  · exact (hu.notMem_ends hL).1
  · exact (hu.notMem_ends hL).2
  · exact hval t q ▸ h _ ⟨q.2, mem_univ _⟩

include hA hf hO

/-- Near a disc without pole and with a dot, on bounded parts of the strip, the discs without pole
are those with a dot. -/
theorem IsSuspension.eventually_iff_conditions_eq (hu : u ∈ H.discs c ∩ movedPlainSections O f)
    {l : Filter C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hl : IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} u l) :
    ∀ᶠ w in l, w ∈ H.discs c ∩ {w | ∀ q ∈ HeegaardFloer.strip,
      ¬((stripForm w q).1 ∈ O ∧ f (stripForm w q).1 = 0)} ↔ H.conditions w = H.conditions u := by
  filter_upwards [hl.eventually_forall_mem_of_mem (IsSheared.isPoleFunction hA
    (fun ζ => hf (bend ζ)) hO).isClosed isOpen_empty fun q hq h =>
      hu.2.2 (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) (by
        rwa [show u _ = _ from StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1⟩]),
    PointCondition.eventually_mem_discs_iff hu.1 hl] with w hw h1
  exact (and_iff_left hw).trans h1

include hL

/-- **The discs without pole and with a dot are cut out** by the dot. -/
theorem IsSuspension.isCutOut_dottedPlainSections {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    (hH : ∀ q ∈ H.fibre c, Function.Surjective (H.form q))
    (φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z) :
    IsCutOut A φ H.conditions (H.discs c ∩ movedPlainSections O f ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) := by
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hA.isAlmostComplexPath x.2 z.2 (φ := φ)
  have hnear : ∀ {w}, w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀)
      (movingSet F L₁) (x : X × PlanePair) z φ → IsNearOff _ w (𝓝 w) := fun {w} hw =>
    isNearOff_nhds (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO).isClosed
      ((hM.1 hw).1.notMem_ends hL).1 ((hM.1 hw).1.notMem_ends hL).2
  refine ⟨inter_subset_right, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨hx, hz⟩ := hw.1.2.1.choose_spec.eq_corners_of_isWhitneyDisk
      (hM.1 hw.2).1.isWhitneyDisk
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.eventually_iff_conditions_eq hf hO hw.1
      (hnear hw.2)), self_mem_nhdsWithin] with u hu huM
    rw [mem_inter_iff, and_iff_left huM, mem_inter_iff, hA.mem_movedPlainSections_iff hL
      (hM.1 huM).1 hx hz]
    exact hu
  · exact ⟨H.mean, (PointCondition.isGermOff_mean hw.1.1 (hH _ hw.1.1) _).isGermAt (hnear hw.2)
      fun u hu => (hM.1 hu).1.isHolomorphicDisk⟩

/-- Near a disc without pole and with a dot and a disc without pole that follows or precedes it the
discs of this kind are a level of the dot. -/
theorem IsSuspension.isGermBefore_mean {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    (he : Topology.IsEmbedding e) (hH : ∀ q ∈ H.fibre c, Function.Surjective (H.form q))
    {x y : X × PlanePair} (hu : u ∈ H.discs c ∩ movedPlainSections O f)
    (hud : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) {M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hM : ∀ w ∈ M, ∃ x y, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w ∧
      x.2 = corners (true, false) ∧ y.2 = corners (true, true)) :
    H.mean.IsGermBefore e M H.conditions (H.discs c ∩ movedPlainSections O f) u v ∧
      H.mean.IsGermAfter e M H.conditions (H.discs c ∩ movedPlainSections O f) v u := by
  have hoff := PointCondition.isGermOff_mean (J := A) hu.1 (hH _ hu.1)
    {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0}
  have hD := (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO).isClosed
  obtain ⟨hb, ht⟩ := hud.notMem_ends hL
  have hlev := fun l hl => (hA.eventually_iff_conditions_eq hf hO (l := l) hu hl).mono fun w hw
    (_ : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w) => hw
  have hMA : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w := fun w hw =>
    (hM w hw).elim fun x h => h.elim fun y h => h.1.isHolomorphicDisk
  have hiff : ∀ w ∈ M, w ∈ H.discs c ∩ {w | ∀ q ∈ HeegaardFloer.strip,
      ¬((stripForm w q).1 ∈ O ∧ f (stripForm w q).1 = 0)} ↔
        w ∈ H.discs c ∩ movedPlainSections O f := fun w hw => by
    obtain ⟨x, y, h, hx, hy⟩ := hM w hw
    exact and_congr_right fun _ => (hA.mem_movedPlainSections_iff hL h hx hy).symm
  exact ⟨(hoff.isGermBefore hlev he hD hb ht hv hMA).congr hiff,
    (hoff.isGermAfter hlev he hD hb ht hv hMA).congr hiff⟩

/-- Near two consecutive discs without pole the discs over translates of the bigon have no pole. -/
theorem IsSuspension.isGermBefore_none {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    (he : Topology.IsEmbedding e) (hu : ∀ z, ¬((u z).1 ∈ O ∧ f (u z).1 = 0))
    (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) {M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hM : ∀ w ∈ M, ∃ x y, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w ∧
      x.2 = corners (true, false) ∧ y.2 = corners (true, true)) :
    (MeanCondition.none (d + (1 + 1)) (X × PlanePair)).IsGermBefore e M (fun _ => ![])
        (movedPlainSections O f) u v ∧
      (MeanCondition.none (d + (1 + 1)) (X × PlanePair)).IsGermAfter e M (fun _ => ![])
        (movedPlainSections O f) v u := by
  have hoff : (MeanCondition.none (d + (1 + 1)) (X × PlanePair)).IsGermOff A
      {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} (fun _ => ![]) u :=
    ⟨fun q hq => hq.elim, fun _ _ => .of_forall fun _ _ => Subsingleton.elim _ _⟩
  have hD := (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO).isClosed
  have hlev : ∀ l, IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} u l → ∀ᶠ w in l,
      IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w →
        (w ∈ {w | ∀ q ∈ HeegaardFloer.strip, ¬((stripForm w q).1 ∈ O ∧ f (stripForm w q).1 = 0)} ↔
          (![] : Fin 0 → ℝ) = ![]) := fun l hl => by
    filter_upwards [hl.eventually_forall_mem_of_mem hD isOpen_empty fun q hq h =>
      hu (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) (by
        rwa [show u _ = _ from StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1⟩])] with w hw _
    exact iff_of_true hw rfl
  have hMA : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w := fun w hw =>
    (hM w hw).elim fun x h => h.elim fun y h => h.1.isHolomorphicDisk
  have hiff : ∀ w ∈ M, w ∈ {w : C(closedBall (0 : ℂ) 1, X × PlanePair) |
      ∀ q ∈ HeegaardFloer.strip, ¬((stripForm w q).1 ∈ O ∧ f (stripForm w q).1 = 0)} ↔
        w ∈ movedPlainSections O f := fun w hw => by
    obtain ⟨x, y, h, hx, hy⟩ := hM w hw
    exact (hA.mem_movedPlainSections_iff hL h hx hy).symm
  exact ⟨(hoff.isGermBefore hlev he hD (hu _) (hu _) hv hMA).congr hiff,
    (hoff.isGermAfter hlev he hD (hu _) (hu _) hv hMA).congr hiff⟩

end CutOut

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} {W : Type*} [MetricSpace W]
  {e : X × PlanePair → W} {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
  {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
  (h : HasRegularTurns p o A deg O f E s₀ s₁ τ b b')
  (hD : HasRegularDotTurns p o A deg O f E s₀ s₁ τ b b' H c) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
  (he : Topology.IsEmbedding e)
  (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
  (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (h0' : s₀ < 1 / 2)
  (h1' : 1 / 2 < s₁) (h1 : s₁ < 1)
  (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
    HasChains (restingSet L₀) (movingSet F L₁) A e x z
      (movedPlainSections O f ∩ {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))

include h hp hp' hT hJ in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
theorem HasRegularTurns.lt_of_mem {y y' v}
    (hv : IsDiscBetween (restingSet L₀) (movingSet F L₁) A y y' v)
    (hvP : v ∈ movedPlainSections O f ∪ cornerDiscs O f) (hn : ∃ z z', v z ≠ v z') :
    deg y' < deg y := by
  rcases hvP with hvP | hvP
  · have ht := translate_mem_plainSections hvP
    have hvt := hv.translate hJ.1 (-bigonTime v)
    obtain ⟨n, hn, hr⟩ := h.exists_index hvt ht
    obtain ⟨g, hg, -, hg'⟩ := ht.1.exists_isRegularAt hp hp' hT hJ hvt hr
    have := hg'.le_index hp hp' hT hJ hvt hg hr
    omega
  · exact (h.exists_index_corner hv hvP.1 hvP.2 hn).1

namespace HasRegularDotTurns

include hD

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- Near a disc with a dot the two conditions on the centre are a mean. -/
theorem isGermAt_mean (M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)) {w} (hw : w ∈ H.discs c) :
    H.mean.IsGermAt M H.conditions w :=
  ⟨PointCondition.isDefinedAt_mean.2 ⟨hw.1, hD.surjective_form _ hw⟩,
    .of_forall fun _ => PointCondition.value_mean.symm⟩

include hp hp' hT hJ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A dot lowers the degree by two. -/
theorem add_two_le {y y' v} (hv : IsDiscBetween (restingSet L₀) (movingSet F L₁) A y y' v)
    (hvH : v ∈ H.discs c) (hvP : v ∈ movedPlainSections O f ∪ cornerDiscs O f) :
    deg y' + 2 ≤ deg y := by
  obtain ⟨⟨n, hn, hr⟩, hg⟩ := hD.isRegularAt hv ⟨hvH, hvP⟩
  have := (hg.mean hvH.1).le_index hp hp' hT hJ hv (PointCondition.isDefinedAt_mean.2
    ⟨hvH.1, hD.surjective_form _ hvH⟩) hr
  omega

/-- The discs that the dot isolates lower the degree by two. -/
theorem sub_eq {k : ℕ} {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin k → ℝ}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} {u}
    (hu : u ∈ H.discs c ∩ (movedPlainSections O f ∪ cornerDiscs O f) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hs : cutSign o A φ G u ≠ 0) : deg x - deg z = k := by
  obtain ⟨n, hn, hr⟩ := (hD.isRegularAt ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hu.2).1 hu.1).1
  rw [← hn, hr.eq_of_cutSign_ne_zero hp hp' hT hJ hu.2 hs]

/-- There are no discs with a dot to count if the degrees do not differ by two. -/
theorem weightedCount_eq_zero {S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hS : S ⊆ movedPlainSections O f ∪ cornerDiscs O f)
    (n : C(closedBall (0 : ℂ) 1, X × PlanePair) → ℤ) (hxz : deg x - deg z ≠ 2) :
    weightedCount o A H.conditions (H.discs c ∩ S) n x z = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => finsum_mem_eq_zero_of_forall_eq_zero fun _ hw =>
    mul_eq_zero_of_left (by_contra fun hs => hxz
      (hD.sub_eq hp hp' hT hJ ⟨⟨hw.1.1, hS hw.1.2⟩, hw.2⟩ hs)) _

/-- There are no zeros to count if the degrees do not differ by three. -/
theorem movingHitCount_eq_zero (I : Set ℂ) (hxz : deg x - deg z ≠ 3) :
    movingHitCount o A H.conditions bigonTime (H.discs c ∩ movedPlainSections O f) E I x z = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero
    fun w hw => finsum_mem_eq_zero_of_forall_eq_zero fun a ha => by_contra fun hs => hxz ?_
  obtain ⟨n, hn, hr⟩ := (hD.isRegularAt ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hw.2).1
    ⟨hw.1.1, .inl hw.1.2⟩).1
  obtain ⟨ε, g, g', -, -, h2⟩ : ∃ ε, HasMovingHitSign o A φ H.conditions bigonTime E a w ε := by
    by_contra! h2
    rw [movingHitSign, if_neg (h2 _), if_neg (h2 _)] at hs
    exact hs rfl
  rw [← hn, hr.eq_of_isCutOutWithIndex hp hp' hT hJ hw.2 h2.isCutOutWithIndex]
  rfl

include h hA hf hO hL he hc

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The limits of the discs without pole and with a dot. -/
theorem hasLimits : HasLimits (restingSet L₀) (movingSet F L₁) A e deg 2
    (H.discs c ∩ movedPlainSections O f)
    (H.discs c ∩ (movedPlainSections O f ∪ cornerDiscs O f))
    (movedPlainSections O f ∪ cornerDiscs O f) :=
  hasLimits_dottedPlainSections (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hJ.1
    he.isInducing hL hD.mem_fibre hc (fun _ _ _ hv => hD.add_two_le hp hp' hT hJ hv)
      fun _ _ _ hv => h.lt_of_mem hp hp' hT hJ hv

include hα hβ hF

/-- The discs without pole that the dot isolates are finitely many. -/
theorem finite_signedDiscs :
    Finite (SignedDiscs o A H.conditions (H.discs c ∩ movedPlainSections O f) x z) := by
  by_cases hxz : x.1.2 = corners (true, false) ∧ z.1.2 = corners (true, true)
  swap
  · have : IsEmpty (SignedDiscs o A H.conditions (H.discs c ∩ movedPlainSections O f) x z) :=
      ⟨fun t => hxz (t.2.1.1.2.1.choose_spec.eq_corners_of_isWhitneyDisk t.2.1.2.2.1)⟩
    infer_instance
  obtain ⟨hx, hz⟩ := hxz
  refine (hD.hasLimits hA hf hO hL h hp hp' hT hJ he hc).finite_signedDiscs hJ two_pos he hT
    (fun φ w hw hs => hD.sub_eq hp hp' hT hJ ⟨⟨hw.1.1, .inl hw.1.2⟩, hw.2⟩ hs)
      (fun v hv _ hvd => ⟨hv.1, hv.2.resolve_right fun h2 => corners_ne
        (hx.symm.trans ((snd_eq_of_mem_cornerDiscs hvd.isWhitneyDisk h2).trans hz))⟩)
          fun φ hxz w hw => ?_
  have hwd := ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hw.2).1
  obtain ⟨⟨n, hn, hr⟩, hg⟩ := hD.isRegularAt hwd ⟨hw.1.1, .inl hw.1.2⟩
  obtain rfl : n = 2 := by omega
  exact (hA.isCutOut_dottedPlainSections hf hO hL hD.surjective_form φ).eventually_eq hp hp' hα hβ
    hT hJ hF hw hr (hD.isGermAt_mean _ hw.1.1) (hg.mean hw.1.1.1)

include h𝒥 hE h0 h0' h1' h1

/-- **The sum formula for turns with a dot.**  Let `φ` and `t` be the signed numbers of the discs
over the bigon itself without pole, and of the turns of `E` along them.  Let `t'` be that of the
turns along the discs over translates of the bigon with a dot, less the step.  Let `d` be those of
the rigid discs and `D` those of the discs over the corners with a dot.  Then
`d t' - t' d - D t + (t - φ) D` is the signed number of the zeros of `E` on the segment, other than
the dot, along the discs with a dot whose index is three. -/
theorem sum_signedCount_mul_sub [SecondCountableTopology X]
    [Fintype ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hor : ∀ x y, Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x y))
    (hdot : ∀ x y, Finite (SignedDiscs o A H.conditions (H.discs c ∩ cornerDiscs O f) x y))
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :
    ∑ y, o.signedCount A x y (fun _ => deg x - deg y = 1) * weightedCount o A H.conditions
          (H.discs c ∩ movedPlainSections O f) (movingTurns E bigonTime s₀ s₁ τ b b') y z -
        ∑ y, weightedCount o A H.conditions (H.discs c ∩ movedPlainSections O f)
          (movingTurns E bigonTime s₀ s₁ τ b b') x y *
            o.signedCount A y z (fun _ => deg y - deg z = 1) -
        ∑ y, cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) x y *
          turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ b b' y z +
      ∑ y, (turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ b b' x y -
          cutCount o A (fun u => ![bigonTime u]) (plainSections O f) x y) *
        cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) y z =
      movingHitCount o A H.conditions bigonTime (H.discs c ∩ movedPlainSections O f) E
        (Icc s₀ s₁ ×ℂ {τ}) x z := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  by_cases hxz : deg x - deg z = 3
  swap
  · have h2 : ∀ {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}, ¬deg x - deg y = 1 →
        o.signedCount A x y (fun _ => deg x - deg y = 1) = 0 := fun hxy =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg hxy
    have h3 := fun {x y} => hD.weightedCount_eq_zero hp hp' hT hJ subset_union_left
      (movingTurns E bigonTime s₀ s₁ τ b b') (x := x) (z := y)
    have h4 : ∀ {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}, ¬deg x - deg y = 1 →
        turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ b b' x y -
          cutCount o A (fun u => ![bigonTime u]) (plainSections O f) x y = 0 := fun hxy => by
      rw [h.turnCount_eq_zero hp hp' hT hJ hxy, zero_sub, neg_eq_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero
        fun w hw => by_contra fun hs => hxy (h.sub_eq_one hp hp' hT hJ hw hs)
    have h5 : ∀ {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}, ¬deg x - deg y = 2 →
        cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) x y = 0 := fun hxy =>
      cutCount_eq_weightedCount.trans (hD.weightedCount_eq_zero hp hp' hT hJ subset_union_right _
        hxy)
    rw [Finset.sum_eq_zero fun y _ => ?_, Finset.sum_eq_zero fun y _ => ?_,
      Finset.sum_eq_zero fun y _ => ?_, Finset.sum_eq_zero fun y _ => ?_,
      hD.movingHitCount_eq_zero hp hp' hT hJ _ hxz]
    · rfl
    · by_cases hxy : deg x - deg y = 1
      exacts [mul_eq_zero_of_right _ (h5 (by omega)), mul_eq_zero_of_left (h4 hxy) _]
    · by_cases hxy : deg x - deg y = 2
      exacts [mul_eq_zero_of_right _ (h.turnCount_eq_zero hp hp' hT hJ (by omega)),
        mul_eq_zero_of_left (h5 hxy) _]
    · by_cases hxy : deg x - deg y = 2
      exacts [mul_eq_zero_of_right _ (h2 (by omega)), mul_eq_zero_of_left (h3 hxy) _]
    · by_cases hxy : deg x - deg y = 1
      exacts [mul_eq_zero_of_right _ (h3 (by omega)), mul_eq_zero_of_left (h2 hxy) _]
  have hfin := fun x z => hD.finite_signedDiscs hA hf hO hL h hp hp' hα hβ hT hJ hF he hc
    (x := x) (z := z)
  have hfin₁ := fun x z => h.finite_signedDiscs hA hf hO hL hp hp' hα hβ hT hJ hF he
    (fun x hx z hz u hu => hc x hx z hz u fun n =>
      ⟨(setOf_movedPlainSections.superset (hu n).1).1, (hu n).2⟩) (x := x) (z := z)
  set S₀ := {w ∈ H.discs c ∩ cornerDiscs O f | ∃ z z', w z ≠ w z'} with hS₀
  have hcd := fun {w} (hw : w ∈ S₀) => hS₀.subset hw
  have hdot₀ : ∀ x y, Finite (SignedDiscs o A H.conditions S₀ x y) := fun x y => by
    have := hdot x y
    let ι (t : SignedDiscs o A H.conditions S₀ x y) :
        SignedDiscs o A H.conditions (H.discs c ∩ cornerDiscs O f) x y :=
      ⟨t.1, ⟨t.2.1.1.1, t.2.1.2⟩, t.2.2⟩
    exact .of_injective ι fun t t' ht => Subtype.ext (congrArg Subtype.val ht :)
  have hcentre : Complex.equivRealProdCLM (1 / 2) = PointCondition.centre := by
    ext <;> norm_num [PointCondition.centre]
  have hzero : ∀ {w}, w ∈ H.discs c ∩ movedPlainSections O f → bigonTime w = τ →
      SymplecticKhovanov.planeForm E (stripForm w) (1 / 2) = 0 ∧
        ∀ v, H.form (stripForm w PointCondition.centre) v = 0 →
          derivAt E (stripForm w PointCondition.centre) v = 0 := fun {w} hw hwτ => by
    obtain ⟨⟨θ, hθ⟩, -⟩ := hw.2
    have h2 := hD.eq_zero _ hw.1 ((hθ _ PointCondition.centre_mem_strip).trans (by
      rw [← hθ.bigonTime_eq, hwτ, PointCondition.centre, zero_add]))
    rwa [← hcentre] at h2 ⊢
  have hcount : ∀ x y, cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) x y =
      cutCount o A H.conditions S₀ x y := fun x y =>
    finsum_congr fun φ => finsum_mem_congr (subset_antisymm (fun w hw => ⟨⟨hw.1,
      (hM.1 hw.2).1.exists_ne fun h2 => by
        have := hD.add_two_le hp hp' hT hJ (hM.1 hw.2).1 hw.1.1 (.inr hw.1.2)
        rw [h2] at this
        omega⟩, hw.2⟩) fun w hw => ⟨hw.1.1, hw.2⟩) fun _ _ => rfl
  have hreg : ∀ χ, ∀ w ∈ H.discs c ∩ movedPlainSections O f ∩ moduliSpace
      𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ,
        IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w (2 + 1) ∧
          ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) 2, h.IsGermAt (moduliSpace
            𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ)
              H.conditions w ∧ h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A
                (x : X × PlanePair) z w := fun χ w hw => by
    obtain ⟨⟨n, hn, hr⟩, hg⟩ := hD.isRegularAt (hM.1 hw.2).1 ⟨hw.1.1, .inl hw.1.2⟩
    obtain rfl : n = 2 + 1 := by omega
    exact ⟨hr, H.mean, hD.isGermAt_mean _ hw.1.1, hg.mean hw.1.1.1⟩
  have hcut := fun χ => hA.isCutOut_dottedPlainSections (x := x) (z := z) hf hO hL
    hD.surjective_form χ
  have key := sum_movingTurns (x := x) (z := z) (D := H.conditions) (G := H.conditions)
    (G' := fun u => ![bigonTime u]) (S := H.discs c ∩ movedPlainSections O f) (S₀ := S₀)
    (S₁ := plainSections O f) (T := bigonTime) (P := fun x y _ => deg x - deg y = 1) (τ := τ)
    (b := b) (b' := b') (e := e) hp hp' hα hβ hT hJ hF he h𝒥 hor hfin hdot₀ hfin₁ hcut hreg
    (θ := fun q => (bigonPlace q).im) (fun w hw => ?_) (fun w hw => hw.1.bigonTime_eq)
    (fun χ w hw => ?_) (fun χ => ?_) hE h0 h0' h1' h1 (fun χ w hw => ?_) (fun χ w hw hwτ => ?_)
    (fun x y t => ?_) (fun x y t => ?_)
  · simpa only [hcount, pow_mul, neg_one_sq, one_pow, one_mul] using key
  · obtain ⟨θ, hθ⟩ : ∃ θ, IsOverBigon θ w := hw.elim (fun hw => hw.2.1) fun hw => ⟨0, hw.1⟩
    have h2 := (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
    refine ⟨fun c => ?_, Complex.continuous_im.continuousAt.comp
      ((contMDiffOn_bigonPlace (d := d)).continuousOn.continuousAt ((isOpen_bigonDomain.preimage
        (continuous_snd.comp continuous_snd)).mem_nhds h2))⟩
    rw [(hθ.bigonPlace_eq (q := (1 / 2, c)) ⟨by norm_num, trivial⟩).2, hθ.bigonTime_eq]
    simp [add_comm]
  · obtain ⟨θ, hθ⟩ := hw.1.2.1
    obtain ⟨g, -, -, hg, hgv⟩ := exists_value_eq_bigonTime (d := d)
      (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
    exact ⟨g, hg, .of_forall fun v => ((hgv v).trans (Matrix.vec_single_eq_const _)).symm⟩
  · have hMχ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
        (x : X × PlanePair) z χ, ∃ x y, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w ∧
          x.2 = corners (true, false) ∧ y.2 = corners (true, true) := fun w hw =>
      ⟨x, z, (hM.1 hw).1, hx, hz⟩
    have hdisc := fun {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}
      {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y} (w)
      (hw : w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
        (x : X × PlanePair) y φ) => (hM.1 hw).1.isHolomorphicDisk
    have hnone : ∀ M w, (MeanCondition.none (d + (1 + 1)) (X × PlanePair)).IsGermAt M
        (fun _ => ![]) w := fun _ _ =>
      ⟨fun q hq => hq.elim, .of_forall fun _ => Subsingleton.elim _ _⟩
    refine exists_isEndSystem_of_dots (S := H.discs c) hp hp' hα hβ hT hJ hF he h𝒥
      (fun x y φ h1 h2 => by simp [h2] at h1)
      (fun w hw => hw.elim (fun hw => (hcd hw).2) fun hw => hw.1.choose_spec.exists_ne) ?_
      (fun w t => translate_mem_movedPlainSections_iff t w) (fun w hw t => ?_)
      setOf_movedPlainSections hor hfin hdot₀ hfin₁ (fun x y φ w hw _ => ?_)
      (fun x y φ w hw hr => ?_) (hcut χ) (hreg χ)
      (fun y φ ψ u v hχ huv => ?_) (fun y φ ψ u v hχ huv => ?_) (fun y φ ψ u v hχ huv => ?_)
      (fun y φ ψ u v hχ huv => ?_) fun w => ?_
    · refine disjoint_left.2 fun w hw hw' => ?_
      obtain ⟨⟨b, hb⟩, -⟩ := (hcd hw).1.2
      obtain ⟨θ, hθ⟩ := hw'.1
      have h2 := (hθ.bigonPlace_eq (q := (0, 0)) ⟨by norm_num, trivial⟩).2
      have h3 := (hθ.bigonPlace_eq (q := (1, 0)) ⟨by norm_num, trivial⟩).2
      have h4 : ∀ r ∈ Icc (0 : ℝ) 1, (stripForm w (r, 0)).2 = corners (true, b) := fun r hr =>
        (congrArg Prod.snd (StripPath.stripArc_eq_stripForm w 0 ⟨r, hr⟩)).symm.trans (hb _)
      rw [bigonPlace, h4 0 (by norm_num)] at h2
      rw [bigonPlace, h4 1 (by norm_num), h2] at h3
      simp at h3
    · obtain ⟨θ, hθ⟩ := hw.1
      rw [hθ.bigonTime_eq, (hθ.translate t).bigonTime_eq]
    · exact ⟨H.mean, hD.isGermAt_mean _ (hcd hw.1).1.1,
        (hD.isRegularAt (hM.1 hw.2).1 ⟨(hcd hw.1).1.1, .inr (hcd hw.1).1.2⟩).2.mean
          (hcd hw.1).1.1.1⟩
    · obtain ⟨g, hg, hgv, hg'⟩ := hw.1.1.exists_isRegularAt hp hp' hT hJ (hM.1 hw.2).1 hr
      exact ⟨g, ⟨hg, .of_forall fun v => (hgv v).symm⟩, hg'⟩
    · exact ⟨H.mean, hD.isGermAt_mean _ huv.mem_left.1.1, (hD.isRegularAt (hM.1 huv.mem_left.2).1
        ⟨huv.mem_left.1.1, .inl huv.mem_left.1.2⟩).2.mean huv.mem_left.1.1.1,
          (hA.isGermBefore_mean hf hO hL he hD.surjective_form huv.mem_left.1
            (hM.1 huv.mem_left.2).1 (h.notMem_zeros (hM.1 huv.mem_right).1 huv.prop
              huv.regular_right) hMχ).1⟩
    · exact ⟨H.mean, hD.isGermAt_mean _ huv.mem_right.1.1, (hD.isRegularAt (hM.1 huv.mem_right.2).1
        ⟨huv.mem_right.1.1, .inl huv.mem_right.1.2⟩).2.mean huv.mem_right.1.1.1,
          (hA.isGermBefore_mean hf hO hL he hD.surjective_form huv.mem_right.1
            (hM.1 huv.mem_right.2).1 (h.notMem_zeros (hM.1 huv.mem_left).1 huv.prop
              huv.regular_left) hMχ).2⟩
    · subst hχ
      have h2 := (hcd huv.mem_left.1).1
      exact ⟨⟨H.mean, (PointCondition.isGermBefore_mean he h2.1 (hD.surjective_form _ h2.1) hdisc
        hdisc v).imp_right And.left⟩, .none _ _, hnone _ _,
          (hA.isGermBefore_none hf hO hL he huv.mem_right.1.2 h2.2.2 hMχ).2⟩
    · subst hχ
      have h2 := (hcd huv.mem_right.1).1
      exact ⟨⟨.none _ _, hnone _ _,
        (hA.isGermBefore_none hf hO hL he huv.mem_left.1.2 h2.2.2 hMχ).1⟩, H.mean,
          (PointCondition.isGermBefore_mean he h2.1 (hD.surjective_form _ h2.1) hdisc hdisc
            u).imp_right And.right⟩
    · have key := (hD.hasLimits hA hf hO hL h hp hp' hT hJ he hc).exists_subseq_of_dots hJ two_pos
        he hT (p := p) (Q := fun x y _ => deg x - deg y = 1) (side := Prod.snd) (k := 2) (l := 0)
        (S₀ := S₀) (S₁ := plainSections O f) (hx.trans_ne (corners_ne.trans_eq hz.symm))
        (fun hv hvP => ?_) (fun hv => snd_eq_of_mem_cornerDiscs hv.isWhitneyDisk)
        (fun y y' v hv hvd hyy => ?_) (fun y y' v hv hvd hyy => ?_) (fun y y' v hv hvd hyy => ?_)
        (fun y y' v hvd hv hvn hyy => ?_) hxz w
      · obtain ⟨j, hj, ⟨w', hw', hlim⟩ | h2⟩ := key
        exacts [⟨j, hj, .inl ⟨⟨w', hw'⟩, tendsto_subtype_rng.2 hlim⟩⟩, ⟨j, hj, .inr h2⟩]
      · obtain ⟨h2, h3⟩ := hvP.1.choose_spec.eq_corners_of_isWhitneyDisk hv.isWhitneyDisk
        exact ⟨h2.trans hx.symm, h3.trans hz.symm⟩
      · obtain ⟨n, hn, hr⟩ := (hD.isRegularAt hvd ⟨hv.1, .inl hv.2⟩).1
        obtain rfl : n = 2 := by omega
        exact ⟨hv, hr⟩
      · obtain ⟨n, hn, hr⟩ := (hD.isRegularAt hvd ⟨hv.1, .inr hv.2⟩).1
        obtain rfl : n = 2 := by omega
        exact ⟨hS₀.superset ⟨hv, hvd.exists_ne fun h2 => by simp [h2] at hyy⟩, hr⟩
      · have h2 := translate_mem_plainSections hv
        obtain ⟨n, hn, hr⟩ := h.exists_index (hvd.translate hJ.1 _) h2
        obtain rfl : n = 0 + 1 := by omega
        exact ⟨_, h2, hr⟩
      · obtain ⟨-, n, hn, hr⟩ := h.exists_index_corner hvd hv.1 hv.2 hvn
        obtain rfl : n = 1 := by omega
        exact ⟨hr, hyy⟩
  · have h2 := hD.re_pos (hM.1 hw.2).1 hw.1 hxz.le
    exact ⟨h2.1, h2.2, hD.exists_hasMovingHitSign hxz w hw⟩
  · obtain ⟨h2, h3⟩ := hzero hw.1 hwτ
    refine ⟨h2, H.mean, hD.isGermAt_mean _ hw.1.1, fun v hv => ?_⟩
    rw [PointCondition.slope_mean hw.1.1.1, PointCondition.parts_apply] at hv
    rw [hitHeight, hcentre, h3 _ (Complex.ext (congrFun hv 0) (congrFun hv 1)), zero_div,
      Complex.zero_im, neg_zero]
  · have h2 := hD.sub_eq hp hp' hT hJ ⟨⟨t.2.1.1.1, .inl t.2.1.1.2⟩, t.2.1.2⟩ t.2.2
    have h3 := (hM.1 t.2.1.2).1
    have h4 := hD.re_pos h3 t.2.1.1 (by omega)
    have h5 := hD.ne_zero h3 t.2.1.1 h2
    refine ⟨fun h6 => h5 (1 / 2) ?_ (hzero t.2.1.1 h6).1, h4.1, h4.2, h5⟩
    norm_num [Complex.mem_reProdIm, h6, h0'.le, h1'.le]
  · have h2 := h.sub_eq_one hp hp' hT hJ t.2.1 t.2.2
    have h3 := (hM.1 t.2.1.2).1
    have h4 := h.re_pos h3 t.2.1.1 (by omega)
    exact ⟨h4.1, h4.2, h.ne_zero h3 t.2.1.1 h2⟩

end HasRegularDotTurns

end Suspension

end SeidelSmith
