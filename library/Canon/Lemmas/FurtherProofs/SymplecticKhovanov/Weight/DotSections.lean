/-
The boundary of the discs over the bigon with one pole and a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotConditions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionFormula

/-!
# The sum formula for discs over the bigon with a dot

The discs over translates of the bigon with one pole on a segment, a residue larger than `δ` and a
dot, that is, a condition on their centre, are curves between points whose degrees differ by three.
A curve ends where a rigid disc breaks off, where the dot goes to a disc over a corner and the other
disc moves off, and where the residue is `δ`.

## Main definitions

* `SeidelSmith.HasRegularDots`: the discs are regular, and none has its pole at an end of the
  segment.

## Main results

* `SeidelSmith.HasRegularDots.sum_signedCount_mul_sub`: **the formula**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The conditions on a disc over a translate of the bigon with one pole and a dot. -/
abbrev dotConditions (H : PointCondition (d + (1 + 1)) (X × PlanePair)) (O : Set X) (f : X → ℂ)
    (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) : Fin (2 + 2) → ℝ :=
  Fin.append (H.conditions u) (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ u)

/-- The discs over translates of the bigon with one pole over the segment from `s₀` to `s₁`, at the
time `τ`, and with a residue at least `δ`, are regular for the degrees `deg`.  If the degree falls
by at most three, then the conditions on such discs with a dot are cut out transversally, and so are
these and the residue where it is `δ`; limits of them have a dot, and their pole is not at an end of
the segment.  The discs over a corner without pole and with a dot are regular, too. -/
structure HasRegularDots (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (Tα Tβ : Set (X × PlanePair))
    (deg : X × PlanePair → ℤ) (O : Set X) (f : X → ℂ) (τ δ s₀ s₁ : ℝ)
    (H : PointCondition (d + (1 + 1)) (X × PlanePair)) (c : ℂ) : Prop where
  surjective_form : ∀ q ∈ H.fibre c, Function.Surjective (H.form q)
  mem_discs : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v → deg x - deg y ≤ 3 → v ∈ H.limitDiscs c →
    v ∈ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ cornerDiscs O f → v ∈ H.discs c
  exists_index : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w →
    w ∈ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) →
      ∃ n : ℕ, (n : ℤ) = deg x - deg y + 2 ∧ IsRegularOfIndex p Tα Tβ A x y w n
  exists_isRegularAt : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → deg x - deg y ≤ 3 →
    w ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) →
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
        h.IsGermAt {u | IsDiscBetween Tα Tβ A x y u} (dotConditions H O f τ) w ∧
          h.IsRegularAt p Tα Tβ A x y w
  exists_isRegularAt_residue : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → deg x - deg y ≤ 3 →
    w ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ {δ}) →
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2 + 1),
        h.IsGermAt {u | IsDiscBetween Tα Tβ A x y u} (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u) w ∧ h.IsRegularAt p Tα Tβ A x y w
  mem_of_le : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → deg x - deg y ≤ 3 →
    w ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) →
      w ∈ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ici δ)
  isRegularAt_corner : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v → v ∈ H.discs c ∩ cornerDiscs O f →
    (∃ n : ℕ, (n : ℤ) = deg x - deg y ∧ IsRegularOfIndex p Tα Tβ A x y v n) ∧
      H.IsRegularAt p Tα Tβ A x y v

variable {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {τ δ s₀ s₁ : ℝ}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}

/-- The corners of the bigon are different. -/
theorem corners_ne : corners (true, false) ≠ corners (true, true) := fun h =>
  Bool.false_ne_true (corner_injective (congrArg Prod.snd h : corner false = corner true))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A disc over a corner starts and ends there. -/
theorem snd_eq_of_mem_cornerDiscs {Tα Tβ : Set (X × PlanePair)} {y y' v}
    (hv : IsWhitneyDisk Tα Tβ y y' v) (hvP : v ∈ cornerDiscs O f) : y.2 = y'.2 := by
  obtain ⟨⟨b, hb⟩, -⟩ := hvP
  rw [← hv.1 StripPath.bottomPoint rfl, ← hv.2.1 StripPath.topPoint rfl, hb, hb]

section Limits

variable {Tα Tβ : Set (X × PlanePair)} {deg : X × PlanePair → ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h : HasRegularSections p A Tα Tβ deg O f τ δ s₀ s₁)
  (hD : HasRegularDots p A Tα Tβ deg O f τ δ s₀ s₁ H c) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d + (1 + 1)) Tα Tβ) (hJ : IsTamedPath Tα Tβ A) [T2Space X]

include hD hp hp' hT hJ in
/-- A dot lowers the degree by two. -/
theorem HasRegularDots.add_two_le {y y' v} (hv : IsDiscBetween Tα Tβ A y y' v)
    (hvH : v ∈ H.limitDiscs c)
    (hvP : v ∈ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ cornerDiscs O f) :
    deg y' + 2 ≤ deg y := by
  by_contra hyy
  replace hvH := hD.mem_discs hv (by omega) hvH hvP
  rcases hvP with hvP | hvP
  · obtain ⟨n, hn, hr⟩ := hD.exists_index hv hvP
    obtain ⟨g, hg, hg'⟩ := hD.exists_isRegularAt hv (by omega) ⟨hvH, hvP⟩
    have := hg'.le_index hp hp' hT hJ hv hg.1 hr
    omega
  · obtain ⟨⟨n, hn, hr⟩, hg⟩ := hD.isRegularAt_corner hv ⟨hvH, hvP⟩
    have := (hg.mean hvH.1).le_index hp hp' hT hJ hv (PointCondition.isDefinedAt_mean.2
      ⟨hvH.1, hD.surjective_form _ hvH⟩) hr
    omega

include hD hp hp' hT hJ in
theorem HasRegularDots.add_three_le {y y' v} (hv : IsDiscBetween Tα Tβ A y y' v)
    (hvH : v ∈ H.limitDiscs c) (hvP : v ∈ movedSections O f τ (Icc s₀ s₁ ×ˢ {δ})) :
    deg y' + 3 ≤ deg y := by
  by_contra hyy
  have hvP' := movedSections_mono (prod_mono subset_rfl (singleton_subset_iff.2 self_mem_Ici)) hvP
  obtain ⟨n, hn, hr⟩ := hD.exists_index hv hvP'
  obtain ⟨g, hg, hg'⟩ := hD.exists_isRegularAt_residue hv (by omega)
    ⟨hD.mem_discs hv (by omega) hvH (.inl hvP'), hvP⟩
  have := hg'.le_index hp hp' hT hJ hv hg.1 hr
  omega

include h hp hp' hT hJ in
theorem HasRegularSections.lt_of_mem {y y' v} (hv : IsDiscBetween Tα Tβ A y y' v)
    (hvP : v ∈ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ cornerDiscs O f)
    (hn : ∃ z z', v z ≠ v z') : deg y' < deg y := by
  rcases hvP with hvP | hvP
  · obtain ⟨t, ht⟩ := exists_translate_mem_bigonSections hvP
    exact h.add_one_le hp hp' hT hJ (hv.translate hJ.1 t) ht
  · exact (h.exists_index_corner hv hvP.1 hvP.2 hn).1

variable (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst)) {W : Type*} [MetricSpace W]
  {e : X × PlanePair → W} (he : Topology.IsInducing e)
  (hL : ∀ q ∈ Tα ∪ Tβ, ¬(q.1 ∈ O ∧ f q.1 = 0)) (h0 : 0 < s₀) (h1 : s₁ < 1)
  (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
    (movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩ {u | IsDiscBetween Tα Tβ A x z u}))
include h hD hp hp' hT hJ hf he hL h0 h1 hc

/-- The limits of the discs with a dot and a residue larger than `δ`. -/
theorem HasRegularDots.hasLimits : HasLimits Tα Tβ A e deg 2
    (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ))
    (H.limitDiscs c ∩ (movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ cornerDiscs O f))
    (movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ cornerDiscs O f) :=
  have hP := Set.prod_mono Ioo_subset_Icc_self (Ioi_subset_Ici_self (a := δ))
  hasLimits_dots hf hJ.1 he hL hP (isClosed_Icc.prod isClosed_Ici) (fun _ hp => hp.1) h0 h1
    (fun x hx z hz u hu => hc x hx z hz u fun n => ⟨movedSections_mono hP (hu n).1, (hu n).2⟩)
      (fun _ _ _ hv => hD.add_two_le hp hp' hT hJ hv) fun _ _ _ hv => h.lt_of_mem hp hp' hT hJ hv

/-- The limits of the discs with a dot and the residue `δ`, if the degree is larger by one at the
end of the bigon. -/
theorem HasRegularDots.hasLimits_residue : HasLimits Tα Tβ A e
    (fun q => deg q + {q : X × PlanePair | q.2 = corners (true, true)}.indicator 1 q) 2
    (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ}))
    (H.limitDiscs c ∩ (movedSections O f τ (Icc s₀ s₁ ×ˢ {δ}) ∪ cornerDiscs O f))
    (movedSections O f τ (Icc s₀ s₁ ×ˢ {δ}) ∪ cornerDiscs O f) := by
  have hδ := prod_mono (subset_refl (Icc s₀ s₁)) (singleton_subset_iff.2 (self_mem_Ici (a := δ)))
  refine hasLimits_dots hf hJ.1 he hL (prod_mono Ioo_subset_Icc_self subset_rfl)
    (isClosed_Icc.prod isClosed_singleton) (fun _ hp => hp.1) h0 h1
    (fun x hx z hz u hu => hc x hx z hz u fun n =>
      ⟨movedSections_mono ((prod_mono Ioo_subset_Icc_self subset_rfl).trans hδ) (hu n).1, (hu n).2⟩)
        (fun y y' v hv hvH hvP => ?_) fun y y' v hv hvP hvn => ?_
  · rcases hvP with hvP | hvP
    · obtain ⟨hy, hy'⟩ := hvP.2.choose_spec.eq_corners_of_isWhitneyDisk hv.isWhitneyDisk
      have := hD.add_three_le hp hp' hT hJ hv hvH hvP
      simp only [Set.indicator, mem_ofPred_eq, hy, hy', corners_ne, if_true, if_false, Pi.one_apply]
      omega
    · have := hD.add_two_le hp hp' hT hJ hv hvH (.inr hvP)
      simp only [Set.indicator, mem_ofPred_eq, snd_eq_of_mem_cornerDiscs hv.isWhitneyDisk hvP,
        Pi.one_apply]
      omega
  · rcases hvP with hvP | hvP
    · obtain ⟨hy, hy'⟩ := hvP.2.choose_spec.eq_corners_of_isWhitneyDisk hv.isWhitneyDisk
      obtain ⟨t, ht⟩ := exists_translate_mem_bigonSections hvP
      have := h.add_two_le hp hp' hT hJ (hv.translate hJ.1 t) ht
      simp only [Set.indicator, mem_ofPred_eq, hy, hy', corners_ne, if_true, if_false, Pi.one_apply]
      omega
    · have := h.lt_of_mem hp hp' hT hJ hv (.inr hvP) hvn
      simp only [Set.indicator, mem_ofPred_eq, snd_eq_of_mem_cornerDiscs hv.isWhitneyDisk hvP,
        Pi.one_apply]
      omega

end Limits

section Suspension

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O' : Set (X × PlanePair)} {F : ℝ → X → X}
  {L₀ L₁ : Set X} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (hA : IsSuspension K O' A)
  (hf : ∀ r, IsPoleFunction (K r) O f) (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))
include hA hf hO hL

/-- The discs over translates of the bigon with one pole and a dot are cut out by the four
conditions. -/
theorem IsSuspension.isCutOut_dots (hH : ∀ q ∈ H.fibre c, Function.Surjective (H.form q))
    {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z) :
    IsCutOut A φ (dotConditions H O f τ) (H.discs c ∩ movedSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) := by
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hA.isAlmostComplexPath x.2 z.2 (φ := φ)
  have hnear : ∀ {w}, w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀)
      (movingSet F L₁) (x : X × PlanePair) z φ → IsNearOff _ w (𝓝 w) := fun {w} hw =>
    isNearOff_nhds hfA.isClosed ((hM.1 hw).1.notMem_ends hL).1 ((hM.1 hw).1.notMem_ends hL).2
  refine ⟨inter_subset_right, fun w hw => ?_, fun w hw => ?_⟩
  · have hxz := hw.1.2.2.choose_spec.eq_corners_of_isWhitneyDisk (hM.1 hw.2).1.isWhitneyDisk
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.eventually_mem_discs_inter_iff hf hO
      (hM.1 hw.2).1.isHolomorphicDisk hw.1.2 hP hw.1.1 (hnear hw.2)), self_mem_nhdsWithin] with u hu
      huM
    rw [← hu (hM.1 huM).1.isHolomorphicDisk]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1⟩, fun h => ⟨⟨h.1, h.2, _, hA.isOverBigon (hM.1 huM).1 hxz.1
      hxz.2⟩, huM⟩⟩
  · obtain ⟨g, hg⟩ := hA.exists_isGermOff_append hf hO (hM.1 hw.2).1.isHolomorphicDisk hw.1.2
      (C := H.conditions) (e := H.mean) rfl subset_rfl (PointCondition.isGermOff_mean hw.1.1
        (hH _ hw.1.1) _)
    exact ⟨g, hg.isGermAt (hnear hw.2) fun u hu => (hM.1 hu).1.isHolomorphicDisk⟩

section Pairs

variable {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
  {u v : C(closedBall (0 : ℂ) 1, X × PlanePair)} {y y' : X × PlanePair}
  (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A y y' u) {P : Set (ℝ × ℝ)} (hP : IsOpen P)
  (huP : u ∈ movedSections O f τ P) (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0))
  {M N : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
  (hN : ∀ w ∈ N, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w)
  (hM : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w ∧ ∃ θ, IsOverBigon θ w)
include he hu hP huP hv hN hM

/-- Near a disc with one pole and a disc without pole that follows or precedes it the two conditions
on the pole are a mean. -/
theorem IsSuspension.exists_isGermBefore_poleConditions :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) 2,
      g.IsGermAt N (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ) u ∧
      g.IsGermBefore e M (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ)
        (movedSections O f τ P) u v ∧
      g.IsGermAfter e M (poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ)
        (movedSections O f τ P) v u := by
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  obtain ⟨hb, ht⟩ := hu.notMem_ends hL
  obtain ⟨g, hg⟩ := hA.exists_isGermOff_poleConditions hf hO hu.isHolomorphicDisk huP
  have hS := fun l hl =>
    hA.eventually_mem_poleDiscs_iff hf hO hu.isHolomorphicDisk huP hP (l := l) hl
  have hMS : ∀ w ∈ M, w ∈ poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ↔
      w ∈ movedSections O f τ P := fun w hw => (and_iff_left (hM w hw).2).symm
  exact ⟨g, hg.isGermAt (isNearOff_nhds hfA.isClosed hb ht) hN,
    (hg.isGermBefore hS he hfA.isClosed hb ht hv fun w hw => (hM w hw).1).congr hMS,
    (hg.isGermAfter hS he hfA.isClosed hb ht hv fun w hw => (hM w hw).1).congr hMS⟩

/-- Near a disc with one pole and a dot and a disc without pole that follows or precedes it the four
conditions are a mean. -/
theorem IsSuspension.exists_isGermBefore_dotConditions (huH : u ∈ H.discs c)
    (hH : ∀ q ∈ H.fibre c, Function.Surjective (H.form q)) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
      g.IsGermAt N (dotConditions H O f τ) u ∧
      g.IsGermBefore e M (dotConditions H O f τ) (H.discs c ∩ movedSections O f τ P) u v ∧
      g.IsGermAfter e M (dotConditions H O f τ) (H.discs c ∩ movedSections O f τ P) v u := by
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  obtain ⟨hb, ht⟩ := hu.notMem_ends hL
  obtain ⟨g, hg⟩ := hA.exists_isGermOff_append hf hO hu.isHolomorphicDisk huP (C := H.conditions)
    (e := H.mean) rfl subset_rfl (PointCondition.isGermOff_mean huH (hH _ huH) _)
  have hS := fun l hl =>
    hA.eventually_mem_discs_inter_iff hf hO hu.isHolomorphicDisk huP hP huH (l := l) hl
  have hMS : ∀ w ∈ M, w ∈ H.discs c ∩ poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ↔
      w ∈ H.discs c ∩ movedSections O f τ P := fun w hw =>
    and_congr_right fun _ => (and_iff_left (hM w hw).2).symm
  exact ⟨g, hg.isGermAt (isNearOff_nhds hfA.isClosed hb ht) hN,
    (hg.isGermBefore hS he hfA.isClosed hb ht hv fun w hw => (hM w hw).1).congr hMS,
    (hg.isGermAfter hS he hfA.isClosed hb ht hv fun w hw => (hM w hw).1).congr hMS⟩

end Pairs

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {deg : X × PlanePair → ℤ} {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)}
  (h : HasRegularSections p A (restingSet L₀) (movingSet F L₁) deg O f τ δ s₀ s₁)
  (hD : HasRegularDots p A (restingSet L₀) (movingSet F L₁) deg O f τ δ s₀ s₁ H c) (hp : 2 < p)
  (hp' : p ≠ ⊤) (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)

namespace HasRegularDots

omit hA hf hO hL [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
include hD hJ in
/-- The four conditions are transverse at the discs over a class. -/
theorem exists_isGermAt {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z}
    {w} (hw : w ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) {k : ℕ}
    (hxz : deg x - deg z + 2 = k) (hk : k ≤ 5) :
    IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w k ∧
      ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2), g.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
          (dotConditions H O f τ) w ∧
        g.IsRegularAt p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w := by
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  obtain ⟨n, hn, hr⟩ := hD.exists_index (hM.1 hw.2).1 hw.1.2
  obtain ⟨g, hg, hg'⟩ := hD.exists_isRegularAt (hM.1 hw.2).1 (by omega) hw.1
  obtain rfl : n = k := by omega
  exact ⟨hr, g, ⟨hg.1, nhdsWithin_mono w (fun u hu => (hM.1 hu).1) hg.2⟩, hg'⟩

omit hA hf hO hL [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
include hD hJ in
/-- The four conditions and the residue are transverse at the discs over a class with the residue
`δ`. -/
theorem exists_isGermAt_residue
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} {w}
    (hw : w ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ {δ}) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hxz : deg x - deg z ≤ 3) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2 + 1), g.IsGermAt
      (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
        (fun u => Fin.append (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) w ∧
      g.IsRegularAt p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z w := by
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  obtain ⟨g, hg, hg'⟩ := hD.exists_isRegularAt_residue (hM.1 hw.2).1 hxz hw.1
  exact ⟨g, ⟨hg.1, nhdsWithin_mono w (fun u hu => (hM.1 hu).1) hg.2⟩, hg'⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
include hD hp hp' hα hβ hT hJ hF in
/-- The four conditions at a disc with a dot and a larger residue are transverse, and near this disc
and a disc without pole that follows or precedes it they are the same mean. -/
theorem exists_isGermBefore {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    (he : Topology.IsEmbedding e) {u v : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z}
    (hu : u ∈ H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hxz : deg x - deg z ≤ 3) (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0))
    {M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hM : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w ∧ ∃ θ, IsOverBigon θ w) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 2),
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
        _ _ φ) (dotConditions H O f τ) u ∧
      g.IsRegularAt p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z u ∧
      g.IsGermBefore e M (dotConditions H O f τ)
        (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) u v ∧
      g.IsGermAfter e M (dotConditions H O f τ)
        (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) v u := by
  have hM' := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  obtain ⟨g, hg, hb⟩ := hA.exists_isGermBefore_dotConditions hf hO hL he (hM'.1 hu.2).1
    (isOpen_Ioo.prod isOpen_Ioi) hu.1.2 hv (fun w hw => (hM'.1 hw).1.isHolomorphicDisk) hM hu.1.1
      hD.surjective_form
  have hu' := movedSections_mono (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self) hu.1.2
  obtain ⟨n, hn, hr⟩ := hD.exists_index (hM'.1 hu.2).1 hu'
  obtain ⟨-, g', hg', hr'⟩ := hD.exists_isGermAt hJ ⟨⟨hu.1.1, hu'⟩, hu.2⟩ hn.symm (by omega)
  exact ⟨g, hg, hg'.isRegularAt hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 φ) hu.2 hr hg
    hr', hb⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)}

omit hA hf hO hL in
include hD hp hp' hT hJ in
/-- The number of conditions is determined by the degrees. -/
theorem add_two_eq {P : Set (ℝ × ℝ)} (hP : P ⊆ Icc s₀ s₁ ×ˢ Ici δ) {k : ℕ}
    {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin k → ℝ}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} {w}
    (hw : w ∈ H.discs c ∩ movedSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hs : cutSign o A φ G w ≠ 0) : deg x - deg z + 2 = k := by
  obtain ⟨n, hn, hr⟩ := hD.exists_index ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hw.2).1
    (movedSections_mono hP hw.1.2)
  rw [← hn, hr.eq_of_cutSign_ne_zero hp hp' hT hJ hw.2 hs]

omit hA hf hO hL [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
include hD hp hp' hT hJ in
/-- The discs with a dot whose degree falls by two have a pole inside and a residue larger than
`δ`. -/
theorem mem_of_sub_eq_two {x z v} (hv : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z v)
    (hvP : v ∈ H.discs c ∩ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ)) (hxz : deg x - deg z = 2) :
    v ∈ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) := by
  obtain ⟨⟨a, s, r, hsr, h2⟩, h3⟩ := hD.mem_of_le hv (by omega) hvP
  refine ⟨⟨a, s, r, ⟨hsr.1, mem_Ioi.2 (lt_of_le_of_ne hsr.2 fun h5 => ?_)⟩, h2⟩, h3⟩
  have := hD.add_three_le hp hp' hT hJ hv (H.discs_subset hvP.1)
    ⟨⟨a, s, r, ⟨Ioo_subset_Icc_self hsr.1, h5.symm⟩, h2⟩, h3⟩
  omega

variable {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
  (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥) (h0 : 0 < s₀) (h1 : s₁ < 1)
  (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
    HasChains (restingSet L₀) (movingSet F L₁) A e x z (movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩
      {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))
include h hD hp hp' hα hβ hT hJ hF he h0 h1 hc

/-- The discs with a dot and a larger residue that the four conditions isolate are finitely many. -/
theorem finite_signedDiscs : Finite (SignedDiscs o A (dotConditions H O f τ)
    (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x z) := by
  by_cases hxz : x.1.2 = corners (true, false) ∧ z.1.2 = corners (true, true)
  swap
  · have : IsEmpty (SignedDiscs o A (dotConditions H O f τ)
        (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x z) := ⟨fun t =>
      hxz (t.2.1.1.2.2.choose_spec.eq_corners_of_isWhitneyDisk t.2.1.2.2.1)⟩
    infer_instance
  have hP := Set.prod_mono (Ioo_subset_Icc_self (a := s₀) (b := s₁)) (Ioi_subset_Ici_self (a := δ))
  refine (hD.hasLimits h hp hp' hT hJ (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO)
    he.isInducing hL h0 h1 hc).finite_signedDiscs hJ two_pos he hT (fun φ w hw hs => ?_)
      (fun v hv hxz' hvd => ?_) fun φ hxz' w hw => ?_
  · have := hD.add_two_eq hp hp' hT hJ hP hw hs
    omega
  · have h2 := hv.2.resolve_right fun h2 => corners_ne
      (hxz.1.symm.trans ((snd_eq_of_mem_cornerDiscs hvd.isWhitneyDisk h2).trans hxz.2))
    have hvH := hD.mem_discs hvd (by omega) hv.1 hv.2
    exact ⟨hvH, hD.mem_of_sub_eq_two hp hp' hT hJ hvd ⟨hvH, h2⟩ hxz'⟩
  · obtain ⟨hr, g, hg, hg'⟩ := hD.exists_isGermAt (k := 2 + 2) hJ
      ⟨⟨hw.1.1, movedSections_mono hP hw.1.2⟩, hw.2⟩ (by omega) (by norm_num)
    exact (hA.isCutOut_dots hf hO hL hD.surjective_form (isOpen_Ioo.prod isOpen_Ioi)
      φ).eventually_eq hp hp' hα hβ hT hJ hF hw hr hg hg'

/-- The discs with a dot and the residue `δ` that all conditions isolate are finitely many. -/
theorem finite_residue : Finite (SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
    fun _ : Fin 1 => sectionResidue O f u)
      (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z) := by
  by_cases hxz : x.1.2 = corners (true, false) ∧ z.1.2 = corners (true, true)
  swap
  · have : IsEmpty (SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
        fun _ : Fin 1 => sectionResidue O f u)
          (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z) := ⟨fun t =>
      hxz (t.2.1.1.2.2.choose_spec.eq_corners_of_isWhitneyDisk t.2.1.2.2.1)⟩
    infer_instance
  have hres := setOf_movedSections (O := O) (f := f) (τ := τ) (Ioo s₀ s₁) univ {δ}
  rw [univ_inter] at hres
  have hδ : Icc s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ Ici δ :=
    prod_mono subset_rfl (singleton_subset_iff.2 self_mem_Ici)
  have hδ' : Ioo s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ {δ} := prod_mono Ioo_subset_Icc_self subset_rfl
  have hdeg : deg x - deg z = 3 ↔ deg x + {q : X × PlanePair | q.2 = corners (true, true)}.indicator
      1 x.1 - (deg z + {q : X × PlanePair | q.2 = corners (true, true)}.indicator 1 z.1) = 2 := by
    simp only [Set.indicator, mem_ofPred_eq, hxz, corners_ne, if_true, if_false, Pi.one_apply]
    omega
  refine (hD.hasLimits_residue h hp hp' hT hJ (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ))
    hO) he.isInducing hL h0 h1 hc).finite_signedDiscs hJ two_pos he hT (fun φ w hw hs => ?_)
      (fun v hv hxz' hvd => ?_) fun φ hxz' w hw => ?_
  · have := hD.add_two_eq hp hp' hT hJ (hδ'.trans hδ) hw hs
    exact hdeg.1 (by omega)
  · have h2 := hv.2.resolve_right fun h2 => corners_ne
      (hxz.1.symm.trans ((snd_eq_of_mem_cornerDiscs hvd.isWhitneyDisk h2).trans hxz.2))
    have hvH := hD.mem_discs hvd (hdeg.2 hxz').le hv.1 (.inl (movedSections_mono hδ h2))
    have h3 := hD.mem_of_le hvd (hdeg.2 hxz').le ⟨hvH, movedSections_mono hδ h2⟩
    have h4 := setOf_movedSections (O := O) (f := f) (τ := τ) (Icc s₀ s₁) univ {δ}
    rw [univ_inter] at h4
    exact ⟨hvH, hres.subset ⟨movedSections_mono (prod_mono subset_rfl (subset_univ _)) h3,
      (h4.superset h2).2⟩⟩
  · have h2 := (hA.isCutOut_dots (τ := τ) hf hO hL hD.surjective_form (isOpen_Ioo.prod isOpen_univ)
      φ).setOf_eq (f := fun u (_ : Fin 1) => sectionResidue O f u) (c := fun _ => δ)
        fun w hw hwδ => (hD.exists_isGermAt_residue hJ (w := w) ⟨⟨hw.1.1, movedSections_mono hδ'
          (hres.subset ⟨hw.1.2, congrFun hwδ 0⟩)⟩, hw.2⟩ (hdeg.2 hxz').le).imp fun h hh => hh.1
    obtain ⟨g, hg, hr⟩ :=
      hD.exists_isGermAt_residue hJ ⟨⟨hw.1.1, movedSections_mono hδ' hw.1.2⟩, hw.2⟩
        (hdeg.2 hxz').le
    have h3 := hD.exists_isGermAt (k := 2 + 2 + 1) hJ
      ⟨⟨hw.1.1, movedSections_mono (hδ'.trans hδ) hw.1.2⟩, hw.2⟩ (by rw [hdeg.2 hxz']; rfl) le_rfl
    rw [← hres] at hw ⊢
    convert h2.eventually_eq hp hp' hα hβ hT hJ hF ⟨⟨⟨hw.1.1, hw.1.2.1⟩, hw.2⟩, funext fun _ =>
      hw.1.2.2⟩ h3.1 hg hr using 2
    ext u
    exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, funext fun _ => h.1.2.2⟩,
      fun h => ⟨⟨h.1.1.1, h.1.1.2, congrFun h.2 0⟩, h.1.2⟩⟩

include h𝒥 in
/-- **The signs of the ends** of the discs with a dot over one class have the sum zero. -/
theorem finsum_pairSign_eq_zero [SecondCountableTopology X]
    [Finite ↥(restingSet L₀ ∩ movingSet F L₁)] {S₀ : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hS₀ : S₀ = {w ∈ H.discs c ∩ cornerDiscs O f | ∃ z z', w z ≠ w z'})
    (hor : ∀ x y, Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x y))
    (hdot : ∀ x y, Finite (SignedDiscs o A H.conditions S₀ x y))
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true))
    (hxz : deg x - deg z = 3)
    (χ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z) :
    ∑ᶠ i : LatePairs o A (fun x y _ => deg x - deg y = 1) (dotConditions H O f τ)
          (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) χ ⊕
        EarlyPairs o A (fun x y _ => deg x - deg y = 1) (dotConditions H O f τ)
          (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) χ ⊕
        CutPairs o A H.conditions S₀ (sectionConditions O f τ)
          (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) χ ⊕
        CutPairs o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ))
          H.conditions S₀ χ ⊕
        {t : SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u)
            (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z // t.1.1 = χ},
      pairSign (dotPairSign fun t => -cutSign o A t.1.1.1 (fun u => Fin.append
        (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) t.1.1.2) i = 0 := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hP := Set.prod_mono (Ioo_subset_Icc_self (a := s₀) (b := s₁)) (Ioi_subset_Ici_self (a := δ))
  have hPo : IsOpen (Ioo s₀ s₁ ×ˢ Ioi δ) := isOpen_Ioo.prod isOpen_Ioi
  have hδ : Icc s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ Ici δ :=
    prod_mono subset_rfl (singleton_subset_iff.2 self_mem_Ici)
  have hsec : sectionConditions O f τ = fun w => Fin.append (poleConditions (Prod.fst ⁻¹' O)
      (f ∘ Prod.fst) bigonPlace τ w) fun _ : Fin 1 => bigonTime w :=
    funext fun w => congrArg _ (Matrix.vec_single_eq_const _)
  have hMχ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
      (x : X × PlanePair) z χ, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w ∧
        ∃ θ, IsOverBigon θ w := fun w hw =>
    ⟨(hM.1 hw).1.isHolomorphicDisk, _, hA.isOverBigon (hM.1 hw).1 hx hz⟩
  have hfin := fun x z => hD.finite_signedDiscs hA hf hO hL h hp hp' hα hβ hT hJ hF he h0 h1 hc
    (o := o) (x := x) (z := z)
  have hfinδ := hD.finite_residue hA hf hO hL h hp hp' hα hβ hT hJ hF he h0 h1 hc
    (o := o) (x := x) (z := z)
  have hfin₁ := fun x z => h.finite_signedDiscs hA hf hO hL hp hp' hα hβ hT hJ hF he h0 h1
    (fun x hx z hz u hu => hc x hx z hz u fun n => ⟨⟨(hu n).1.1.1, 0, (hu n).1.2⟩, (hu n).2⟩)
    (o := o) (x := x) (z := z)
  rw [hsec, ← setOf_bigonTime_eq_zero] at hfin₁ ⊢
  have hcut := hA.isCutOut_dots (τ := τ) hf hO hL hD.surjective_form hPo χ
  have hcut' := hA.isCutOut_dots (τ := τ) hf hO hL hD.surjective_form
    (isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo s₀ s₁ ×ˢ univ)) χ
  have hreg : ∀ w ∈ H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∩ moduliSpace
      𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ, _ :=
    fun w hw => hD.exists_isGermAt (k := 2 + 2 + 1) hJ
      ⟨⟨hw.1.1, movedSections_mono hP hw.1.2⟩, hw.2⟩ (by rw [hxz]; rfl) le_rfl
  have hres := fun Q => (setOf_movedSections (O := O) (f := f) (τ := τ) (Ioo s₀ s₁) univ Q).trans
    (by rw [univ_inter])
  have hset : H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∩ moduliSpace
      𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ =
      {u ∈ H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ univ) ∩ moduliSpace
        𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ |
          δ < sectionResidue O f u} := by
    rw [← hres (Ioi δ)]
    ext u
    exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, h.1.2.2⟩, fun h => ⟨⟨h.1.1.1, h.1.1.2, h.2⟩, h.1.2⟩⟩
  -- the discs of the boundary
  have hbL : ∀ i : {t : SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u)
            (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z // t.1.1 = χ},
      ∃ L, IsSignedEnd (positiveCoordinates o A χ (dotConditions H O f τ) (H.discs c ∩
          movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
            (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z χ)) (nearDiscs e _ i.1.1.2) L
        (-cutSign o A i.1.1.1 (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u) i.1.1.2) := by
    rintro ⟨⟨⟨φ, w⟩, hw, hs⟩, rfl⟩
    have hwδ := (hres {δ}).superset hw.1.2
    obtain ⟨g, hg, hr⟩ := hD.exists_isGermAt_residue hJ
      ⟨⟨hw.1.1, movedSections_mono (prod_mono Ioo_subset_Icc_self subset_rfl) hw.1.2⟩, hw.2⟩ hxz.le
    rw [hset]
    exact hcut'.exists_isSignedEnd_boundary hp hp' hα hβ hT hJ hF he h𝒥
      ⟨⟨hw.1.1, hwδ.1⟩, hw.2⟩ (hD.exists_isGermAt (k := 2 + 2 + 1) hJ ⟨⟨hw.1.1, movedSections_mono
        ((prod_mono Ioo_subset_Icc_self subset_rfl).trans hδ) hw.1.2⟩, hw.2⟩ (by rw [hxz]; rfl)
          le_rfl).1 hwδ.2 hg hr
  choose B hB using hbL
  obtain ⟨hC, hM'⟩ := hcut.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥
    hreg
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  have hcd := fun {w} (hw : w ∈ S₀) => hS₀.subset hw
  have hdisc := fun {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y} (w)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
      (x : X × PlanePair) y φ) => (hM.1 hw).1.isHolomorphicDisk
  have hmean := fun {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) y} {w} (hw : w ∈ S₀) =>
      PointCondition.isGermBefore_mean he (hcd hw).1.1
        (hD.surjective_form _ (hcd hw).1.1) (J := A) (hdisc (φ := φ)) (hdisc (φ := χ))
  have key := exists_isEndSystem_of_dotPairs (S := H.discs c) (S₀ := S₀)
    (D := H.conditions) (G := poleConditions (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ)
    (T := bigonTime) (P := fun x y _ => deg x - deg y = 1) hp hp' hα hβ hT hJ hF he h𝒥
    (fun x y φ h1 h2 => by simp [h2] at h1) (fun w hw => hw.elim (fun hw => (hcd hw).2)
      fun hw => hw.2.choose_spec.exists_ne) (disjoint_left.2 fun w hw hw' =>
        (exists_eq_zero_of_mem_movedSections hw').elim (hcd hw).1.2.2)
    (fun w t => ⟨poleConditions_translate t w, translate_mem_movedSections_iff t w⟩)
    (fun w hw => bigonTime_translate hw) hor hfin hdot hfin₁ (fun x y φ w hw _ =>
      ⟨H.mean, (hmean hw.1 w).1, (hD.isRegularAt_corner (hM.1 hw.2).1 (hcd hw.1).1).2.mean
        (hcd hw.1).1.1.1⟩) ?_ hcut hreg (fun y φ ψ u v _ huv => ?_) (fun y φ ψ u v _ huv => ?_)
    (fun y φ ψ u v hχ huv => ?_) (fun y φ ψ u v hχ huv => ?_) (fun i => i.1.2.1.2.2.1) ?_ hB
      fun w => ?_
  · obtain ⟨l, hl, hd, -⟩ := key
    exact hl.sum_sign_eq_zero hM' hC (pairSign_eq_one_or (dotPairSign_eq_one_or fun i =>
      (hB i).sign)) fun i => (eventually_gt_atTop 0).mono (hd i)
  · intro x y φ w hw hr
    rw [setOf_bigonTime_eq_zero] at hw
    have hw' := bigonSections_mono hP hw.1
    obtain ⟨n, hn, -⟩ := h.exists_index (hM.1 hw.2).1 hw'
    have h2 := (h.exists_isGermAt hJ ⟨hw', hw.2⟩ hn.symm).2
    rwa [hsec] at h2
  · obtain ⟨g, h2, h3, h4, -⟩ := hD.exists_isGermBefore hA hf hO hL hp hp' hα hβ hT hJ hF he
      huv.mem_left (by have : deg y - deg z = 1 := huv.prop; omega)
        (h.notMem_zeros (hM.1 huv.mem_right).1 huv.prop huv.regular_right) hMχ
    exact ⟨g, h2, h3, h4⟩
  · obtain ⟨g, h2, h3, -, h4⟩ := hD.exists_isGermBefore hA hf hO hL hp hp' hα hβ hT hJ hF he
      huv.mem_right (by have : deg x - deg y = 1 := huv.prop; omega)
        (h.notMem_zeros (hM.1 huv.mem_left).1 huv.prop huv.regular_left) hMχ
    exact ⟨g, h2, h3, h4⟩
  · subst hχ
    obtain ⟨g, h2, -, h3⟩ := hA.exists_isGermBefore_poleConditions hf hO hL he
      (hM.1 huv.mem_right.2).1 hPo huv.mem_right.1.1 (hcd huv.mem_left.1).1.2.2 (hdisc (φ := ψ)) hMχ
    exact ⟨⟨H.mean, (hmean huv.mem_left.1 v).imp_right And.left⟩, g, h2, h3⟩
  · subst hχ
    obtain ⟨g, h2, h3, -⟩ := hA.exists_isGermBefore_poleConditions hf hO hL he
      (hM.1 huv.mem_left.2).1 hPo huv.mem_left.1.1 (hcd huv.mem_right.1).1.2.2 (hdisc (φ := φ)) hMχ
    exact ⟨⟨g, h2, h3⟩, H.mean, (hmean huv.mem_right.1 u).imp_right And.right⟩
  · exact fun i j hij => Subtype.ext (SignedDiscs.eq_of_eq hij)
  · have key := (hD.hasLimits h hp hp' hT hJ hfA he.isInducing hL h0 h1
      hc).exists_subseq_of_dots hJ two_pos he hT (p := p) (Q := fun x y _ => deg x - deg y = 1)
        (side := Prod.snd) (k := 2) (l := 2) (S₀ := S₀)
        (S₁ := bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) (hx.trans_ne (corners_ne.trans_eq hz.symm))
        (fun hv hvP => ?_) (fun hv => snd_eq_of_mem_cornerDiscs hv.isWhitneyDisk)
        (fun y y' v hv hvd hyy => ?_) (fun y y' v hv hvd hyy => ?_) (fun y y' v hv hvd hyy => ?_)
        (fun y y' v hvd hv hvn hyy => ?_) hxz w
    · obtain ⟨j, hj, ⟨w', hw', hlim⟩ | h2⟩ := key
      · replace hw' : w' ∈ H.discs c ∩ _ ∩ _ :=
          ⟨⟨hD.mem_discs (hM.1 hw'.2).1 hxz.le hw'.1.1 (.inl hw'.1.2), hw'.1.2⟩, hw'.2⟩
        obtain ⟨⟨a, s, r, hsr, h3⟩, h4⟩ := hD.mem_of_le (hM.1 hw'.2).1 hxz.le hw'.1
        rcases (mem_Ici.1 hsr.2).lt_or_eq with h5 | h5
        · exact ⟨j, hj, .inl ⟨⟨w', ⟨hw'.1.1, ⟨a, s, r, ⟨hsr.1, h5⟩, h3⟩, h4⟩, hw'.2⟩,
            tendsto_subtype_rng.2 hlim⟩⟩
        · have hwδ : w' ∈ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ}) :=
            ⟨⟨a, s, r, ⟨hsr.1, h5.symm⟩, h3⟩, h4⟩
          obtain ⟨g, hg, hr⟩ := hD.exists_isGermAt_residue hJ
            ⟨⟨hw'.1.1, movedSections_mono (prod_mono Ioo_subset_Icc_self subset_rfl) hwδ⟩, hw'.2⟩
              hxz.le
          exact ⟨j, hj, .inr (.inl ⟨⟨⟨(χ, w'), ⟨⟨hw'.1.1, hwδ⟩, hw'.2⟩, cutSign_ne_zero hp hp' hα hβ
            hT hJ hF h𝒥 hw'.2 (hD.exists_isGermAt (k := 2 + 2 + 1) hJ hw' (by rw [hxz]; rfl)
              le_rfl).1 hg hr⟩, rfl⟩, hlim⟩)⟩
      · rw [← setOf_bigonTime_eq_zero] at h2
        exact ⟨j, hj, .inr (.inr h2)⟩
    · obtain ⟨h2, h3⟩ := hvP.2.choose_spec.eq_corners_of_isWhitneyDisk hv.isWhitneyDisk
      exact ⟨h2.trans hx.symm, h3.trans hz.symm⟩
    · obtain ⟨n, hn, hr⟩ := hD.exists_index hvd hv.2
      obtain rfl : n = 2 + 2 := by omega
      have hvH := hD.mem_discs hvd (by omega) hv.1 (.inl hv.2)
      exact ⟨⟨hvH, hD.mem_of_sub_eq_two hp hp' hT hJ hvd ⟨hvH, hv.2⟩ hyy⟩, hr⟩
    · have hvH := hD.mem_discs hvd (by omega) hv.1 (.inr hv.2)
      obtain ⟨n, hn, hr⟩ := (hD.isRegularAt_corner hvd ⟨hvH, hv.2⟩).1
      obtain rfl : n = 2 := by omega
      exact ⟨hS₀.superset ⟨⟨hvH, hv.2⟩, hvd.exists_ne fun h2 => by simp [h2] at hyy⟩, hr⟩
    · obtain ⟨t, ht⟩ := exists_translate_mem_bigonSections hv
      exact ⟨t, h.mem_of_sub_eq_one hp hp' hT hJ (hvd.translate hJ.1 t) ht hyy⟩
    · obtain ⟨-, n, hn, hr⟩ := h.exists_index_corner hvd hv.1 hv.2 hvn
      obtain rfl : n = 1 := by omega
      exact ⟨hr, hyy⟩

include h𝒥 in
/-- **The sum formula with dots.**  Let `b` and `b'` be the signed numbers of the discs over the
bigon with one pole on the segment and a residue larger than `δ`, over the bigon itself and with a
dot over its translates.  Let `d` be those of the rigid discs and `D` those of the discs over the
corners with a dot.  Then `d b' - b' d - D b + b D` is the signed number of the discs with a dot and
the residue `δ`. -/
theorem sum_signedCount_mul_sub [SecondCountableTopology X]
    [Fintype ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hor : ∀ x y, Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x y))
    (hdot : ∀ x y, Finite (SignedDiscs o A H.conditions (H.discs c ∩ cornerDiscs O f) x y))
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :
    ∑ y, o.signedCount A x y (fun _ => deg x - deg y = 1) * cutCount o A (dotConditions H O f τ)
          (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) y z -
        ∑ y, cutCount o A (dotConditions H O f τ) (H.discs c ∩
          movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x y *
            o.signedCount A y z (fun _ => deg y - deg z = 1) -
        ∑ y, cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) x y *
          cutCount o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) y z +
      ∑ y, cutCount o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x y *
        cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) y z =
      cutCount o A (fun u => Fin.append (dotConditions H O f τ u) fun _ : Fin 1 =>
        sectionResidue O f u) (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hfin := fun x z => hD.finite_signedDiscs hA hf hO hL h hp hp' hα hβ hT hJ hF he h0 h1 hc
    (o := o) (x := x) (z := z)
  have hfinδ := hD.finite_residue hA hf hO hL h hp hp' hα hβ hT hJ hF he h0 h1 hc
    (o := o) (x := x) (z := z)
  have hfin₁ := fun x z => h.finite_signedDiscs hA hf hO hL hp hp' hα hβ hT hJ hF he h0 h1
    (fun x hx z hz u hu => hc x hx z hz u fun n => ⟨⟨(hu n).1.1.1, 0, (hu n).1.2⟩, (hu n).2⟩)
    (o := o) (x := x) (z := z)
  set S₀ := {w ∈ H.discs c ∩ cornerDiscs O f | ∃ z z', w z ≠ w z'} with hS₀
  have hdot₀ : ∀ x y, Finite (SignedDiscs o A H.conditions S₀ x y) := fun x y => by
    have := hdot x y
    let ι (t : SignedDiscs o A H.conditions S₀ x y) :
        SignedDiscs o A H.conditions (H.discs c ∩ cornerDiscs O f) x y :=
      ⟨t.1, ⟨t.2.1.1.1, t.2.1.2⟩, t.2.2⟩
    exact .of_injective ι fun t t' ht => Subtype.ext (congrArg Subtype.val ht :)
  have hcount : ∀ x y, cutCount o A H.conditions (H.discs c ∩ cornerDiscs O f) x y =
      cutCount o A H.conditions S₀ x y := fun x y =>
    finsum_congr fun φ => finsum_mem_congr (subset_antisymm (fun w hw => ⟨⟨hw.1,
      (hM.1 hw.2).1.exists_ne fun h2 => by
        have := hD.add_two_le hp hp' hT hJ (hM.1 hw.2).1 (H.discs_subset hw.1.1) (.inr hw.1.2)
        rw [h2] at this
        omega⟩, hw.2⟩) fun w hw => ⟨hw.1.1, hw.2⟩) fun _ _ => rfl
  have key := sum_dotPairs (o := o) (x := x) (z := z) hor hfin hdot₀ hfin₁ 1 1 1
    (ι := fun χ => {t : SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u)
            (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z // t.1.1 = χ})
    (fun χ t => -cutSign o A t.1.1.1 (fun u => Fin.append
        (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) t.1.1.2) (fun _ => 1)
    (H := 0) fun χ => ?_
  · simp only [← cutCount_eq_weightedCount, ← hcount, Pi.zero_apply, Pi.one_apply, zero_sub,
      mul_one, finsum_neg_distrib, neg_neg] at key
    rw [finsum_finsum_fiber (fun t : SignedDiscs o A (fun u => Fin.append (dotConditions H O f τ u)
          fun _ : Fin 1 => sectionResidue O f u)
            (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z => t.1.1) fun t =>
      cutSign o A t.1.1 (fun u => Fin.append
        (dotConditions H O f τ u) fun _ : Fin 1 => sectionResidue O f u) t.1.2] at key
    have h2 := weightedCount_eq_finsum_signedDiscs (h := hfinδ) 1
    simp only [Pi.one_apply, mul_one, ← cutCount_eq_weightedCount] at h2
    rw [h2, ← key]
    ring
  · rw [finsum_congr fun i => ?_]
    · by_cases hxz : deg x - deg z = 3
      · exact hD.finsum_pairSign_eq_zero hA hf hO hL h hp hp' hα hβ hT hJ hF he h𝒥 h0 h1 hc hS₀ hor
          hdot₀ hx hz hxz χ
      · have hP := Set.prod_mono (Ioo_subset_Icc_self (a := s₀) (b := s₁))
          (Ioi_subset_Ici_self (a := δ))
        have h2 : ∀ {x z} (t : SignedDiscs o A (dotConditions H O f τ)
            (H.discs c ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x z), _ := fun t =>
          hD.add_two_eq hp hp' hT hJ hP t.2.1 t.2.2
        have h3 : ∀ {x z} (t : SignedDiscs o A (sectionConditions O f τ)
            (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x z), _ := fun t =>
          h.add_two_eq hp hp' hT hJ hP t.2.1 t.2.2
        have h4 : ∀ {x z} (t : SignedDiscs o A H.conditions S₀ x z), deg x - deg z = 2 := by
          intro x z t
          obtain ⟨n, hn, hr⟩ := (hD.isRegularAt_corner (hM.1 t.2.1.2).1 t.2.1.1.1).1
          rw [← hn, hr.eq_of_cutSign_ne_zero hp hp' hT hJ t.2.1.2 t.2.2]
          rfl
        refine finsum_eq_zero_of_forall_eq_zero fun i => absurd ?_ hxz
        rcases i with i | i | i | i | i
        · have h5 := h2 i.1.2.1
          have h6 : deg i.1.1 - deg z = 1 := i.1.2.2.2.1
          omega
        · have h5 := h2 i.1.2.2
          have h6 : deg x - deg i.1.1 = 1 := i.1.2.1.2.1
          omega
        · have h5 := h4 i.1.2.1
          have h6 := h3 i.1.2.2
          omega
        · have h5 := h3 i.1.2.1
          have h6 := h4 i.1.2.2
          omega
        · have h5 := hD.add_two_eq hp hp' hT hJ (prod_mono Ioo_subset_Icc_self
            (singleton_subset_iff.2 self_mem_Ici)) i.1.2.1 i.1.2.2
          omega
    · rcases i with i | i | i | i | i <;> exact mul_one _

end HasRegularDots

end Suspension

end SeidelSmith
