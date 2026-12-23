/-
The boundary of the discs over the bigon with one pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SumFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionBreaking

/-!
# The sum formula for the discs over the bigon

The discs over the bigon itself with one pole on a segment, with three conditions and a residue
larger than `δ`, are curves between points whose degrees differ by two.  A curve ends where a rigid
disc without pole breaks off, before or after, and where the residue is `δ`.  So the signed numbers
of the isolated discs with a larger residue are a homotopy, up to signs, between zero and the signed
numbers of the discs with the residue `δ`.

## Main definitions

* `SeidelSmith.HasRegularSections`: the discs are regular, and none has its pole at an end of the
  segment.

## Main results

* `SeidelSmith.HasRegularSections.sum_signedCount_mul_add`: **the formula**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The discs over the bigon itself with one pole over the segment from `s₀` to `s₁`, at the time
`τ`, and with a residue at least `δ`, are regular for the degrees `deg`.  Their three conditions are
cut out transversally, and so are these and the residue where it is `δ`.  If the degree falls by at
most two, then the pole is not at an end of the segment.  The discs over a corner without pole are
regular, and so rigid discs have no pole. -/
structure HasRegularSections (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)) (Tα Tβ : Set (X × PlanePair))
    (deg : X × PlanePair → ℤ) (O : Set X) (f : X → ℂ) (τ δ s₀ s₁ : ℝ) : Prop where
  exists_index : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w →
    w ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) →
      ∃ n : ℕ, (n : ℤ) = deg x - deg y + 2 ∧ IsRegularOfIndex p Tα Tβ A x y w n
  exists_isRegularAt : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w →
    w ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) →
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
        h.IsGermAt {u | IsDiscBetween Tα Tβ A x y u} (sectionConditions O f τ) w ∧
          h.IsRegularAt p Tα Tβ A x y w
  exists_isRegularAt_residue : ∀ {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X × PlanePair) y},
    ∀ w ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ {δ}) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) y φ,
        ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1 + 1),
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) y φ)
            (fun u => Fin.append (sectionConditions O f τ u) fun _ : Fin 1 => sectionResidue O f u)
              w ∧ h.IsRegularAt p Tα Tβ A (x : X × PlanePair) y w
  mem_of_le : ∀ {x y w}, IsDiscBetween Tα Tβ A x y w → deg x - deg y ≤ 2 →
    w ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) → w ∈ bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ici δ)
  exists_index_corner : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v →
    (∃ b, ∀ z, (v z).2 = corners (true, b)) → (∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) →
      (∃ z z', v z ≠ v z') → deg y < deg x ∧
        ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧ IsRegularOfIndex p Tα Tβ A x y v n
  notMem_zeros : ∀ {x y v}, IsDiscBetween Tα Tβ A x y v → deg x - deg y = 1 →
    IsRegularOfIndex p Tα Tβ A x y v 1 → ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)

section

variable {X : Type*} [TopologicalSpace X] {O : Set X} {f : X → ℂ} {τ : ℝ}

/-- A disc over the bigon is not constant. -/
theorem IsOverBigon.exists_ne {θ : ℝ} {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hu : IsOverBigon θ u) : ∃ z z', u z ≠ u z' := by
  have h0 := (hu.bigonPlace_eq (q := (0, 0)) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩).2
  have h1 := (hu.bigonPlace_eq (q := (1, 0)) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩).2
  refine ⟨StripPath.stripPoint (0, 0), StripPath.stripPoint (0, 1), fun h => ?_⟩
  rw [show u (StripPath.stripPoint (0, 0)) = _ from StripPath.stripArc_eq_stripForm u 0 0,
    show u (StripPath.stripPoint (0, 1)) = _ from StripPath.stripArc_eq_stripForm u 0 1] at h
  simp_all

theorem bigonSections_mono {P P' : Set (ℝ × ℝ)} (h : P ⊆ P') :
    bigonSections O f τ P ⊆ bigonSections O f τ P' := by
  rintro u ⟨⟨⟨a, s, r, hsr, hu⟩, h0⟩, h1⟩
  exact ⟨⟨⟨a, s, r, h hsr, hu⟩, h0⟩, h1⟩

/-- The discs whose residue is in a given set. -/
theorem setOf_bigonSections (I R Q : Set ℝ) :
    {u ∈ bigonSections O f τ (I ×ˢ R) | sectionResidue O f u ∈ Q} =
      bigonSections O f τ (I ×ˢ (R ∩ Q)) := by
  rw [show I ×ˢ (R ∩ Q) = I ×ˢ R ∩ Prod.snd ⁻¹' Q by ext; simp [and_assoc], bigonSections,
    bigonSections, ← setOf_sectionResidue_mem Q]
  ext u
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The ends of a disc are not in a set that is disjoint from the boundary conditions. -/
theorem IsDiscBetween.notMem_ends {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ D : Set X}
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u)
    (hD : ∀ q ∈ Tα ∪ Tβ, q ∉ D) : u StripPath.bottomPoint ∉ D ∧ u StripPath.topPoint ∉ D :=
  ⟨(hu.isWhitneyDisk.1 StripPath.bottomPoint rfl).symm ▸ hD _ (.inl hu.left_mem.1),
    (hu.isWhitneyDisk.2.1 StripPath.topPoint rfl).symm ▸ hD _ (.inl hu.right_mem.1)⟩

variable {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {τ δ s₀ s₁ : ℝ}

/-- The residue is continuous at a disc with one pole. -/
theorem continuousWithinAt_sectionResidue (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst))
    (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A)
    {w : C(closedBall (0 : ℂ) 1, X × PlanePair)} {P : Set (ℝ × ℝ)} (hw : w ∈ poleSections O f τ P)
    {M : Set C(closedBall (0 : ℂ) 1, X × PlanePair)} (hwM : w ∈ M)
    (hM : ∀ u ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u)
    (hn : IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} w (𝓝 w)) :
    ContinuousWithinAt (sectionResidue O f) M w := by
  obtain ⟨⟨a, s, r, -, h, -⟩, -⟩ := hw
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hf.eventually_hasResidue hA (hM w hwM) hn h hε),
    self_mem_nhdsWithin] with u hu huM
  obtain ⟨b, r', h', -, hr⟩ := hu (hM u huM)
  rw [sectionResidue, sectionResidue, h.residueAlong_eq, h'.residueAlong_eq, Real.dist_eq]
  simpa using (Complex.abs_re_le_norm (r' - r)).trans_lt hr

namespace HasRegularSections

section Limits

variable {Tα Tβ : Set (X × PlanePair)} {deg : X × PlanePair → ℤ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (h : HasRegularSections p A Tα Tβ deg O f τ δ s₀ s₁) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d + (1 + 1)) Tα Tβ) (hJ : IsTamedPath Tα Tβ A) [T2Space X]
include h hp hp' hT hJ

theorem add_one_le {y y' v} (hv : IsDiscBetween Tα Tβ A y y' v)
    (hvP : v ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ)) : deg y' + 1 ≤ deg y := by
  obtain ⟨n, hn, hr⟩ := h.exists_index hv hvP
  obtain ⟨g, hg, hg'⟩ := h.exists_isRegularAt hv hvP
  have := hg'.le_index hp hp' hT hJ hv hg.1 hr
  omega

theorem add_two_le {y y' v} (hv : IsDiscBetween Tα Tβ A y y' v)
    (hvP : v ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ {δ})) : deg y' + 2 ≤ deg y := by
  obtain ⟨n, hn, hr⟩ := h.exists_index hv (bigonSections_mono (prod_mono subset_rfl
    (singleton_subset_iff.2 self_mem_Ici)) hvP)
  obtain ⟨g, hg, hg'⟩ := h.exists_isRegularAt_residue (x := ⟨y, hv.left_mem⟩)
    (y := ⟨y', hv.right_mem⟩) v ⟨hvP, (mem_moduliSpace_iff hJ.1 hv.left_mem hv.right_mem).2
      ⟨hv, rfl⟩⟩
  have := hg'.le_index hp hp' hT hJ hv hg.1 hr
  omega

omit [T2Space X] hp hp' hT in
/-- The three conditions are transverse at the discs over a class. -/
theorem exists_isGermAt {x z : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X × PlanePair) z} {w}
    (hw : w ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) z φ) {k : ℕ}
    (hxz : deg x - deg z + 2 = k) : IsRegularOfIndex p Tα Tβ A (x : X × PlanePair) z w k ∧
      ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
        g.IsGermAt (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A Tα Tβ (x : X × PlanePair) z φ)
          (sectionConditions O f τ) w ∧ g.IsRegularAt p Tα Tβ A (x : X × PlanePair) z w := by
  have hM := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  obtain ⟨n, hn, hr⟩ := h.exists_index (hM.1 hw.2).1 hw.1
  obtain ⟨g, hg, hg'⟩ := h.exists_isRegularAt (hM.1 hw.2).1 hw.1
  obtain rfl : n = k := by omega
  exact ⟨hr, g, ⟨hg.1, nhdsWithin_mono w (fun u hu => (hM.1 hu).1) hg.2⟩, hg'⟩

/-- The discs with a pole on the segment and a residue at least `δ` whose degree falls by one are
isolated, with a pole inside and a larger residue. -/
theorem mem_of_sub_eq_one {x z v} (hv : IsDiscBetween Tα Tβ A x z v)
    (hvP : v ∈ bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ)) (hxz : deg x - deg z = 1) :
    v ∈ bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∧ IsRegularOfIndex p Tα Tβ A x z v (2 + 1) := by
  obtain ⟨n, hn, hr⟩ := h.exists_index hv hvP
  obtain rfl : n = 2 + 1 := by omega
  obtain ⟨⟨⟨a, s, r, hsr, h2⟩, h3⟩, h4⟩ := h.mem_of_le hv (by omega) hvP
  refine ⟨⟨⟨⟨a, s, r, ⟨hsr.1, mem_Ioi.2 (lt_of_le_of_ne hsr.2 fun h5 => ?_)⟩, h2⟩, h3⟩, h4⟩, hr⟩
  have := h.add_two_le hp hp' hT hJ hv
    ⟨⟨⟨a, s, r, ⟨Ioo_subset_Icc_self hsr.1, h5.symm⟩, h2⟩, h3⟩, h4⟩
  omega

variable (hf : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst)) {W : Type*} [MetricSpace W]
  {e : X × PlanePair → W} (he : Topology.IsInducing e)
  (hL : ∀ q ∈ Tα ∪ Tβ, ¬(q.1 ∈ O ∧ f q.1 = 0)) (h0 : 0 < s₀) (h1 : s₁ < 1)
  (hc : ∀ x ∈ Tα ∩ Tβ, ∀ z ∈ Tα ∩ Tβ, HasChains Tα Tβ A e x z
    (bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩ {u | IsDiscBetween Tα Tβ A x z u}))
include hf he hL h0 h1 hc

/-- The limits of the discs with a residue larger than `δ`. -/
theorem hasLimits : HasLimits Tα Tβ A e deg 1 (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ))
    (bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ))
      {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)} :=
  have hP := Set.prod_mono Ioo_subset_Icc_self (Ioi_subset_Ici_self (a := δ))
  hasLimits_bigonSections hf hJ.1 he hL hP (isClosed_Icc.prod isClosed_Ici) (fun _ hp => hp.1) h0 h1
    (fun x hx z hz u hu => hc x hx z hz u fun n => ⟨bigonSections_mono hP (hu n).1, (hu n).2⟩)
      (fun _ _ _ => h.add_one_le hp hp' hT hJ) fun _ _ _ hv hb hv0 hvn =>
        (h.exists_index_corner hv hb hv0 hvn).1

/-- The limits of the discs with the residue `δ`. -/
theorem hasLimits_residue : HasLimits Tα Tβ A e deg 2 (bigonSections O f τ (Ioo s₀ s₁ ×ˢ {δ}))
    (bigonSections O f τ (Icc s₀ s₁ ×ˢ {δ}))
      {v | (∃ b, ∀ z, (v z).2 = corners (true, b)) ∧ ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)} :=
  hasLimits_bigonSections hf hJ.1 he hL (prod_mono Ioo_subset_Icc_self subset_rfl)
    (isClosed_Icc.prod isClosed_singleton) (fun _ hp => hp.1) h0 h1
      (fun x hx z hz u hu => hc x hx z hz u fun n => ⟨bigonSections_mono (prod_mono
        Ioo_subset_Icc_self (singleton_subset_iff.2 self_mem_Ici)) (hu n).1, (hu n).2⟩)
          (fun _ _ _ => h.add_two_le hp hp' hT hJ) fun _ _ _ hv hb hv0 hvn =>
            (h.exists_index_corner hv hb hv0 hvn).1

end Limits

end HasRegularSections

section Suspension

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O' : Set (X × PlanePair)} {F : ℝ → X → X}
  {L₀ L₁ : Set X} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The common points over the corners of the bigon. -/
theorem exists_cornersEquiv (hx : x.1.2 = corners (true, false))
    (hz : z.1.2 = corners (true, true)) : (∃ x', cornersEquiv F L₀ L₁ (.inr (.inl x')) = x) ∧
      ∃ z', cornersEquiv F L₀ L₁ (.inr (.inr z')) = z := by
  have key : ∀ i b, (cornersEquiv F L₀ L₁ i).1.2 = corners b → blockCorner i = b := fun i b h =>
    Prod.ext (corner_injective (congrArg Prod.fst h)) (corner_injective (congrArg Prod.snd h))
  obtain ⟨i, rfl⟩ := (cornersEquiv F L₀ L₁).surjective x
  obtain ⟨j, rfl⟩ := (cornersEquiv F L₀ L₁).surjective z
  have h1 := key i _ hx
  have h2 := key j _ hz
  rcases i with (i | i) | i | i <;> rcases j with (j | j) | j | j <;>
    simp [blockCorner] at h1 h2 ⊢

variable (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
  (hO : Disjoint (Prod.fst ⁻¹' O) O')
  (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))
include hA hf hO hL

/-- The discs over the bigon itself are cut out by the three conditions. -/
theorem IsSuspension.isCutOut_bigonSections {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z) :
    IsCutOut A φ (sectionConditions O f τ) (bigonSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) := by
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hA.isAlmostComplexPath x.2 z.2 (φ := φ)
  rcases Set.eq_empty_or_nonempty (bigonSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) with
    h0 | ⟨u, ⟨-, hu⟩, huM⟩
  · rw [h0]
    exact ⟨empty_subset _, fun w hw => hw.elim, fun w hw => hw.elim⟩
  · have hxz := hu.eq_corners_of_isWhitneyDisk (hM.1 huM).1.isWhitneyDisk
    obtain ⟨⟨x, rfl⟩, z, rfl⟩ := exists_cornersEquiv hxz.1 hxz.2
    convert hA.isCutOut_poleSections hf hO ?_ ?_ τ hP using 1
    · refine subset_antisymm (fun w hw => ⟨hw.1.1, hw.2⟩) fun w hw => ⟨⟨hw.1, ?_⟩, hw.2⟩
      have h1 := hA.isOverBigon (hM.1 hw.2).1 hxz.1 hxz.2
      rwa [show bigonTime w = 0 from hw.1.2] at h1
    · exact hL _ (.inl (cornersEquiv F L₀ L₁ (.inr (.inl x))).2.1)
    · exact hL _ (.inl (cornersEquiv F L₀ L₁ (.inr (.inr z))).2.1)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {deg : X × PlanePair → ℤ} {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)}
  (h : HasRegularSections p A (restingSet L₀) (movingSet F L₁) deg O f τ δ s₀ s₁) (hp : 2 < p)
  (hp' : p ≠ ⊤) (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
include h hp hp' hα hβ hT hJ hF

namespace HasRegularSections

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- The three conditions at a disc with a larger residue are transverse, and near this disc and a
disc without pole that follows or precedes it they are the same mean. -/
theorem exists_isGermBefore {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    (he : Topology.IsEmbedding e) {u v : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z}
    (hu : u ∈ bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hv : ∀ z, ¬((v z).1 ∈ O ∧ f (v z).1 = 0)) {M S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hM : ∀ w ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w ∧
      (w ∈ poleSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ↔ w ∈ S)) :
    ∃ g : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁)
        _ _ φ) (sectionConditions O f τ) u ∧
      g.IsRegularAt p (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z u ∧
      g.IsGermBefore e M (sectionConditions O f τ) S u v ∧
      g.IsGermAfter e M (sectionConditions O f τ) S v u := by
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  have hM' := fun {u} => mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hud := (hM'.1 hu.2).1
  obtain ⟨hb, ht⟩ := hud.notMem_ends hL
  obtain ⟨g, hoff, hlev⟩ := hA.exists_isGermOff_level hf hO (isOpen_Ioo.prod isOpen_Ioi)
    hud.isHolomorphicDisk hu.1.1 fun q hq => (hu.1.2.bigonPlace_eq hq).1
  have hg := hoff.isGermAt (isNearOff_nhds hfA.isClosed hb ht) (M := moduliSpace
    𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z φ)
      fun u hu => (hM'.1 hu).1.isHolomorphicDisk
  have hu' := bigonSections_mono (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self) hu.1
  obtain ⟨n, hn, hr⟩ := h.exists_index hud hu'
  obtain ⟨-, g', hg', hr'⟩ := h.exists_isGermAt hJ ⟨hu', hu.2⟩ hn.symm
  obtain ⟨ε, hε, h1⟩ := hoff.isGermBefore hlev he hfA.isClosed hb ht hv fun w hw => (hM w hw).1
  obtain ⟨ε', hε', h2⟩ := hoff.isGermAfter hlev he hfA.isClosed hb ht hv fun w hw => (hM w hw).1
  exact ⟨g, hg, hg'.isRegularAt hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 φ) hu.2 hr hg
    hr', ⟨ε, hε, fun b w hw hs => ⟨(h1 b w hw hs).1, (hM w hw).2.symm.trans (h1 b w hw hs).2⟩⟩,
    ⟨ε', hε', fun b w hw hs => ⟨(h2 b w hw hs).1, (hM w hw).2.symm.trans (h2 b w hw hs).2⟩⟩⟩

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)}

omit hA hf hO hL hα hβ hF in
/-- The number of conditions is determined by the degrees. -/
theorem add_two_eq {P : Set (ℝ × ℝ)} (hP : P ⊆ Icc s₀ s₁ ×ˢ Ici δ) {k : ℕ}
    {G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin k → ℝ}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} {w}
    (hw : w ∈ bigonSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    (hs : cutSign o A φ G w ≠ 0) : deg x - deg z + 2 = k := by
  obtain ⟨n, hn, hr⟩ := h.exists_index ((mem_moduliSpace_iff hJ.1 x.2 z.2).1 hw.2).1
    (bigonSections_mono hP hw.1)
  rw [← hn, hr.eq_of_cutSign_ne_zero hp hp' hT hJ hw.2 hs]

omit hA hf hO hL hα hβ hF in
/-- There are no discs to count if the number of conditions does not fit the degrees. -/
theorem cutCount_eq_zero {P : Set (ℝ × ℝ)} (hP : P ⊆ Icc s₀ s₁ ×ˢ Ici δ) {k : ℕ}
    (G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin k → ℝ) (hxz : deg x - deg z + 2 ≠ k) :
    cutCount o A G (bigonSections O f τ P) x z = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => finsum_mem_eq_zero_of_forall_eq_zero fun _ hw =>
    by_contra fun hs => hxz (h.add_two_eq hp hp' hT hJ hP hw hs)

variable {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
  (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥) (h0 : 0 < s₀) (h1 : s₁ < 1)
  (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
    HasChains (restingSet L₀) (movingSet F L₁) A e x z (bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∩
      {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))
include he h0 h1 hc

/-- The discs with a larger residue that the three conditions isolate are finitely many. -/
theorem finite_signedDiscs : Finite (SignedDiscs o A (sectionConditions O f τ)
    (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x z) := by
  have hP := Set.prod_mono (Ioo_subset_Icc_self (a := s₀) (b := s₁)) (Ioi_subset_Ici_self (a := δ))
  refine (h.hasLimits hp hp' hT hJ (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO)
    he.isInducing hL h0 h1 hc).finite_signedDiscs hJ one_pos he hT (fun φ w hw hs => ?_)
      (fun v hv hxz hvd => (h.mem_of_sub_eq_one hp hp' hT hJ hvd hv hxz).1) fun φ hxz w hw => ?_
  · have := h.add_two_eq hp hp' hT hJ hP hw hs
    omega
  · obtain ⟨hr, g, hg, hg'⟩ := h.exists_isGermAt (k := 2 + 1) hJ ⟨bigonSections_mono hP hw.1, hw.2⟩
      (by omega)
    exact (hA.isCutOut_bigonSections hf hO hL (isOpen_Ioo.prod isOpen_Ioi) φ).eventually_eq hp hp'
      hα hβ hT hJ hF hw hr hg hg'

/-- The discs with the residue `δ` whose degree falls by two are finitely many. -/
theorem finite_residue (hxz : deg x - deg z = 2) : (bigonSections O f τ (Ioo s₀ s₁ ×ˢ {δ}) ∩
    {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}).Finite := by
  have hres := setOf_bigonSections (O := O) (f := f) (τ := τ) (Ioo s₀ s₁) univ {δ}
  rw [univ_inter] at hres
  have hδ : Icc s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ Ici δ :=
    prod_mono subset_rfl (singleton_subset_iff.2 self_mem_Ici)
  have hδ' : Ioo s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ {δ} := prod_mono Ioo_subset_Icc_self subset_rfl
  refine (h.hasLimits_residue hp hp' hT hJ (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO)
    he.isInducing hL h0 h1 hc).finite_discs hJ two_pos he hT hxz (fun v hv hvd => ?_)
      fun φ w hw => ?_
  · have h2 := setOf_bigonSections (O := O) (f := f) (τ := τ) (Icc s₀ s₁) univ {δ}
    rw [univ_inter] at h2
    exact hres.subset ⟨bigonSections_mono (prod_mono subset_rfl (subset_univ _))
      (h.mem_of_le hvd hxz.le (bigonSections_mono hδ hv)), (h2.superset hv).2⟩
  · have h2 := (hA.isCutOut_bigonSections (τ := τ) hf hO hL (isOpen_Ioo.prod isOpen_univ)
      φ).setOf_eq (f := fun u (_ : Fin 1) => sectionResidue O f u) (c := fun _ => δ)
        fun w hw hwδ => (h.exists_isRegularAt_residue w ⟨bigonSections_mono hδ' (hres.subset
          ⟨hw.1, congrFun hwδ 0⟩), hw.2⟩).imp fun h hh => hh.1
    rw [← hres] at hw ⊢
    obtain ⟨g, hg, hr⟩ := h.exists_isRegularAt_residue w ⟨bigonSections_mono hδ' (hres.subset hw.1),
      hw.2⟩
    convert h2.eventually_eq hp hp' hα hβ hT hJ hF ⟨⟨hw.1.1, hw.2⟩, funext fun _ => hw.1.2⟩
      (h.exists_isGermAt hJ ⟨bigonSections_mono (hδ'.trans hδ) (hres.subset hw.1), hw.2⟩
        (by rw [hxz]; rfl)).1 hg hr using 2
    ext u
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, funext fun _ => h.1.2⟩,
      fun h => ⟨⟨h.1.1, congrFun h.2 0⟩, h.1.2⟩⟩

include h𝒥 in
/-- **The sum formula.**  Let `b` be the signed numbers of the discs over the bigon itself with one
pole on the segment and a residue larger than `δ`, and `d` those of the rigid discs.  Then
`d b + b d` is minus the signed number of the discs with the residue `δ`. -/
theorem sum_signedCount_mul_add [SecondCountableTopology X]
    [Fintype ↥(restingSet L₀ ∩ movingSet F L₁)]
    (hor : ∀ x y, Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x y))
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :
    ∑ y, o.signedCount A x y (fun _ => deg x - deg y = 1) *
        cutCount o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) y z +
      ∑ y, cutCount o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)) x y *
        o.signedCount A y z (fun _ => deg y - deg z = 1) =
      -cutCount o A (fun u => Fin.append (sectionConditions O f τ u)
        fun _ : Fin 1 => sectionResidue O f u) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z := by
  have hfA := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  have hM := fun {u} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}
    {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hP := fun {Q : Set ℝ} => prod_mono (Ioo_subset_Icc_self (a := s₀) (b := s₁)) (subset_refl Q)
  have hδ : Icc s₀ s₁ ×ˢ {δ} ⊆ Icc s₀ s₁ ×ˢ Ici δ :=
    prod_mono subset_rfl (singleton_subset_iff.2 self_mem_Ici)
  have hδ' : Icc s₀ s₁ ×ˢ Ioi δ ⊆ Icc s₀ s₁ ×ˢ Ici δ := prod_mono subset_rfl Ioi_subset_Ici_self
  by_cases hxz : deg x - deg z = 2
  swap
  · have h3 : ∀ {x y : ↥(restingSet L₀ ∩ movingSet F L₁)}, ¬deg x - deg y = 1 →
        o.signedCount A x y (fun _ => deg x - deg y = 1) = 0 := fun hxy =>
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg hxy
    have h4 := fun {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (hxz : ¬deg x - deg z = 1) =>
      h.cutCount_eq_zero hp hp' hT hJ (o := o) (x := x) (z := z) (hP.trans hδ')
        (sectionConditions O f τ) (by omega)
    rw [Finset.sum_eq_zero fun y _ => ?_, Finset.sum_eq_zero fun y _ => ?_,
      h.cutCount_eq_zero hp hp' hT hJ (hP.trans hδ) _ (by omega), add_zero, neg_zero]
    · by_cases hxy : deg x - deg y = 1
      · exact mul_eq_zero_of_right _ (h3 (by omega))
      · exact mul_eq_zero_of_left (h4 hxy) _
    · by_cases hxy : deg x - deg y = 1
      · exact mul_eq_zero_of_right _ (h4 (by omega))
      · exact mul_eq_zero_of_left (h3 hxy) _
  have hres := fun Q => (setOf_bigonSections (O := O) (f := f) (τ := τ) (Ioo s₀ s₁) univ Q).trans
    (by rw [univ_inter])
  set S := bigonSections O f τ (Ioo s₀ s₁ ×ˢ univ)
  have hS₁ : {u ∈ S | δ < sectionResidue O f u} = bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) :=
    hres (Ioi δ)
  have hS₂ : {u ∈ S | sectionResidue O f u = δ} = bigonSections O f τ (Ioo s₀ s₁ ×ˢ {δ}) :=
    hres {δ}
  have hsec : ∀ χ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z,
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ χ,
        IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w ∧
          (w ∈ poleSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ) ↔
            w ∈ {u ∈ S | δ < sectionResidue O f u}) := by
    refine fun χ w hw => ⟨(hM.1 hw).1.isHolomorphicDisk, hS₁ ▸ ⟨fun h2 => ⟨h2, ?_⟩, And.left⟩⟩
    have h3 := hA.isOverBigon (hM.1 hw).1 hx hz
    rwa [show bigonTime w = 0 from h2.2] at h3
  have key := sum_signedCount_mul_cutCount_sub (o := o) (x := x) (z := z) (e := e)
    (G := sectionConditions O f τ) (S := S) (f := sectionResidue O f) (δ := δ)
    (P := fun x y _ => deg x - deg y = 1) hp hp' hα hβ hT hJ hF he h𝒥
    (fun x y φ h1 h2 => by simp [h2] at h1) (fun w hw => hw.2.exists_ne) hor (fun x z => by
      rw [hS₁]
      exact h.finite_signedDiscs hA hf hO hL hp hp' hα hβ hT hJ hF he h0 h1 hc) (fun χ => by
        rw [hS₂]
        exact (h.finite_residue hA hf hO hL hp hp' hα hβ hT hJ hF he h0 h1 hc hxz).subset
          fun u hu => ⟨hu.1, (hM.1 hu.2).1⟩)
    (hA.isCutOut_bigonSections hf hO hL (isOpen_Ioo.prod isOpen_univ)) ?_
    (fun χ w hw hwδ => h.exists_isGermAt hJ ⟨bigonSections_mono hP ((hres (Ici δ)).subset
      ⟨hw.1, hwδ⟩), hw.2⟩ (by rw [hxz]; rfl)) (fun χ w hw hwδ => h.exists_isRegularAt_residue w
        ⟨bigonSections_mono hP ((hres {δ}).subset ⟨hw.1, hwδ⟩), hw.2⟩) ?_ ?_ ?_
  · rw [hS₁, hS₂] at key
    rw [← key]
    ring
  · exact fun χ w hw => continuousWithinAt_sectionResidue hfA hJ.1 hw.1.1 hw.2
      (fun u hu => (hM.1 hu).1.isHolomorphicDisk) (isNearOff_nhds hfA.isClosed
        ((hM.1 hw.2).1.notMem_ends hL).1 ((hM.1 hw.2).1.notMem_ends hL).2)
  · intro y φ ψ u v huv
    obtain ⟨g, h2, h3, h4, -⟩ := h.exists_isGermBefore hA hf hO hL hp hp' hα hβ hT hJ hF he
      (hS₁ ▸ huv.mem_left) (h.notMem_zeros (hM.1 huv.mem_right).1 huv.prop huv.regular_right)
        (hsec _)
    exact ⟨g, h2, h3, h4⟩
  · intro y φ ψ u v huv
    obtain ⟨g, h2, h3, -, h4⟩ := h.exists_isGermBefore hA hf hO hL hp hp' hα hβ hT hJ hF he
      (hS₁ ▸ huv.mem_right) (h.notMem_zeros (hM.1 huv.mem_left).1 huv.prop huv.regular_left)
        (hsec _)
    exact ⟨g, h2, h3, h4⟩
  · intro χ
    rw [hS₁]
    intro w
    obtain ⟨j, hj, ⟨w', hw', hlim⟩ | h2⟩ := (h.hasLimits hp hp' hT hJ hfA he.isInducing hL h0 h1
      hc).exists_subseq hJ one_pos he hT (k := 2 + 1) (p := p) (R := fun x y _ => deg x - deg y = 1)
        (fun y y' v hv hvd => h.mem_of_sub_eq_one hp hp' hT hJ hvd hv)
          (fun y y' v hv hvQ hvn hyy => by
            obtain ⟨-, n, hn, hr⟩ := h.exists_index_corner hv hvQ.1 hvQ.2 hvn
            obtain rfl : n = 1 := by omega
            exact ⟨hr, hyy⟩) (by omega) w
    · exact ⟨j, hj, .inl ⟨w', ⟨bigonSections_mono (prod_mono subset_rfl (subset_univ _))
        (h.mem_of_le (hM.1 hw'.2).1 hxz.le hw'.1), hw'.2⟩, hlim⟩⟩
    · exact ⟨j, hj, .inr h2⟩

end HasRegularSections

end Suspension

end SeidelSmith
