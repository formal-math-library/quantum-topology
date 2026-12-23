/-
Filters of discs that are near a disc on bounded parts of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Append

/-!
# Discs near a disc on bounded parts of the strip

Conditions on a disc that are means over a bounded part of the strip do not see the rest of it.  The
discs near a disc in the topology of uniform convergence, and those near two discs of which one has
moved off, are near the disc on bounded parts of the strip, and they meet a closed set only there
if the disc that has moved off does not meet it.

## Main definitions

* `SeidelSmith.IsNearOff D w l`: the discs of the filter `l` are near `w` off the closed set `D`.
* `SeidelSmith.MeanCondition.IsGermOff`: a function of the discs is a mean near `w` in this sense.
* `SeidelSmith.MeanCondition.IsGermBefore`, `SeidelSmith.MeanCondition.IsGermAfter`: it is a mean
  near two discs of which one has moved off, and a set of discs is a level of it.

## Main results

* `SeidelSmith.isNearOff_nhds`: the discs near `w`.
* `SeidelSmith.exists_forall_of_isSplicedAt_later`,
  `SeidelSmith.exists_forall_of_isSplicedAt_earlier`: the discs near `w` and another disc that has
  moved off.
-/

open Set Filter Metric Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff
open FloerAnalysis.GLUB (stripCurve splice IsSplicedAt stripPointIn apply_stripPointIn)

noncomputable section

namespace SeidelSmith

variable {X : Type*} [TopologicalSpace X] {D : Set X} {v w : C(closedBall (0 : ℂ) 1, X)}
  {l : Filter C(closedBall (0 : ℂ) 1, X)}

/-- The discs of the filter `l` tend to the disc `w` on bounded parts of the strip, and off such a
part they do not meet the set `D`. -/
structure IsNearOff (D : Set X) (w : C(closedBall (0 : ℂ) 1, X))
    (l : Filter C(closedBall (0 : ℂ) 1, X)) : Prop where
  eventually_mem : ∀ q ∈ strip, ∀ U ∈ 𝓝 (stripForm w q), ∀ᶠ p in l ×ˢ 𝓝 q,
    p.2 ∈ strip → stripForm p.1 p.2 ∈ U
  eventually_notMem : ∃ R : ℝ, ∀ᶠ u in l, ∀ q ∈ strip, R < |q.2| → stripForm u q ∉ D

namespace IsNearOff

variable (h : IsNearOff D w l)
include h

/-- A property of the points of a compact part of the strip and the values of the disc there that
is stable holds for the discs nearby. -/
theorem eventually_forall {P : ℝ × ℝ → X → Prop} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ strip) (hP : ∀ q ∈ K, ∀ᶠ p in 𝓝 q ×ˢ 𝓝 (stripForm w q), p.1 ∈ K → P p.1 p.2) :
    ∀ᶠ u in l, ∀ q ∈ K, P q (stripForm u q) := by
  have h1 := hK.mem_prod_nhdsSet_of_forall (l := l)
    (s := {p | p.2 ∈ K → P p.2 (stripForm p.1 p.2)}) fun q hq => by
      obtain ⟨A, hA, U, hU, hAU⟩ := mem_prod_iff.1 (hP q hq)
      filter_upwards [h.eventually_mem q (hKs hq) U hU, prod_mem_prod univ_mem hA] with p hp hpA hpK
      exact hAU (a := (p.2, stripForm p.1 p.2)) ⟨hpA.2, hp (hKs hpK)⟩ hpK
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h1
  refine mem_of_superset hA fun u hu => ?_
  change ∀ q ∈ K, P q (stripForm u q)
  exact fun q hq => hAB (a := (u, q)) ⟨hu, subset_of_mem_nhdsSet hB hq⟩ hq

/-- If the disc maps a compact part of the strip to an open subset, so do the discs nearby. -/
theorem eventually_forall_mem {U : Set X} (hU : IsOpen U) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ strip) (hw : ∀ q ∈ K, stripForm w q ∈ U) :
    ∀ᶠ u in l, ∀ q ∈ K, stripForm u q ∈ U :=
  h.eventually_forall (P := fun _ x => x ∈ U) hK hKs fun q hq =>
    ((hU.eventually_mem (hw q hq)).prod_inr (𝓝 q)).mono fun _ hp _ => hp

/-- If the disc meets the closed subset only in an open part of the strip, so do the discs
nearby. -/
theorem eventually_forall_mem_of_mem (hD : IsClosed D) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hw : ∀ q ∈ strip, stripForm w q ∈ D → q ∈ U) :
    ∀ᶠ u in l, ∀ q ∈ strip, stripForm u q ∈ D → q ∈ U := by
  obtain ⟨R, hR⟩ := h.eventually_notMem
  have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ U) :=
    (isCompact_Icc.prod isCompact_Icc).diff hU
  filter_upwards [hR, h.eventually_forall_mem hD.isOpen_compl hK (fun q hq => ⟨hq.1.1, mem_univ _⟩)
    fun q hq hqD => hq.2 (hw q ⟨hq.1.1, mem_univ _⟩ hqD)] with u h1 h2 q hq hqD
  by_contra hqU
  rcases lt_or_ge R |q.2| with h3 | h3
  · exact h1 q hq h3 hqD
  · exact h2 q ⟨⟨hq.1, abs_le.1 h3⟩, hqU⟩ hqD

end IsNearOff

/-- **The discs near a disc** are near it off a closed set in which its ends do not lie. -/
theorem isNearOff_nhds (hD : IsClosed D) (hb : w StripPath.bottomPoint ∉ D)
    (ht : w StripPath.topPoint ∉ D) : IsNearOff D w (𝓝 w) := by
  refine ⟨fun q hq U hU => ?_, ?_⟩
  · obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
    rw [← hgu w q hq] at hU
    filter_upwards [nhds_prod_eq (x := w) (y := q) ▸ hg.continuousAt hU] with p hp hpq
    rw [← hgu p.1 p.2 hpq]
    exact hp
  · obtain ⟨K, hK, hKc, hKD⟩ := exists_mem_nhds_isCompact_mapsTo w.continuous
      (hD.isOpen_compl.mem_nhds hb)
    obtain ⟨K', hK', hKc', hKD'⟩ := exists_mem_nhds_isCompact_mapsTo w.continuous
      (hD.isOpen_compl.mem_nhds ht)
    obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom hK
    obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_top hK'
    refine ⟨max (-R) R', ?_⟩
    filter_upwards [ContinuousMap.eventually_mapsTo hKc hD.isOpen_compl hKD,
      ContinuousMap.eventually_mapsTo hKc' hD.isOpen_compl hKD'] with u h1 h2 q hq hqR
    have hval : u (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) = stripForm u q :=
      StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1⟩
    rcases lt_abs.1 hqR with h5 | h5
    · exact hval ▸ h2 (hR' _ ((le_max_right _ _).trans h5.le))
    · exact hval ▸ h1 (hR _ (by linarith [(le_max_left (-R) R').trans h5.le]))

/-- What holds in the infimum of a growing family of sets holds in one of the sets. -/
theorem exists_forall_of_eventually_biInf {α : Type*} {s : ℝ → Set α} {P : α → Prop}
    (hs : ∀ ε ε', 0 < ε → ε ≤ ε' → s ε ⊆ s ε') (h : ∀ᶠ u in ⨅ ε ∈ Ioi (0 : ℝ), 𝓟 (s ε), P u) :
    ∃ ε > 0, ∀ u ∈ s ε, P u := by
  have hd : DirectedOn (s ⁻¹'o (· ≥ ·)) (Ioi (0 : ℝ)) := fun a ha b hb => by
    have h0 : 0 < min a b := lt_min ha hb
    exact ⟨min a b, h0, hs _ _ h0 (min_le_left a b), hs _ _ h0 (min_le_right a b)⟩
  exact (hasBasis_biInf_principal hd ⟨1, mem_Ioi.2 one_pos⟩).mem_iff.1 h

section Spliced

variable {E : Type*} [MetricSpace E] {e : X → E} (he : Topology.IsEmbedding e) (hD : IsClosed D)
  (hb : w StripPath.bottomPoint ∉ D) (ht : w StripPath.topPoint ∉ D) (hv : ∀ z, v z ∉ D)
include he hD hb ht hv

/-- Discs that are uniformly near `w` on larger and larger parts of the strip, and elsewhere near
`w` or values of the disc `v`, which does not meet the closed set. -/
theorem isNearOff_of_forall_dist_le (hl : ∀ ε > 0, ∀ᶠ u in l, ∀ q ∈ strip,
    dist (e (stripForm u q)) (e (stripForm w q)) ≤ ε ∨
      ε⁻¹ / 2 ≤ |q.2| ∧ ∃ z, dist (e (stripForm u q)) (e (v z)) ≤ ε) : IsNearOff D w l := by
  refine ⟨fun q hq U hU => ?_, ?_⟩
  · rw [he.isInducing.nhds_eq_comap] at hU
    obtain ⟨δ, hδ, hδU⟩ := (nhds_basis_ball.comap e).mem_iff.1 hU
    have hG : 0 < 2 * (|q.2| + 1) + 1 := by positivity
    obtain ⟨ε, hε, hεδ, hεq⟩ : ∃ ε > 0, ε ≤ δ / 2 ∧ 2 * (|q.2| + 1) < ε⁻¹ := by
      refine ⟨min (δ / 2) (2 * (|q.2| + 1) + 1)⁻¹, by positivity, min_le_left _ _, ?_⟩
      have h1 := inv_anti₀ (by positivity) (min_le_right (δ / 2) (2 * (|q.2| + 1) + 1)⁻¹)
      rw [inv_inv] at h1
      linarith
    have hc : ContinuousWithinAt (fun q => e (stripForm w q)) strip q :=
      he.continuous.continuousAt.comp_continuousWithinAt (StripDisc.continuousOn_stripForm w q hq)
    have h2 : ∀ᶠ q' in 𝓝 q, |q'.2| < |q.2| + 1 :=
      (continuous_snd.abs.continuousAt).eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [(hl ε hε).prod_inl (𝓝 q), ((eventually_nhdsWithin_iff.1
      (hc.eventually (ball_mem_nhds _ (half_pos hδ)))).and h2).prod_inr l] with p h3 h4 hp
    refine hδU ?_
    rcases h3 p.2 hp with h5 | ⟨h5, -⟩
    · have h6 := mem_ball.1 (h4.1 hp)
      exact mem_ball.2 ((dist_triangle _ _ _).trans_lt (by linarith))
    · linarith [h4.2]
  · obtain ⟨K, hK, hKc, hKD⟩ := exists_mem_nhds_isCompact_mapsTo w.continuous
      (hD.isOpen_compl.mem_nhds hb)
    obtain ⟨K', hK', hKc', hKD'⟩ := exists_mem_nhds_isCompact_mapsTo w.continuous
      (hD.isOpen_compl.mem_nhds ht)
    obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom hK
    obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_top hK'
    obtain ⟨V, hV, hVD⟩ := he.isInducing.isOpen_iff.1 hD.isOpen_compl
    have hQ : IsCompact (e '' (w '' (K ∪ K') ∪ range v)) :=
      (((hKc.union hKc').image w.continuous).union (isCompact_range v.continuous)).image
        he.continuous
    obtain ⟨η, hη, hηV⟩ := hQ.exists_cthickening_subset_open hV (by
      rintro _ ⟨x, hx, rfl⟩
      rw [← mem_preimage, hVD]
      rcases hx with ⟨z, hz | hz, rfl⟩ | ⟨z, rfl⟩
      exacts [hKD hz, hKD' hz, hv z])
    have hnot : ∀ x y, y ∈ w '' (K ∪ K') ∪ range v → dist (e x) (e y) ≤ η → x ∉ D :=
      fun x y hy hxy => by
        have h1 : x ∈ e ⁻¹' V :=
          hηV (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem e hy) hxy)
        rwa [hVD] at h1
    refine ⟨max (-R) R', ?_⟩
    filter_upwards [hl η hη] with u hu q hq hqR
    rcases hu q hq with h1 | ⟨-, z, h1⟩
    · refine hnot _ _ (Or.inl ?_) h1
      have hval : w (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) = stripForm w q :=
        StripPath.stripArc_eq_stripForm w q.2 ⟨q.1, hq.1⟩
      refine ⟨_, ?_, hval⟩
      rcases lt_abs.1 hqR with h5 | h5
      · exact Or.inr (hR' _ ((le_max_right _ _).trans h5.le))
      · exact Or.inl (hR _ (by linarith [(le_max_left (-R) R').trans h5.le]))
    · exact hnot _ _ (Or.inr (mem_range_self z)) h1

/-- **A property of the discs near `w`** holds for the discs near `w` and the disc `v` moved to a
late time. -/
theorem exists_forall_of_isSplicedAt_later {P : C(closedBall (0 : ℂ) 1, X) → Prop}
    (hP : ∀ l, IsNearOff D w l → ∀ᶠ u in l, P u) : ∃ ε > 0, ∀ b u,
      IsSplicedAt (stripCurve e w) (stripCurve e v) ε 0 b (stripCurve e u) → P u := by
  set s : ℝ → Set C(closedBall (0 : ℂ) 1, X) := fun ε =>
    {u | ∃ b, IsSplicedAt (stripCurve e w) (stripCurve e v) ε 0 b (stripCurve e u)}
  have hl : IsNearOff D w (⨅ ε ∈ Ioi (0 : ℝ), 𝓟 (s ε)) := by
    refine isNearOff_of_forall_dist_le he hD hb ht hv fun ε hε => ?_
    refine mem_of_superset (mem_iInf_of_mem ε (mem_iInf_of_mem hε (mem_principal_self _))) ?_
    rintro u ⟨b, hb1, hb2⟩ q hq
    have h1 := hb2 ⟨q.1, hq.1⟩ q.2
    simp only [stripCurve, splice, apply_stripPointIn, zero_add, sub_zero] at h1 hb1
    split_ifs at h1 with h2
    · exact Or.inl h1
    · exact Or.inr ⟨by linarith [le_abs_self q.2], stripPointIn ⟨q.1, hq.1⟩ (q.2 - b),
        by rwa [apply_stripPointIn]⟩
  obtain ⟨ε, hε, h⟩ := exists_forall_of_eventually_biInf
    (fun ε ε' hε hle u hu => hu.imp fun b hb => hb.mono hε hle) (hP _ hl)
  exact ⟨ε, hε, fun b u hu => h u ⟨b, hu⟩⟩

/-- **A property of the discs near `w`** holds for the discs near the disc `v` moved to an early
time and `w`. -/
theorem exists_forall_of_isSplicedAt_earlier {P : C(closedBall (0 : ℂ) 1, X) → Prop}
    (hP : ∀ l, IsNearOff D w l → ∀ᶠ u in l, P u) : ∃ ε > 0, ∀ b u,
      IsSplicedAt (stripCurve e v) (stripCurve e w) ε b 0 (stripCurve e u) → P u := by
  set s : ℝ → Set C(closedBall (0 : ℂ) 1, X) := fun ε =>
    {u | ∃ b, IsSplicedAt (stripCurve e v) (stripCurve e w) ε b 0 (stripCurve e u)}
  have hl : IsNearOff D w (⨅ ε ∈ Ioi (0 : ℝ), 𝓟 (s ε)) := by
    refine isNearOff_of_forall_dist_le he hD hb ht hv fun ε hε => ?_
    refine mem_of_superset (mem_iInf_of_mem ε (mem_iInf_of_mem hε (mem_principal_self _))) ?_
    rintro u ⟨b, hb1, hb2⟩ q hq
    have h1 := hb2 ⟨q.1, hq.1⟩ q.2
    simp only [stripCurve, splice, apply_stripPointIn, add_zero, sub_zero] at h1 hb1
    split_ifs at h1 with h2
    · exact Or.inr ⟨by linarith [neg_le_abs q.2], stripPointIn ⟨q.1, hq.1⟩ (q.2 - b),
        by rwa [apply_stripPointIn]⟩
    · exact Or.inl h1
  obtain ⟨ε, hε, h⟩ := exists_forall_of_eventually_biInf
    (fun ε ε' hε hle u hu => hu.imp fun b hb => hb.mono hε hle) (hP _ hl)
  exact ⟨ε, hε, fun b u hu => h u ⟨b, hu⟩⟩

end Spliced

namespace MeanCondition

variable {d k m : ℕ} [ChartedSpace (Fin d → ℂ) X] {h : MeanCondition d X k}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}

/-- The function `G` of the holomorphic discs is the mean of `h` for all discs that are near `w` off
the set `D`. -/
def IsGermOff (h : MeanCondition d X k) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (D : Set X)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (w : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  h.IsDefinedAt (stripForm w) ∧ ∀ l, IsNearOff D w l →
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → G u = h.value (stripForm u)

/-- Conditions that are defined at a disc are defined at the discs near it. -/
theorem IsDefinedAt.eventually_isDefinedAt (hw : h.IsDefinedAt (stripForm w))
    (hl : IsNearOff D w l) : ∀ᶠ u in l, h.IsDefinedAt (stripForm u) :=
  hl.eventually_forall (P := fun q x => (q, x) ∈ h.source) h.isCompact_support
    (fun _ hq => h.support_subset_strip hq) fun q hq => by
      rw [← nhds_prod_eq]
      filter_upwards [h.isOpen_source.mem_nhds (hw q hq)] with p hp _ using hp

/-- Such a function is a mean near the disc. -/
theorem IsGermOff.isGermAt (hG : h.IsGermOff J D G w) (hw : IsNearOff D w (𝓝 w))
    {M : Set C(closedBall (0 : ℂ) 1, X)} (hM : ∀ u ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) :
    h.IsGermAt M G w := by
  refine ⟨hG.1, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hG.2 _ hw), self_mem_nhdsWithin] with u hu huM
  exact hu (hM u huM)

/-- **Functions that are means over disjoint parts** near a disc, taken together. -/
theorem IsGermOff.exists_append {g : MeanCondition d X m}
    {G' : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ} (hG : h.IsGermOff J D G w)
    (hG' : g.IsGermOff J D G' w) (hc : h.card = g.card) (hd : Disjoint h.support g.support) :
    ∃ a : MeanCondition d X (k + m), a.card = h.card ∧ a.support = h.support ∪ g.support ∧
      a.IsGermOff J D (fun u => Fin.append (G u) (G' u)) w := by
  obtain ⟨a, hac, has, ha⟩ := MeanCondition.exists_append hc hd
  refine ⟨a, hac, has, (ha w hG.1 hG'.1).1, fun l hl => ?_⟩
  filter_upwards [hG.2 l hl, hG'.2 l hl, hG.1.eventually_isDefinedAt hl,
    hG'.1.eventually_isDefinedAt hl] with u h1 h2 h3 h4 hu
  rw [(ha u h3 h4).2, h1 hu, h2 hu]

section Spliced

variable {E : Type*} [MetricSpace E] {e : X → E} {S M : Set C(closedBall (0 : ℂ) 1, X)}

/-- Near the disc `u` and a disc `v` that follows it late, the conditions `G` are the mean of `h`,
and the set `S` is a level of them. -/
def IsGermBefore (h : MeanCondition d X k) (e : X → E) (M : Set C(closedBall (0 : ℂ) 1, X))
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X))
    (u v : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ ε > 0, ∀ b : ℝ, ∀ w ∈ M, IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 b (stripCurve e w) →
    G w = h.value (stripForm w) ∧ (w ∈ S ↔ G w = G u)

/-- Near the disc `v` and a disc `u` that precedes it early, the conditions `G` are the mean of `h`,
and the set `S` is a level of them. -/
def IsGermAfter (h : MeanCondition d X k) (e : X → E) (M : Set C(closedBall (0 : ℂ) 1, X))
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X))
    (u v : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ ε > 0, ∀ b : ℝ, ∀ w ∈ M,
    IsSplicedAt (stripCurve e u) (stripCurve e v) ε (-b) 0 (stripCurve e w) →
      G w = h.value (stripForm w) ∧ (w ∈ S ↔ G w = G v)

variable (hG : h.IsGermOff J D G w) (hS : ∀ l, IsNearOff D w l →
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u → (u ∈ S ↔ G u = G w))
  (he : Topology.IsEmbedding e) (hD : IsClosed D) (hb : w StripPath.bottomPoint ∉ D)
  (ht : w StripPath.topPoint ∉ D) (hv : ∀ z, v z ∉ D)
  (hM : ∀ u ∈ M, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
include hG hS he hD hb ht hv hM

/-- Conditions of this kind near `w` and a disc that follows it late. -/
theorem IsGermOff.isGermBefore : h.IsGermBefore e M G S w v := by
  obtain ⟨ε, hε, hP⟩ := exists_forall_of_isSplicedAt_later he hD hb ht hv
    fun l hl => (hG.2 l hl).and (hS l hl)
  exact ⟨ε, hε, fun b u hu hs => ⟨(hP b u hs).1 (hM u hu), (hP b u hs).2 (hM u hu)⟩⟩

/-- Conditions of this kind near `w` and a disc that precedes it early. -/
theorem IsGermOff.isGermAfter : h.IsGermAfter e M G S v w := by
  obtain ⟨ε, hε, hP⟩ := exists_forall_of_isSplicedAt_earlier he hD hb ht hv
    fun l hl => (hG.2 l hl).and (hS l hl)
  exact ⟨ε, hε, fun b u hu hs => ⟨(hP (-b) u hs).1 (hM u hu), (hP (-b) u hs).2 (hM u hu)⟩⟩

end Spliced

end MeanCondition

end SeidelSmith
