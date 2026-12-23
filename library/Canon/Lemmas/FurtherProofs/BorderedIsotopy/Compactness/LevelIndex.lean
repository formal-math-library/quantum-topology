/-
The index and the ramification of late twisted curves over the levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LevelSystem
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitIndex

/-!
# The index over levels

By the adjunction the index of a simple twisted curve is the Euler measure and half the Maslov
number of its class, the ramification over the open strip, twice the defect and the number of levels
added.  The first two add over consecutive levels.  Near the points that count in a level the late
curves are exactly as ramified as the level and twice its defect; these discs drift apart with the
levels, so what remains of the ramification of a late curve is the excess.

## Main results

* `BorderedFloer.Isotopy.IsLevelSystem.exists_levelIndex`: index and ramification over the levels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace AlgebraicTopology
  FloerAnalysis BorderedFloer.IndexAdditivity BorderedFloer.Strips.Adjunction
  BorderedFloer.Isotopy.Adjunction

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {N : Set H.Surface} {V : H.Surface → ℂ} {x y : H.Generator}

/-- An angular field of the diagram is one at each stage. -/
theorem IsAngularField.stage (hV : IsAngularField H V) (o : Ordering) :
    IsAngularField (H.stage o) V :=
  ⟨hV.toIsAngularField, fun a ha => by
    cases o with
    | lt => exact hV.ne_zero_support a ha
    | eq => exact hV.ne_zero_support a ha
    | gt => exact absurd ha (notMem_empty a)⟩

namespace IsLevelSystem

variable {M : ℕ} {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {L : ℕ}
  {i₀ : Fin L} {Q : Fin (L + 1) → SymmetricProductSpace H.Surface H.genus}
  {W : Fin L → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin L → Set ℂ}
  {c : ℕ → Fin L → ℝ} {z : Fin (L + 1) → H.Generator} {Xl : Fin L → Type}
  [∀ l, TopologicalSpace (Xl l)] [∀ l, ChartedSpace (EuclideanHalfSpace 2) (Xl l)]
  {ρl : Fin L → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pml Ppl El : ∀ l, Set (Xl l)}
  {ul : ∀ l, Xl l → H.Surface} {vl : ∀ l, Xl l → ℂ}
  {wW : Fin L → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {nl : Fin L → H.Surface → ℤ} {n₀ : H.Surface → ℤ}

/-- **Index and ramification over the levels.**  Late curves of the class summed over the levels
are at least as ramified as the levels, twice their defects added, and their index exceeds that
of the levels less twice the defects by the levels lost and the ramification lost.  Outside small
discs about the points counting in the levels, moved with them, exactly the excess is left. -/
theorem exists_levelIndex (h : IsLevelSystem H J M e x y w i₀ Q W B c) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hz : ∀ j a, a ∈ points (Q j) ↔ a ∈ (z j).1)
    (hs : ∀ l, IsSimpleCurve (H.stage (compare l i₀)) J (z l.castSucc) (z l.succ) (ρl l) (Pml l)
      (Ppl l) (El l) (ul l) (vl l))
    (hwW : ∀ l, IsTautological H.1 (Pml l) (Ppl l) (ul l) (vl l) (wW l))
    (hW : ∀ l, ∀ p ∈ closedStrip, stripForm (wW l) p = W l p)
    (hn : ∀ l, H.IsDomain (Pml l) (Ppl l) (ul l) (vl l) (nl l))
    (hsum : EqOn n₀ (∑ l, nl l) (H.alphaSet ∪ H.betaSet)ᶜ) :
    ∃ (δ : Fin L → ℕ) (C : Fin L → Finset ℂ),
      (∀ l, δ l = 0 ↔ InjOn (fun q => (ul l q, vl l q)) (Pml l ∪ Ppl l ∪ El l)ᶜ ∧
        ∀ a : ℂ, a.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver
          (fun q => (H.stage (compare l i₀)).twist (vl l q) (ul l q)) (vl l) a) ∧
      (∀ l, ∀ d ∈ C l, d.re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ᶠ j in atTop, ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
        (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (Pm' Pp' E' : Set Y) (u' : Y → H.Surface) (v' : Y → ℂ),
        H.IsCurve J x y ρs' Pm' Pp' E' u' v' → H.IsDomain Pm' Pp' u' v' n₀ →
        IsTautological H.1 Pm' Pp' u' v' (w j) →
        ∑ l, (ramification H.1 (Pml l) (Ppl l) (vl l) {a | a.re ∈ Ioo (0 : ℝ) 1} + 2 * δ l) ≤
            ramification H.1 Pm' Pp' v' {a | a.re ∈ Ioo (0 : ℝ) 1} ∧
          H.embeddedIndex x y n₀ ρs' -
              ∑ l, (H.embeddedIndex (z l.castSucc) (z l.succ) (nl l) (ρl l) - 2 * δ l) =
            ((ρs'.length : ℚ) - ∑ l, ((ρl l).length : ℚ)) +
              ((ramification H.1 Pm' Pp' v' {a | a.re ∈ Ioo (0 : ℝ) 1} : ℚ) -
                ∑ l, (ramification H.1 (Pml l) (Ppl l) (vl l) {a | a.re ∈ Ioo (0 : ℝ) 1} : ℚ))) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
        ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
        (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (Pm' Pp' E' : Set Y) (u' : Y → H.Surface) (v' : Y → ℂ),
        H.IsCurve J x y ρs' Pm' Pp' E' u' v' → H.IsDomain Pm' Pp' u' v' n₀ →
        IsTautological H.1 Pm' Pp' u' v' (w j) →
        ramification H.1 Pm' Pp' v' ({a | a.re ∈ Ioo (0 : ℝ) 1} \ ⋃ l, ⋃ d ∈ C l,
            {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap (a - c j l * Complex.I) ∈ ball (stripMap d) r}) +
          ∑ l, (ramification H.1 (Pml l) (Ppl l) (vl l) {a | a.re ∈ Ioo (0 : ℝ) 1} + 2 * δ l) =
          ramification H.1 Pm' Pp' v' {a | a.re ∈ Ioo (0 : ℝ) 1} := by
  classical
  have hq := fun l => (hs l).isChordDomain hN hJ (hn l)
  choose m hm using fun l => exists_quadrantSums (hq l)
  choose C δ hL hδC hid hδ hev using fun l => (h.limit l).exists_eventually_ramification_disc hN hJ
    (hV.stage _) (hs l) (hwW l) (hW l) (hn l) (hm l)
  have hCs : ∀ l, ∀ d ∈ C l, d.re ∈ Ioo (0 : ℝ) 1 := fun l => (hL l).inside
  have hx : z 0 = x := Subtype.ext (Set.ext fun a => (hz 0 a).symm.trans (h.bottom a))
  have hy : z (Fin.last L) = y :=
    Subtype.ext (Set.ext fun a => (hz _ a).symm.trans (h.top a))
  have hμ : ∀ l, H.embeddedIndex (z l.castSucc) (z l.succ) (nl l) (ρl l) - 2 * (∑ d ∈ C l, δ l d) =
      H.eulerMeasure (nl l) + (maslovNumber H.1 V (nl l) (z l.castSucc) (z l.succ) : ℚ) / 2 +
        ramification H.1 (Pml l) (Ppl l) (vl l) {a | a.re ∈ Ioo (0 : ℝ) 1} + (ρl l).length := by
    intro l
    rw [(hs l).embeddedIndex_eq_of_adjunction (D := ∑ d ∈ C l, δ l d) (hq l) (hm l)
      (by push_cast; exact hid l)]
    ring
  have hM : maslovNumber H.1 V n₀ x y =
      ∑ l, maslovNumber H.1 V (nl l) (z l.castSucc) (z l.succ) := by
    rw [← maslovNumber_sum hV.toIsAngularField z nl hsum, hx, hy]
  have he : H.eulerMeasure n₀ = ∑ l, H.eulerMeasure (nl l) := by
    have h' := hsum
    rw [← offCurves_eq] at h'
    rw [← eulerMeasure_sum]
    simp only [AnalyticBorderedDiagram.eulerMeasure, FloerAnalysis.eulerMeasure_congr h',
      hsum (H.sectorPoint_notMem _)]
  -- outside the discs exactly the excess is left
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
      (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (Pm' Pp' E' : Set Y) (u' : Y → H.Surface) (v' : Y → ℂ),
      H.IsCurve J x y ρs' Pm' Pp' E' u' v' → H.IsDomain Pm' Pp' u' v' n₀ →
      IsTautological H.1 Pm' Pp' u' v' (w j) →
      ramification H.1 Pm' Pp' v' ({a | a.re ∈ Ioo (0 : ℝ) 1} \ ⋃ l, ⋃ d ∈ C l,
          {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap (a - c j l * Complex.I) ∈ ball (stripMap d) r}) +
        ∑ l, (ramification H.1 (Pml l) (Ppl l) (vl l) {a | a.re ∈ Ioo (0 : ℝ) 1} +
          2 * ∑ d ∈ C l, δ l d) =
        ramification H.1 Pm' Pp' v' {a | a.re ∈ Ioo (0 : ℝ) 1} := by
    have e1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ l, ∀ d ∈ C l, closedBall (stripMap d) r ⊆ ball 0 1 :=
      eventually_all.2 fun l => (Finset.eventually_all _).2 fun d hd => eventually_closedBall_subset
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
          (norm_stripMap_lt (hCs l d hd).1 (hCs l d hd).2)))
    have e2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ l, ∀ d ∈ C l, ∀ d' ∈ C l, d ≠ d' →
        2 * r < dist (stripMap d) (stripMap d') := by
      refine eventually_all.2 fun l => (Finset.eventually_all _).2 fun d hd =>
        (Finset.eventually_all _).2 fun d' hd' => ?_
      by_cases heq : d = d'
      · exact Eventually.of_forall fun r hr => absurd heq hr
      · have hd0 : 0 < dist (stripMap d) (stripMap d') := dist_pos.2 fun e => heq (by
          rw [← stripInv_stripMap (Ioo_subset_Icc_self (hCs l d hd)), e,
            stripInv_stripMap (Ioo_subset_Icc_self (hCs l d' hd'))])
        exact (eventually_lt_nhds (half_pos hd0)).mono fun r hr _ => by linarith
    filter_upwards [(e1.and e2).filter_mono nhdsWithin_le_nhds,
      eventually_all.2 fun l => (Finset.eventually_all (C l)).2 fun d hd => hev l d (hCs l d hd)]
      with r ⟨hball, hsep⟩ hr
    -- the discs stay at bounded distance from their levels
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ l, ∀ d ∈ C l, ∀ a ∈ closedBall (stripMap d) r,
        |(stripInv a).im| ≤ R := by
      have hK : ∀ l, ∀ d ∈ C l, ∀ᶠ R : ℝ in atTop, ∀ a ∈ closedBall (stripMap d) r,
          |(stripInv a).im| ≤ R := fun l d hd => by
        obtain ⟨R, hR⟩ := (isCompact_closedBall (stripMap d) r).exists_bound_of_continuousOn
          (differentiableOn_stripInv.continuousOn.mono (hball l d hd))
        exact (eventually_ge_atTop R).mono fun R' hR' a ha =>
          ((Complex.abs_im_le_norm _).trans (hR a ha)).trans hR'
      exact (eventually_all.2 fun l => (Finset.eventually_all (C l)).2 (hK l)).exists
    have hgap : ∀ᶠ j in atTop, ∀ l l', l < l' → 2 * R < c j l' - c j l :=
      eventually_all.2 fun l => eventually_all.2 fun l' => by
        by_cases hll : l < l'
        · exact ((h.chain.gap l l' hll).eventually (eventually_gt_atTop _)).mono fun j hj _ => hj
        · exact Eventually.of_forall fun j hj => absurd hj hll
    filter_upwards [hgap, eventually_all.2 fun l => (Finset.eventually_all (C l)).2 (hr l)]
      with j hj hdisc Y _ _ ρs' Pm' Pp' E' u' v' hcur hn' hw'
    obtain ⟨C', hL'⟩ := exists_localCounts_of_isCurve hN hJ hV hcur hw' hn'
    set D := fun l (d : ℂ) =>
      {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap (a - c j l * Complex.I) ∈ ball (stripMap d) r}
    -- the ramification over one disc
    have hD : ∀ l, ∀ d ∈ C l, (∑ a ∈ C' with a ∈ D l d,
        (H.genus - {p | p ∉ Pm' ∪ Pp' ∧ v' p = a}.ncard)) =
        H.genus - {p | p ∉ Pml l ∪ Ppl l ∧ vl l p = d}.ncard + 2 * δ l d := fun l d hd => by
      have ht := hdisc l d hd (H.shift (-c j l)).twist (H.shift (-c j l)).connected_support
        (H.shift (-c j l)).free_below (fun a ha => hV.ne_zero_support a ha) Y x y ρs' Pm' Pp' E' u'
        _ n₀ (hcur.translate (-c j l)) (hn'.translate (isSimpleCurve_of_isCurve hcur) (-c j l))
        (by simpa using isTautological_translate hw' (-c j l))
      rw [ramification_add_mul_I, show (fun a : ℂ => a + ((-c j l : ℝ) : ℂ) * Complex.I) ⁻¹'
        {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap a ∈ ball (stripMap d) r} = D l d by
          ext a; simp [D, sub_eq_add_neg]] at ht
      rw [← hL'.ramification_eq fun a ha => ha.1, ht]
    set P := Finset.univ.sigma C
    have hdisj : (P : Set (Σ _ : Fin L, ℂ)).PairwiseDisjoint
        fun p => C'.filter fun a => a ∈ D p.1 p.2 := by
      rintro ⟨l, d⟩ hp ⟨l', d'⟩ hp' hne
      refine Finset.disjoint_left.2 fun a ha ha' => ?_
      obtain ⟨-, hare, ha1⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, -, ha2⟩ := Finset.mem_filter.1 ha'
      have hd := (Finset.mem_sigma.1 hp).2
      have hd' := (Finset.mem_sigma.1 hp').2
      rcases eq_or_ne l l' with rfl | hll
      · have h1 : dist (stripMap (a - c j l * Complex.I)) (stripMap d) < r := ha1
        have h2 : dist (stripMap (a - c j l * Complex.I)) (stripMap d') < r := ha2
        linarith [hsep l d hd d' hd' fun e => hne (by rw [e]),
          dist_triangle_left (stripMap d) (stripMap d') (stripMap (a - c j l * Complex.I))]
      · have him : ∀ l₀, ∀ d₀ ∈ C l₀, stripMap (a - c j l₀ * Complex.I) ∈ ball (stripMap d₀) r →
            |a.im - c j l₀| ≤ R := fun l₀ d₀ hd₀ hm₀ => by
          have hb := hR l₀ d₀ hd₀ _ (ball_subset_closedBall hm₀)
          rw [stripInv_stripMap (by simpa using Ioo_subset_Icc_self hare)] at hb
          simpa using hb
        have b1 := abs_le.1 (him l d hd ha1)
        have b2 := abs_le.1 (him l' d' hd' ha2)
        rcases hll.lt_or_gt with hlt | hlt <;> linarith [hj _ _ hlt, b1.1, b1.2, b2.1, b2.2]
    have hU : C'.filter (fun a => a ∈ ⋃ l, ⋃ d ∈ C l, D l d) =
        P.biUnion fun p => C'.filter fun a => a ∈ D p.1 p.2 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, P, Finset.mem_sigma, Finset.mem_univ,
        true_and, mem_iUnion, exists_prop]
      exact ⟨fun ⟨ha, l, d, hd, had⟩ => ⟨⟨l, d⟩, hd, ha, had⟩,
        fun ⟨⟨l, d⟩, hd, ha, had⟩ => ⟨ha, l, d, hd, had⟩⟩
    rw [hL'.ramification_eq sdiff_subset, hL'.ramification_eq subset_rfl,
      Finset.filter_true_of_mem (p := fun a => a ∈ {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1}) hL'.inside,
      ← Finset.sum_filter_not_add_sum_filter C' (fun a => a ∈ ⋃ l, ⋃ d ∈ C l, D l d), hU,
      Finset.sum_biUnion hdisj, Finset.sum_sigma]
    refine congrArg₂ (· + ·) (Finset.sum_congr (Finset.filter_congr fun a ha =>
      ⟨fun h => h.2, fun h => ⟨hL'.inside a ha, h⟩⟩) fun _ _ => rfl) ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hL l).ramification_eq subset_rfl,
      Finset.filter_true_of_mem (p := fun a => a ∈ {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1}) (hCs l),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (hD l)).symm
  refine ⟨fun l => ∑ d ∈ C l, δ l d, C, hδ, hCs, ?_, h3⟩
  obtain ⟨r, hr⟩ := h3.exists
  filter_upwards [hr] with j hj Y _ _ ρs' Pm' Pp' E' u' v' hcur hn' hw'
  have h3' := hj Y ρs' Pm' Pp' E' u' v' hcur hn' hw'
  refine ⟨h3' ▸ Nat.le_add_left _ _, ?_⟩
  have hd' := (isSimpleCurve_of_isCurve hcur).isChordDomain hN hJ hn'
  obtain ⟨m', hm'⟩ := exists_quadrantSums hd'
  rw [(isSimpleCurve_of_isCurve hcur).embeddedIndex_eq_of_adjunction (D := 0) hd' hm'
    (by simpa using adjunction_of_isCurve hcur hN hJ hV hn' hd' hm'), Finset.sum_congr rfl
    fun l _ => hμ l, he, hM]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_div]
  ring

end IsLevelSystem

end BorderedFloer.Isotopy
