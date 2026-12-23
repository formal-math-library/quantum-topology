/-
The constant twisted curves.
-/
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.DiscFamily
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountBoundary
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountedCurves
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.LevelNonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.InjectivePoints

/-!
# Constant twisted curves

Over a generator off the support of the twist there is a constant twisted curve: one trivial strip
for each of its points.  When the periodic domains that are non-negative off the support vanish, it
is the only curve of index zero from the generator to itself without chords.

## Main results

* `BorderedFloer.Isotopy.isCurve_const`: the constant curve.
* `BorderedFloer.Isotopy.movingCount_ofLower_self`: it is counted alone.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open TrivialStrip (bottom top strip)
open FloerTheory.BorderedNice Canon.Models

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {V : Set H.Surface} {x : H.Generator}

/-- **The constant curve.** -/
theorem isCurve_const (J : H.StructureFamily) (hx : ∀ a ∈ x.1, a ∉ H.twist.support) :
    H.IsCurve J x x [] {p : DiscFamily ↥x.1 | p.2 ∈ bottom} {p | p.2 ∈ top} ∅ (fun p => p.1)
      fun p => strip 1 p.2 := by
  have := (CurvePunctures.finite_generator x).to_subtype
  have hgen : ∀ {a : H.Surface}, a ∈ x.1 → a ∈ H.alphaSet ∧ a ∈ H.betaSet ∧ a ≠ H.puncture :=
    fun {a} h => ⟨(x.2.1 h).1.1, (x.2.1 h).2, (x.2.1 h).1.2⟩
  have hfix : ∀ a ∈ x.1, ∀ᶠ b in 𝓝 a, b ∉ H.twist.support := fun a ha =>
    H.twist.isClosed_support.isOpen_compl.mem_nhds (hx a ha)
  have hline : ∀ {c : ℂ}, c.re ∈ Icc (0 : ℝ) 1 → ∀ {C : Set H.Surface}, (∃! a, a ∈ x.1 ∩ C) →
      ∃! q : DiscFamily ↥x.1, q ∉ {p : DiscFamily ↥x.1 | p.2 ∈ bottom} ∪ {p | p.2 ∈ top} ∧
        strip 1 q.2 = c ∧ (q.1 : H.Surface) ∈ C := by
    rintro c hc C ⟨a, ⟨ha, haC⟩, hau⟩
    obtain ⟨q, ⟨hq, hqc⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero hc
    refine ⟨DiscFamily.mk ⟨a, ha⟩ q, ⟨hq, hqc, haC⟩, fun p ⟨hp, hpc, hpC⟩ => ?_⟩
    obtain ⟨b, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [hqu r ⟨hp, hpc⟩, show b = ⟨a, ha⟩ from Subtype.ext (hau b ⟨b.2, hpC⟩)]
  have hend : ∀ b : Bool, InjOn (fun p : DiscFamily ↥x.1 => (p.1 : H.Surface))
        {p | p.2 = CayleyDisc.pole b} ∧
      (fun p : DiscFamily ↥x.1 => (p.1 : H.Surface)) '' {p | p.2 = CayleyDisc.pole b} = x.1 := by
    refine fun b => ⟨fun p hp q hq e => ?_, subset_antisymm (image_subset_iff.2 fun p _ => p.1.2)
      fun a ha => ⟨DiscFamily.mk ⟨a, ha⟩ (CayleyDisc.pole b), rfl, rfl⟩⟩
    obtain ⟨a, r, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨c, t, rfl⟩ := DiscFamily.exists_mk_eq q
    exact DiscFamily.mk_eq_mk.2
      ⟨Subtype.ext e, (show r = _ from hp).trans (show t = _ from hq).symm⟩
  refine {
    source := ⟨inferInstance, inferInstance⟩
    punctures := ⟨?_, ?_, ?_, disjoint_empty _⟩
    continuous := ⟨DiscFamily.continuous_iff.2 fun a => continuous_const (y := (a : H.Surface)),
      DiscFamily.continuousOn_of_forall fun _ => TrivialStrip.continuousOn_strip 1⟩
    holomorphic := ?_
    strip := fun p _ => TrivialStrip.strip_re_mem 1 p.2
    boundary := ?_
    eq_puncture_iff := fun p => ⟨fun h => (hgen p.1.2).2.2 h, fun h => h.elim⟩
    tendsto := ⟨?_, ?_⟩
    asymptotic := ⟨hend true, hend false⟩
    fixed := ⟨fun p _ => (hfix p.1 p.1.2).mono fun b hb z => H.twist.bot.toFun_of_notMem z b hb,
      fun p _ => (hfix p.1 p.1.2).mono fun b hb z => H.twist.top.toFun_of_notMem z b hb⟩
    branchedCover := ⟨?_, ∅, finite_empty, fun c hc _ => ?_⟩
    monotone := fun t => ⟨fun j => hline (by simp) (x.2.2.1 j),
      fun i => hline (by simp) (x.2.2.2.1 i), fun i => ?_⟩
    avoids := ?_
    embedded := ?_
    nonempty_chords := by simp
    chords := ⟨fun i => i.elim0, fun q => q.2.elim, fun i => i.elim0,
      ⟨fun q => q.2.elim, fun q => q.2.elim, fun l => l.1.elim0⟩, fun q => q.2.elim⟩ }
  · refine ((finite_range fun b : ↥x.1 × Bool => DiscFamily.mk b.1 (CayleyDisc.pole b.2)).subset
      ?_)
    rintro p ((hp | hp) | hp)
    exacts [⟨(p.1, true), congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp).symm⟩,
      ⟨(p.1, false), congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp).symm⟩, hp.elim]
  · rintro p ((hp | hp) | hp)
    · rw [show p = DiscFamily.mk p.1 (CayleyDisc.pole true) from
        congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp), DiscFamily.mem_boundary_iff]
      exact CayleyDisc.norm_centre _
    · rw [show p = DiscFamily.mk p.1 (CayleyDisc.pole false) from
        congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp), DiscFamily.mem_boundary_iff]
      exact CayleyDisc.norm_centre _
    · exact hp.elim
  · refine disjoint_left.2 fun p hp hp' => ?_
    have := congrArg CayleyDisc.val ((show p.2 = _ from hp).symm.trans (show p.2 = _ from hp'))
    norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
  · intro e he
    obtain ⟨a, b, rfl⟩ := DiscFamily.exists_chart he
    intro s U W
    have hU : U = fun _ => (a : H.Surface) := funext fun z => H.twist.toFun_of_notMem _ _ (hx a a.2)
    refine ⟨hU ▸ contMDiffOn_const (c := (a : H.Surface)),
      fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
      fun z hz => ⟨?_, .inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
    have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 := by rw [hU]; exact mfderiv_const
    rw [h0]
    exact (map_zero _).symm
  · rintro p ⟨hb, -⟩
    obtain ⟨a, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.mem_boundary_iff] at hb
    exact (TrivialStrip.strip_boundary 1 ((CayleyDisc.mem_boundary_iff q).2 hb)).imp
      (fun h => ⟨h, (hgen a.2).1⟩) fun h => ⟨h, (hgen a.2).2.1⟩
  · intro p hp
    obtain ⟨a, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    exact (TrivialStrip.tendsto_strip one_pos).1 q hp
  · intro p hp
    obtain ⟨a, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    exact (TrivialStrip.tendsto_strip one_pos).2 q hp
  · intro p
    obtain ⟨a, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [DiscFamily.connectedComponent_mk]
    exact ⟨DiscFamily.mk a (CayleyDisc.pole true), mem_range_self _, rfl⟩
  · obtain ⟨q, ⟨hq, hqc⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (Ioo_subset_Icc_self hc)
    rw [show {p : DiscFamily ↥x.1 | p ∉ {p : DiscFamily ↥x.1 | p.2 ∈ bottom} ∪ {p | p.2 ∈ top} ∧
        strip 1 p.2 = c} = range fun a => DiscFamily.mk a q from subset_antisymm
          (fun p hp => ⟨p.1, congrArg (DiscFamily.mk p.1) (hqu p.2 hp).symm⟩)
          (range_subset_iff.2 fun a => ⟨hq, hqc⟩),
      ncard_range_of_injective fun a b e => (DiscFamily.mk_eq_mk.1 e).1, Nat.card_coe_set_eq,
      CurveProjection.ncard_generator]
  · rintro p ⟨hp, hpc, hpi⟩ q ⟨hq, hqc, hqi⟩
    obtain ⟨a, r, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨b, t, rfl⟩ := DiscFamily.exists_mk_eq q
    exact DiscFamily.mk_eq_mk.2 ⟨Subtype.ext (x.2.2.2.2 i ⟨a.2, hpi⟩ ⟨b.2, hqi⟩),
      TrivialStrip.injOn_strip one_ne_zero (fun h => hp (.inl h)) (fun h => hq (.inl h))
        (hpc.trans hqc.symm)⟩
  · exact fun p hp => (DomainFiniteness.baseRay_subset _ hp).2 (hgen p.1.2).1
  · rintro p hp q hq e
    obtain ⟨a, r, rfl⟩ := DiscFamily.exists_mk_eq p
    obtain ⟨b, t, rfl⟩ := DiscFamily.exists_mk_eq q
    exact DiscFamily.mk_eq_mk.2 ⟨Subtype.ext (congrArg Prod.fst e),
      TrivialStrip.injOn_strip one_ne_zero (fun h => hp (.inl h)) (fun h => hq (.inl h))
        (congrArg Prod.snd e)⟩

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- A curve that is constant near its punctures at `-∞` is constant. -/
theorem points_of_eventually_const
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : Strips.IsTautological H.1 Pm Pp u v w) (hev : ∀ q ∈ Pm, ∀ᶠ r in 𝓝 q, u r = u q)
    (z : Metric.closedBall (0 : ℂ) 1) :
    (SymmetricProductSpace.points (w z)).Nodup ∧
      ∀ a, a ∈ SymmetricProductSpace.points (w z) ↔ a ∈ x.1 := by
  obtain ⟨_, _⟩ := h.source
  obtain ⟨w', hw', -, -, hend, -⟩ := h.exists_isTautological
  obtain rfl := hw.unique hw'
  have hI : -Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hz : w z = w ⟨-Complex.I, hI⟩ := by
    by_contra hne
    obtain ⟨q, hq, hq'⟩ := h.exists_not_eventually_const hJ hw ⟨_, _, hne⟩
    exact hq' (hev q hq)
  rwa [diskExtension, dif_pos hI, ← hz] at hend

/-- A twisted curve without multiplicities off the support is constant near its punctures. -/
theorem eventually_const_of_isDomain
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {n : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n)
    (h0 : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 0) {q : X} (hq : q ∈ Pm) :
    ∀ᶠ r in 𝓝 q, u r = u q := by
  obtain ⟨_, _⟩ := h.source
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set C := H.alphaSet ∪ H.betaSet ∪ H.twist.support
  set m := H.moving Pm Pp u v
  have hin : IsInsideCurve (S := H.Surface) J Pm Pp C m v := h.isInsideCurve hJ
  have hC : IsClosed C := ((DomainFiniteness.isClosed_alphaSet H.1).union
    (DomainFiniteness.isClosed_betaSet H.1)).union H.twist.isClosed_support
  have hmq : m q = u q := TwistedDiagram.moving_of_mem (.inl hq)
  by_contra hne
  have hne' : ¬∀ᶠ r in 𝓝 q, m r = m q := fun h' => hne (by
    filter_upwards [h', h.moving_eventually_eq (.inl hq)] with r h1 h2
    rw [← h2, ← hmq, ← h1])
  obtain ⟨hinj, hdouble, hint⟩ := h.moving_facts (V := ∅) (by simp)
  have hqC : m q ∉ closure (interior C) := by
    have := hint q hq
    rwa [TwistedDiagram.boundSet, closure_empty, union_empty] at this
  obtain ⟨O, -, -, ⟨p, hp⟩, hO⟩ :=
    hin.exists_isOpen_injective hinj hdouble hC hq hqC hne' univ_mem
  obtain ⟨-, hpC, -, hmap, -⟩ := hO p hp
  obtain ⟨B, hB, hBn⟩ := Adjunction.exists_countable_ncard h hJ hn
  have hnhds : m '' univ ∩ Cᶜ ∈ 𝓝 (m p) :=
    inter_mem (hmap ▸ image_mem_map univ_mem) (hC.isOpen_compl.mem_nhds hpC)
  obtain ⟨b, hb, hbB⟩ := Strips.Adjunction.exists_notMem_of_countable isOpen_interior
    (mem_interior_iff_mem_nhds.2 hnhds) hB
  obtain ⟨⟨r, -, hrb⟩, hbC⟩ := interior_subset hb
  have hbT : ∀ z, H.twist z b = b := fun z => H.twist.toFun_of_notMem z b fun hh => hbC (.inr hh)
  have hmem : ∀ t, m t = b ↔ u t = b := fun t => by
    by_cases ht : t ∈ Pm ∪ Pp
    · rw [show m t = u t from TwistedDiagram.moving_of_mem ht]
    · rw [show m t = H.twist (v t) (u t) from TwistedDiagram.moving_of_notMem ht]
      exact ⟨fun e => by rw [← H.twist.inv_toFun (v t) (u t), e, ← hbT (v t), H.twist.inv_toFun,
        hbT], fun e => by rw [e, hbT]⟩
  have hfin : (u ⁻¹' {b}).Finite := (hin.finite_fibre hbC).subset fun t ht => (hmem t).2 ht
  have hcard := hBn b fun hh => hh.elim hbC hbB
  rw [h0 b fun hh => hbC (.inl hh), eq_comm, Nat.cast_eq_zero, ncard_eq_zero hfin] at hcard
  exact hcard.le (show r ∈ u ⁻¹' {b} from (hmem r).1 hrb)

end

/-- The constant curve has no multiplicities. -/
theorem exists_mem_tautMaps_zero
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hx : ∀ a ∈ x.1, a ∉ H.twist.support) : ∃ w, w ∈ tautMaps H J x x 0 [] := by
  have h := isCurve_const J hx
  obtain ⟨w, hw, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  have hpts := points_of_eventually_const hJ (isSimpleCurve_of_isCurve h) hw fun p _ => by
    filter_upwards [(DiscFamily.isOpenEmbedding_mk p.1).isOpen_range.mem_nhds ⟨p.2, rfl⟩] with r hr
    obtain ⟨q, rfl⟩ := hr
    rfl
  refine ⟨w, fun a ha => hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
    mk_fibres (MultiplicityUnique.continuousOn_diskExtension w) fun z hz p hp i hi => ?_,
    _, _, _, _, _, _, _, _, h, hw⟩
  rw [diskExtension, dif_pos hz] at hp
  have hmem := ((hpts ⟨z, hz⟩).2 a).1 (hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩)
  exact ha (.inl (x.2.1 hmem).1.1)

/-- **The constant curve is counted alone.** -/
theorem movingCount_self (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    (hx : ∀ a ∈ x.1, a ∉ H.twist.support) : movingCount J x x [] = 1 := by
  obtain ⟨w, hw⟩ := exists_mem_tautMaps_zero hJ hx
  have hd := isChordDomain_of_mem_tautMaps hV hJ hw
  have hi : H.embeddedIndex x x 0 [] = 0 := by
    have := hd.embeddedIndex_add hd
    rwa [add_zero, List.append_nil, left_eq_add] at this
  have key : ∀ w' ∈ countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x x [], ∀ z,
      (SymmetricProductSpace.points (w' z)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (w' z) ↔ a ∈ x.1 := by
    rintro w' ⟨n, -, hw'⟩
    have hn := isChordDomain_of_mem_tautMaps hV hJ hw'
    have hn0 : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 0 := by
      have hs := hd.isPeriodicDomain_sub hn
      rw [sub_zero] at hs
      exact hadm n hs (fun a ha => hd.eq_of_mem_endChart hn ha) fun a ha =>
        nonneg_of_mem_tautMaps hJ hw' ha
    obtain ⟨hwn, X, _, _, Pm, Pp, E, u, v, h, ht⟩ := hw'
    have hs := isSimpleCurve_of_isCurve h
    exact points_of_eventually_const hJ hs ht fun q hq =>
      eventually_const_of_isDomain hJ hs ⟨w', ht, hwn⟩ hn0 hq
  rw [movingCount, show countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x x [] = {w} from
    eq_singleton_iff_unique_mem.2 ⟨⟨0, hi, hw⟩, fun w' hw' => ContinuousMap.ext fun z =>
      SymmetricProductSpace.ext ?_⟩, ncard_singleton, Nat.cast_one]
  have h1 := key w' hw' z
  have h2 := key w ⟨0, hi, hw⟩ z
  exact (Multiset.Nodup.ext h1.1 h2.1).2 fun a => (h1.2 a).trans (h2.2 a).symm

/-- One curve is counted from a generator of the lower diagram to itself. -/
theorem movingCount_ofLower_self (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    (x : H.lower.Generator) : movingCount J (H.ofLower x) (H.ofLower x) [] = 1 :=
  movingCount_self hV hJ hadm fun _ ha =>
    disjoint_left.1 (TwistedDiagram.isGenerator_lower_iff.1 x.2).2 ha

end BorderedFloer.Isotopy
