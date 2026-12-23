/-
Classes of a diagram and of a placed connected sum with a torus.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.PlacedMap
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Stab.ModelIndex
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# Classes of a placed connected sum

The domain of a class from `x` to `x'`, continued over the torus by its value `m` at the point of
the connected sum, is that of a class from `x × {c}` to `x' × {c}`.  Less the constant `m` it
lives on regions carried biholomorphically, so the Euler measure drops by `2 m`, while each of
the two point measures gains `m` at `c`.  So the two classes have one index and one multiplicity
at the basepoints.

## Main results

* `FloerTheory.ConjugationDegree.exists_class_appendsCrossing`: the class of the connected sum.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open SymmetricProductSpace (points)
open FloerTheory.NaturalityStabilisation (notMem_disc basepoint_notMem_disc mem_newPart_source)

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **The class of the connected sum**: a class from `x` to `x'` gives one from `x × {c}` to
`x' × {c}` of the same index and the same multiplicity at the basepoints. -/
theorem exists_class_appendsCrossing (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 0 < D.genus) {x x' : D.Generator}
    {y y' : D'.Generator} (hy : K.AppendsCrossing ε h x.1 y.1)
    (hy' : K.AppendsCrossing ε h x'.1 y'.1)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x'}
    {μ n : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n) :
    ∃ ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
        (y : D'.SymProduct) y',
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) ψ μ ∧
        IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint ψ n := by
  classical
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  set P' := AnalyticBridge.pointed D' hd'
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  have : ConnectedSpace D.Surface := P.isOfType.connectedSpace
  have : CompactSpace D'.Surface := P'.isOfType.compactSpace
  have : ConnectedSpace D'.Surface := P'.isOfType.connectedSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set e := placedMap h
  set A := curveUnion (range ∘ D.lower)
  set B := curveUnion (range ∘ D.upper)
  have hcar := carriesCurves_placedMap hh
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfo : ∀ z ∉ A ∪ B, ∀ w ∈ connectedComponentIn (A ∪ B)ᶜ z, f w = f z := fun z hz w hw =>
    hf.eq_of_mem_connectedComponentIn ha.isClosed_range hb.isClosed_range hz hw
  set p := K.chart.symm 0
  set Δ := K.chart.symm '' closedBall 0 1
  have hΔ : Δ ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun q hq h' =>
    notMem_disc h' hq
  have hpΔ : p ∈ Δ := mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  have hΔC : Δ ⊆ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (K.chart.symm.continuousOn.mono K.closedBall_subset)).subset_connectedComponentIn hpΔ hΔ
  have hoffo := isOpen_offCurves ha.isClosed_range hb.isClosed_range
  have hfΔ : ∀ q ∈ Δ, f q = f p := fun q hq => hfo p (hΔ hpΔ) q (hΔC hq)
  set g := continueDomain h f (f p)
  have hcov : ∀ u : K.ConnectedSum ε, u ∈ (K.oldPart ε).target ∪ (K.newPart ε).target := fun u => by
    rw [(K.isPlumbing ε).2.2.2.2.1]
    exact mem_univ u
  -- the continuation is constant near every point off the circles
  have hgo : ∀ z ∉ curveUnion (range ∘ D'.lower) ∪ curveUnion (range ∘ D'.upper),
      ∀ᶠ w in 𝓝 z, g w = g z := by
    intro z hz
    by_cases hzt : z ∈ e.target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ e.source, e q = z :=
        ⟨_, e.map_target hzt, e.right_inv hzt⟩
      have hqo := (Sheet.mem_offCurves_iff hcar hq).2 hz
      have hN : connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q ∩
          e.source ∈ 𝓝 q :=
        inter_mem (hoffo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqo))
          (e.open_source.mem_nhds hq)
      rw [← e.map_nhds_eq hq, eventually_map]
      filter_upwards [hN] with w hw
      rw [show g (e w) = f w from continueDomain_placedMap hw.2,
        show g (e q) = f q from continueDomain_placedMap hq]
      exact hfo q hqo w hw.1
    · have hz' : h.symm z ∈ (K.newPart ε).target :=
        (hcov (h.symm z)).resolve_left fun h' => hzt h'
      have hN : h.symm ⁻¹' (K.newPart ε).target ∈ 𝓝 z :=
        ((K.newPart ε).open_target.preimage h.symm.continuous).mem_nhds hz'
      have key : ∀ w, h.symm w ∈ (K.newPart ε).target → g w = f p := fun w hw => by
        rw [← h.apply_symm_apply w, ← (K.newPart ε).right_inv hw]
        exact continueDomain_newPart hfΔ ((K.newPart ε).map_target hw)
      filter_upwards [hN] with w hw
      rw [key w hw, key z hz']
  have hgr := BP.eq_on_regions (D := P') hgo
  -- the corners
  have hfK := hf.hasCorners ha hb hab
  have hcross : ∀ q ∈ A ∩ B, q ∈ e.source ∧ ∃ Ψ : OpenPartialHomeomorph D'.Surface ℂ,
      IsStraightening 1 (e q) Ψ ∧ IsStraightening 1 q (e ≫ₕ Ψ) ∧
      (∀ z ∈ Ψ.source, (z ∈ curveUnion (range ∘ D'.lower) ↔ (Ψ z).im = 0) ∧
        (z ∈ curveUnion (range ∘ D'.upper) ↔ (Ψ z).re = 0)) ∧
      (∀ z ∈ (e ≫ₕ Ψ).source, (z ∈ A ↔ ((e ≫ₕ Ψ) z).im = 0) ∧
        (z ∈ B ↔ ((e ≫ₕ Ψ) z).re = 0)) ∧
      ∀ j, g (quadrantPoint (CornerChart.onUniv Ψ) j) =
        f (quadrantPoint (CornerChart.onUniv (e ≫ₕ Ψ)) j) := by
    intro q hq
    have hqs : q ∈ e.source := mem_placedMap_source (notMem_disc (Or.inl hq.1))
    obtain ⟨Ψ, hst, hsub, hax⟩ := BP.exists_straightening_chart P' (p := e q)
      ⟨(hcar.fst q hqs).1 hq.1, (hcar.snd q hqs).1 hq.2⟩
      ((e.isOpen_image_of_subset_source (e.open_source.inter (chartAt ℂ q).open_source)
        inter_subset_left).mem_nhds (mem_image_of_mem _ ⟨hqs, mem_chart_source ℂ q⟩))
    refine ⟨hqs, Ψ, hst, isStraightening_comap e (mdifferentiableOn_placedMap hh) hqs hst hsub,
      hax, fun z hz => ⟨(hcar.fst z hz.1).trans (hax _ hz.2).1,
        (hcar.snd z hz.1).trans (hax _ hz.2).2⟩, fun j => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hsub (Stab.quadrantPoint_onUniv_mem_source hst.target_eq j)
    show g (quadrantPoint (CornerChart.onUniv Ψ) j) =
      f (e.symm (quadrantPoint (CornerChart.onUniv Ψ) j))
    rw [← hwe, e.left_inv hw.1]
    exact continueDomain_placedMap hw.1
  have hnew : ∀ j, ∀ Ψ : OpenPartialHomeomorph D'.Surface ℂ, Ψ.target = ball 0 1 →
      Ψ.source ⊆ h '' (K.newPart ε).target →
      g (quadrantPoint (CornerChart.onUniv Ψ) j) = f p := by
    intro j Ψ ht hsub
    obtain ⟨w, hw, hwe⟩ := hsub (Stab.quadrantPoint_onUniv_mem_source ht j)
    rw [← hwe, ← (K.newPart ε).right_inv hw]
    exact continueDomain_newPart hfΔ ((K.newPart ε).map_target hw)
  set c' := h (K.newPart ε K.crossing)
  have hcirc := NaturalityStabilisation.crossing_mem (K := K)
  have hc's : K.crossing ∈ (K.newPart ε).source := mem_newPart_source (Or.inl hcirc.1)
  have hcN : h '' (K.newPart ε).target ∈ 𝓝 c' := (h.isOpenMap _ (K.newPart ε).open_target).mem_nhds
    (mem_image_of_mem _ ((K.newPart ε).map_source hc's))
  have hpts := points_of_appendsCrossing hy
  have hpts' := points_of_appendsCrossing hy'
  have hptsA : ∀ (z : D.Generator), ∀ q ∈ points z.1, q ∈ A ∩ B := fun z q hq =>
    (BP.isCrossing_iff P).1 (P.isCrossing_of_mem_points z hq)
  have hc'ne : ∀ (z : D.Generator), c' ∉ (points z.1).map e := fun z hm => by
    obtain ⟨q, hq, hqe⟩ := Multiset.mem_map.1 hm
    have hqA := hptsA z q hq
    exact notMem_disc (Or.inl hqA.1)
      (mem_disc_of_eq (hcross q hqA).1 hc's hqe).1
  have hcount : ∀ (z : D.Generator) (q : D.Surface), q ∈ A ∩ B →
      (c' ::ₘ (points z.1).map e).count (e q) = (points z.1).count q := by
    intro z q hq
    rw [Multiset.count_cons_of_ne fun heq => notMem_disc (Or.inl hq.1)
      (mem_disc_of_eq (hcross q hq).1 hc's heq).1]
    by_cases hqz : q ∈ points z.1
    · exact Multiset.count_map_eq_count _ _ (fun a ha b hb => e.injOn (hcross a (hptsA z a ha)).1
        (hcross b (hptsA z b hb)).1) q hqz
    · rw [Multiset.count_eq_zero.2 hqz, Multiset.count_eq_zero]
      intro hm
      obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 hm
      exact hqz (e.injOn (hcross a (hptsA z a ha)).1 (hcross q hq).1 hae ▸ ha)
  have hgK : DomainBoundary.HasCorners (Manifold3.circleSet D'.lower)
      (Manifold3.circleSet D'.upper) g y.1 y'.1 := by
    intro q hq
    by_cases hqt : q ∈ e.target
    · obtain ⟨a, hae, rfl⟩ : ∃ a ∈ e.source, e a = q :=
        ⟨_, e.map_target hqt, e.right_inv hqt⟩
      have haA : a ∈ A ∩ B := ⟨(hcar.fst a hae).2 hq.1, (hcar.snd a hae).2 hq.2⟩
      obtain ⟨-, Ψ, hst, hst', hax, hax', hval⟩ := hcross a haA
      refine ⟨Ψ, hst, hax, ?_⟩
      have halt := hfK.alternatingSum_eq hfo haA one_ne_zero hst' hax'
      simp only [CornerChart.alternatingSum, hval] at halt ⊢
      rw [hpts, hpts', hcount x a haA, hcount x' a haA]
      exact halt
    · obtain ⟨Ψ, hst, hsub, hax⟩ := BP.exists_straightening_chart P' hq
        (U := h '' (K.newPart ε).target) (((h.isOpenMap _ (K.newPart ε).open_target)).mem_nhds
          ⟨h.symm q, (hcov (h.symm q)).resolve_left fun h' => hqt h', h.apply_symm_apply q⟩)
      refine ⟨Ψ, hst, hax, ?_⟩
      have hzero : ∀ z : D.Generator, ((points z.1).map e).count q = 0 := fun z =>
        Multiset.count_eq_zero.2 fun hm => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hm
          exact hqt (e.map_source (hcross a (hptsA z a ha)).1)
      simp only [CornerChart.alternatingSum, hnew _ Ψ hst.target_eq hsub]
      rw [hpts, hpts', Multiset.count_cons, Multiset.count_cons, hzero, hzero]
      ring
  obtain ⟨ψ, hψ⟩ := PointedDiagram.exists_isDomain_of_hasCorners (D := P')
    (show 2 ≤ D'.genus + 1 - 1 by omega) y y' (fun z hz w hw => hgr z hz w hw) hgK
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab' ψ
  refine ⟨ψ, ?_, ?_⟩
  swap
  · have hw := RationalGrading.basepoint_mem_offCurves D
    have hbs : D.basepoint ∈ e.source := mem_placedMap_source basepoint_notMem_disc
    refine (hψ D'.basepoint (RationalGrading.basepoint_mem_offCurves D') n).2 ?_
    rw [hh.2.2.2.2.2.1]
    exact ((hf D.basepoint hw n).1 hn).trans (continueDomain_placedMap hbs).symm
  suffices hνμ : (ν : ℚ) = μ by
    rwa [show μ = ν by exact_mod_cast hνμ.symm]
  set m := f p
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R,
      (fun z => f z + -m) q = regionValue (fun z => f z + -m) R := fun R hR q hq => by
    have hne : R.Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne]
    show f q + -m = f hne.some + -m
    rw [hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hq,
      hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hne.some_mem]
  have hreg' : ∀ R ∈ regions (range ∘ D'.lower) (range ∘ D'.upper), ∀ q ∈ R,
      g q = regionValue g R := fun R hR q hq =>
    hψ.eqOn_region ha'.isClosed_range hb'.isClosed_range hR hq
  have hrv : ∀ Q ∈ regions (range ∘ D'.lower) (range ∘ D'.upper), ∀ q ∈ Q,
      regionValue (fun z => g z + -m) Q = g q + -m := fun Q hQ q hq => by
    have hne : Q.Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne]
    exact congrArg (· + -m) ((hreg' Q hQ _ hne.some_mem).trans (hreg' Q hQ q hq).symm)
  -- the Euler measures away from the point of the connected sum
  have hE : eulerMeasure (range ∘ D'.lower) (range ∘ D'.upper) (fun z => g z + -m) =
      eulerMeasure (range ∘ D.lower) (range ∘ D.upper) fun z => f z + -m := by
    obtain ⟨Z, hZ, -, -, hmeet⟩ := Diag.exists_finite_meetsEveryRegion ha hb hab
      finite_empty (empty_disjoint _)
    have hopen : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), IsOpen R := by
      rintro R ⟨q, hq, rfl⟩
      exact hoffo.connectedComponentIn
    have hfin : (regions (range ∘ D.lower) (range ∘ D.upper)).Finite := by
      refine (hZ.image
        (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)))).subset ?_
      rintro R ⟨q, hq, rfl⟩
      have e₀ : (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ =
          offCurves (range ∘ D.lower) (range ∘ D.upper) := by
        rw [iUnion_union_distrib]; rfl
      obtain ⟨z, hz, hzq⟩ := hmeet q (by simpa [← e₀] using hq)
      rw [e₀] at hzq
      exact ⟨z, hz, (connectedComponentIn_eq hzq).symm⟩
    have hsheet : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper),
        regionValue (fun z => f z + -m) R ≠ 0 → closure R ⊆ e.source ∧ InjOn e (closure R) := by
      intro R hR hne
      have hsub : closure R ⊆ e.source := fun q hq => mem_placedMap_source fun hqΔ => hne (by
        obtain ⟨r, hrC, hrR⟩ := mem_closure_iff.1 hq _ hoffo.connectedComponentIn (hΔC hqΔ)
        rw [← hreg R hR r hrR]
        show f r + -m = 0
        rw [hfo p (hΔ hpΔ) r hrC]
        exact add_neg_cancel _)
      exact ⟨hsub, e.injOn.mono hsub⟩
    have hfin' : {R | R ∈ regions (range ∘ D.lower) (range ∘ D.upper) ∧
        regionValue (fun z => f z + -m) R ≠ 0}.Finite := hfin.subset fun R hR => hR.1
    refine Sheet.eulerMeasure_pushforward (π := ⇑e) e.open_source
      (fun z hz => ⟨e, hz, rfl⟩) hcar.fst hcar.snd hopen hsheet hfin' ?_
    intro Q hQ
    by_cases hex : ∃ R ∈ regions (range ∘ D.lower) (range ∘ D.upper),
        regionValue (fun z => f z + -m) R ≠ 0 ∧ e '' R = Q
    · obtain ⟨R, hR, hne, rfl⟩ := hex
      rw [Finset.sum_eq_single R]
      · obtain ⟨q, hq⟩ : R.Nonempty := by
          obtain ⟨q, hq, rfl⟩ := hR
          exact ⟨q, mem_connectedComponentIn hq⟩
        have hqs := (hsheet R hR hne).1 (subset_closure hq)
        rw [hrv _ hQ _ (mem_image_of_mem _ hq),
          show g (e q) = f q from continueDomain_placedMap hqs]
        exact hreg R hR q hq
      · intro R' hR' hne'
        obtain ⟨hR'm, hR'Q⟩ := Finset.mem_filter.1 hR'
        obtain ⟨hR'r, hR'0⟩ := (Set.Finite.mem_toFinset _).1 hR'm
        exact absurd ((e.injOn.image_eq_image_iff (subset_closure.trans (hsheet R' hR'r hR'0).1)
          (subset_closure.trans (hsheet R hR hne).1)).1 hR'Q) hne'
      · intro hno
        refine absurd ?_ hno
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hR, hne⟩, rfl⟩
    · rw [Finset.sum_eq_zero fun R hR => ?_]
      swap
      · obtain ⟨hRm, hRQ⟩ := Finset.mem_filter.1 hR
        obtain ⟨hRr, hR0⟩ := (Set.Finite.mem_toFinset _).1 hRm
        exact absurd ⟨R, hRr, hR0, hRQ⟩ hex
      have hne : Q.Nonempty := by
        obtain ⟨q, hq, rfl⟩ := hQ
        exact ⟨q, mem_connectedComponentIn hq⟩
      rw [hrv _ hQ _ hne.some_mem]
      have hz : g hne.some = m := by
        by_contra hgm
        have ht : hne.some ∈ e.target := by
          by_contra ht
          exact hgm (if_neg ht)
        set r := e.symm hne.some
        have hrs : r ∈ e.source := e.map_target ht
        have hQo : hne.some ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) := by
          obtain ⟨q, hq, hqQ⟩ := hQ
          exact connectedComponentIn_subset _ _ (by rw [hqQ]; exact hne.some_mem)
        have hro : r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
          (Sheet.mem_offCurves_iff hcar hrs).2 (by rwa [e.right_inv ht])
        set R := connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) r
        have hR : R ∈ regions (range ∘ D.lower) (range ∘ D.upper) := mem_image_of_mem _ hro
        have hR0 : regionValue (fun z => f z + -m) R ≠ 0 := by
          rw [← hreg R hR r (mem_connectedComponentIn hro)]
          intro h0
          refine hgm ?_
          rw [show g hne.some = f r from if_pos ht]
          linarith
        refine hex ⟨R, hR, hR0, ?_⟩
        obtain ⟨q, hq, hqQ⟩ := hQ
        obtain ⟨q', hq', hq'R⟩ := Sheet.image_mem_regions hcar hR (hsheet R hR hR0).1 (hopen R hR)
        rw [← hqQ, ← hq'R]
        have h1 : hne.some ∈ connectedComponentIn
            (offCurves (range ∘ D'.lower) (range ∘ D'.upper)) q := by rw [hqQ]; exact hne.some_mem
        have h2 : hne.some ∈ connectedComponentIn
            (offCurves (range ∘ D'.lower) (range ∘ D'.upper)) q' := by
          rw [hq'R]; exact ⟨r, mem_connectedComponentIn hro, e.right_inv ht⟩
        rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
      rw [hz]
      exact add_neg_cancel _
  -- the point measures
  have hM : ∀ (z : D.Generator) (w : D'.Generator), points w.1 = c' ::ₘ (points z.1).map e →
      pointMeasure (range ∘ D'.lower) (range ∘ D'.upper) g w.1 =
        (m : ℚ) + pointMeasure (range ∘ D.lower) (range ∘ D.upper) f z.1 := by
    intro z w hw
    rw [pointMeasure, pointMeasure, hw, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    refine congrArg₂ (· + ·) ?_ (congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_))
    · have hc'm : c' ∈ Manifold3.circleSet D'.lower ∩ Manifold3.circleSet D'.upper :=
        (BP.isCrossing_iff P').1
          (P'.isCrossing_of_mem_points w (hw ▸ Multiset.mem_cons_self _ _))
      obtain ⟨Ψ, hst, hsub, hax⟩ := BP.exists_straightening_chart P' hc'm hcN
      rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D'.lower) (b := range ∘ D'.upper)
          (fun u hu v hv => hgr u hu v hv)
        (CornerChart.isCrossingChart_onUniv hst.target_eq hst.mem_source hst.map_self hax)]
      simp only [hnew _ Ψ hst.target_eq hsub, Finset.sum_const, Finset.card_univ, ZMod.card]
      simp
    · obtain ⟨-, Ψ, hst, hst', hax, hax', hval⟩ := hcross q (hptsA z q hq)
      rw [Function.comp_apply,
        BP.pointMeasureAt_eq_of_chart (a := range ∘ D'.lower) (b := range ∘ D'.upper)
          (fun u hu v hv => hgr u hu v hv)
          (CornerChart.isCrossingChart_onUniv hst.target_eq hst.mem_source hst.map_self hax),
        BP.pointMeasureAt_eq_of_chart hfo
          (CornerChart.isCrossingChart_onUniv hst'.target_eq hst'.mem_source hst'.map_self hax')]
      simp only [hval]
  have h₁ := P.maslovIndex_eq_measures x x' hμ hf
  have h₂ := P'.maslovIndex_eq_measures y y' hν hψ
  rw [hM x y hpts, hM x' y' hpts'] at h₂
  rw [eulerMeasure_add_const ha hb hab P.contMDiff_lower P.contMDiff_upper
      (fun R hR q hq => hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hq),
    eulerMeasure_add_const ha' hb' hab' P'.contMDiff_lower P'.contMDiff_upper hreg',
    P.isOfType.eulerCharacteristic_eq_of_punctured,
    P'.isOfType.eulerCharacteristic_eq_of_punctured] at hE
  have hgen' : ((AnalyticBridge.pointed D' hd').genus : ℚ) =
      (AnalyticBridge.pointed D hd).genus + 1 := by
    exact_mod_cast hgen
  push_cast at hE h₁ h₂ ⊢
  linear_combination h₂ - h₁ + hE - 2 * (m : ℚ) * hgen'

end FloerTheory.ConjugationDegree

end
