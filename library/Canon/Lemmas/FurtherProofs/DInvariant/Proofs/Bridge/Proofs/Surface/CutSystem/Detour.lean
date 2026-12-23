import Canon.Bridge.Proofs.Surface.CutSystem.Cells
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Duals
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Vertices

/-!
# Detours

When a curve of a vertex is replaced by one missing it, the cut systems before and after are
joined through the system of any curve crossing both once; any two such detours are homotopic.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.exists_system`,
  `FurtherProofs.DInvariant.Canon.CutVertex.adj_of_meetsOnce`
* `FurtherProofs.DInvariant.Canon.CutVertex.exists_meetsOnce_place`
* `FurtherProofs.DInvariant.Canon.CutVertex.detour_homotopic` -/

noncomputable section

open Set Function Filter Surface SimpleGraph

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {x : CutVertex n F} {i : Fin n}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The complement of the other places less the curve is the complement of the system. -/
theorem off_diff_curve (x : CutVertex n F) (i : Fin n) :
    x.off i \ (x.curve i).range = (⋃ k, (x.curve k).range)ᶜ := by
  ext z
  simp only [Set.mem_sdiff, mem_off, mem_compl_iff, mem_iUnion, not_exists]
  exact ⟨fun h k => by
    rcases eq_or_ne k i with rfl | hk
    exacts [h.2, h.1 k hk], fun h => ⟨fun k _ => h k, h i⟩⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A curve in one place missing the curve there separates with it the rest. -/
theorem not_isPreconnected_off_diff_diff {b : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ x.off i)
    (hab : Disjoint (x.curve i).range b.range) :
    ¬ IsPreconnected ((x.off i \ (x.curve i).range) \ b.range) := by
  rw [off_diff_curve]
  refine x.maximal b fun k => ?_
  rcases eq_or_ne k i with rfl | hk
  exacts [hab, disjoint_right.2 fun z hz => mem_off.1 (hb hz) k hk]

/-- A curve crossed once inside the complement of the other places does not separate it. -/
theorem isPreconnected_off_diff_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F)
    {c d : SimpleClosedCurve (𝓡 2) F} (hc : c.range ⊆ x.off i) (hd : d.range ⊆ x.off i)
    (h : c.MeetsOnce d) : IsPreconnected (x.off i \ c.range) :=
  isPreconnected_diff_of_odd o (x.isOpen_off i) (x.isPreconnected_off i) hc hd h.1
    (by rw [h.2]; exact odd_one)

variable [CompactSpace F] [ConnectedSpace F]

/-- A curve not separating the complement of the other places gives with them a cut system. -/
theorem exists_system (o : ManifoldOrientation (𝓡 2) F) {d : SimpleClosedCurve (𝓡 2) F}
    (hd : d.range ⊆ x.off i) (hnd : IsPreconnected (x.off i \ d.range)) :
    d.curveClass ∉ x.classesOff i ∧ IsPreconnected d.rangeᶜ ∧
      ∃ R : CutSystem F n, R.curves = insert d.curveClass (x.classesOff i) := by
  obtain ⟨z, hzi, hz⟩ := exists_replace o x i hd hnd
  have hoff : z.classesOff i = x.classesOff i := classesOff_congr fun k hk => by rw [hz k hk]
  refine ⟨?_, hzi ▸ z.isPreconnected_compl_curve i, z.toCutSystem o, ?_⟩
  · rw [← hzi, ← hoff]
    exact z.notMem_classesOff o i
  · rw [← hzi, ← hoff]
    exact z.range_curveClass i

/-- Curves of one place crossing once give adjacent systems. -/
theorem adj_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {c d : SimpleClosedCurve (𝓡 2) F}
    (hc : c.range ⊆ x.off i) (hd : d.range ⊆ x.off i) (h : c.MeetsOnce d) {S T : CutSystem F n}
    (hS : S.curves = insert c.curveClass (x.classesOff i))
    (hT : T.curves = insert d.curveClass (x.classesOff i)) :
    (CutSystem.moveGraph F n).Adj S T := by
  obtain ⟨hcA, hnc, -⟩ := exists_system o hc (isPreconnected_off_diff_of_meetsOnce o hc hd h)
  obtain ⟨hdA, -, -⟩ := exists_system o hd (isPreconnected_off_diff_of_meetsOnce o hd hc h.symm)
  have h1 := intersection_curveClass_eq_one o h.1 h.2 hnc
  refine ⟨x.classesOff i, c.curveClass, d.curveClass, hcA, hdA, fun e => ?_, hS, hT, h1⟩
  obtain ⟨c', -, hc'c, hdisj, -, -, -⟩ := exists_parallel_curve o (x.isOpen_off i) hc
    (g := fun i : Empty => i.elim) (fun i => i.elim)
    (fun i : Empty => (i.elim : SimpleClosedCurve (𝓡 2) F)) finite_empty
  rw [← e] at h1
  have h0 := intersection_curveClass_eq_zero hdisj
  rw [hc'c, h1] at h0
  exact one_ne_zero h0

/-- Three curves of one place crossing each other once give two sides homotopic to the third. -/
theorem triangle_homotopic (o : ManifoldOrientation (𝓡 2) F) {a b c : SimpleClosedCurve (𝓡 2) F}
    (ha : a.range ⊆ x.off i) (hb : b.range ⊆ x.off i) (hc : c.range ⊆ x.off i)
    (hab : a.MeetsOnce b) (hbc : b.MeetsOnce c) (hca : c.MeetsOnce a) {S T U : CutSystem F n}
    (hS : S.curves = insert a.curveClass (x.classesOff i))
    (hT : T.curves = insert b.curveClass (x.classesOff i))
    (hU : U.curves = insert c.curveClass (x.classesOff i))
    (h₁ : (CutSystem.moveGraph F n).Adj S T) (h₂ : (CutSystem.moveGraph F n).Adj T U)
    (h₃ : (CutSystem.moveGraph F n).Adj S U) :
    WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil)) (.cons h₃ .nil) := by
  have key : ∀ {p q : SimpleClosedCurve (𝓡 2) F}, p.range ⊆ x.off i → q.range ⊆ x.off i →
      p.MeetsOnce q → p.curveClass.intersection q.curveClass = 1 := fun hp hq h =>
    intersection_curveClass_eq_one o h.1 h.2
      (exists_system o hp (isPreconnected_off_diff_of_meetsOnce o hp hq h)).2.1
  exact CutSystem.IsTriangle.walkHomotopic ⟨x.classesOff i, a.curveClass, b.curveClass,
    c.curveClass, x.ncard_classesOff o i, hS, hT, hU, key ha hb hab, key hb hc hbc,
    key hc ha hca⟩ h₁ h₂ h₃

omit [CompactSpace F] [ConnectedSpace F] in
/-- A curve missing that of a place and not separating the rest has a dual shared with it. -/
theorem exists_meetsOnce_place (o : ManifoldOrientation (𝓡 2) F) {b : SimpleClosedCurve (𝓡 2) F}
    (hb : b.range ⊆ x.off i) (hab : Disjoint (x.curve i).range b.range)
    (hnb : IsPreconnected (x.off i \ b.range)) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ x.off i ∧ d.MeetsOnce (x.curve i) ∧
      d.MeetsOnce b := by
  obtain ⟨e, he, hae, hae1⟩ :=
    exists_dual o (x.isOpen_off i) (x.range_subset_off i) (x.isPreconnected_off_diff i)
  obtain ⟨d, hd, hda, hda1, hdb, hdb1⟩ := exists_meetsOnce_both o (x.isOpen_off i) (x.isOpen_off i)
    Subset.rfl (x.range_subset_off i) he hae.symm (by rw [inter_comm, hae1]) b hb hab hnb
    (by rw [Set.sdiff_sdiff_comm]; exact not_isPreconnected_off_diff_diff hb hab)
  exact ⟨d, hd, ⟨hda, hda1⟩, hdb, hdb1⟩

/-- The detours through any two common duals are homotopic. -/
theorem detour_homotopic (o : ManifoldOrientation (𝓡 2) F) {b : SimpleClosedCurve (𝓡 2) F}
    (hb : b.range ⊆ x.off i) (hab : Disjoint (x.curve i).range b.range) {S T : CutSystem F n}
    (hS : S.curves = insert (x.curve i).curveClass (x.classesOff i))
    (hT : T.curves = insert b.curveClass (x.classesOff i)) {d d' : SimpleClosedCurve (𝓡 2) F}
    (hd : d.range ⊆ x.off i) (hda : d.MeetsOnce (x.curve i)) (hdb : d.MeetsOnce b)
    (hd' : d'.range ⊆ x.off i) (hd'a : d'.MeetsOnce (x.curve i)) (hd'b : d'.MeetsOnce b)
    {R R' : CutSystem F n} (hR : R.curves = insert d.curveClass (x.classesOff i))
    (hR' : R'.curves = insert d'.curveClass (x.classesOff i))
    (h₁ : (CutSystem.moveGraph F n).Adj S R) (h₂ : (CutSystem.moveGraph F n).Adj R T)
    (h₁' : (CutSystem.moveGraph F n).Adj S R') (h₂' : (CutSystem.moveGraph F n).Adj R' T) :
    WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil))
      (.cons h₁' (.cons h₂' .nil)) := by
  set U := x.off i
  set a := x.curve i
  have haU : a.range ⊆ U := x.range_subset_off i
  have hU : IsOpen U := x.isOpen_off i
  let Dual : SimpleClosedCurve (𝓡 2) F → Prop := fun c =>
    c.range ⊆ U ∧ c.MeetsOnce a ∧ c.MeetsOnce b
  -- systems and edges of a dual
  have hsys : ∀ c, Dual c → ∃ P : CutSystem F n,
      P.curves = insert c.curveClass (x.classesOff i) ∧
        (CutSystem.moveGraph F n).Adj S P ∧ (CutSystem.moveGraph F n).Adj P T := by
    rintro c ⟨hc, hca, hcb⟩
    obtain ⟨-, -, P, hP⟩ := exists_system o hc (isPreconnected_off_diff_of_meetsOnce o hc haU hca)
    exact ⟨P, hP, adj_of_meetsOnce o haU hc hca.symm hS hP, adj_of_meetsOnce o hc hb hcb hP hT⟩
  let Q : SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → Prop := fun c c' =>
    ∀ (P P' : CutSystem F n), P.curves = insert c.curveClass (x.classesOff i) →
      P'.curves = insert c'.curveClass (x.classesOff i) →
      ∀ (g₁ : (CutSystem.moveGraph F n).Adj S P) (g₂ : (CutSystem.moveGraph F n).Adj P T)
        (g₁' : (CutSystem.moveGraph F n).Adj S P') (g₂' : (CutSystem.moveGraph F n).Adj P' T),
        WalkHomotopic (CutSystem.cells F n) (.cons g₁ (.cons g₂ .nil))
          (.cons g₁' (.cons g₂' .nil))
  have htrans : ∀ {c e c'}, Dual e → Q c e → Q e c' → Q c c' := by
    intro c e c' he hce hec P P' hP hP' g₁ g₂ g₁' g₂'
    obtain ⟨P'', hP'', k₁, k₂⟩ := hsys e he
    exact (hce P P'' hP hP'' g₁ g₂ k₁ k₂).trans (hec P'' P' hP'' hP' k₁ k₂ g₁' g₂')
  have hone : ∀ {c c'}, Dual c → Dual c' → c.MeetsOnce c' → Q c c' := by
    intro c c' ⟨hc, hca, hcb⟩ ⟨hc', hc'a, hc'b⟩ hcc' P P' hP hP' g₁ g₂ g₁' g₂'
    have g := adj_of_meetsOnce o hc hc' hcc' hP hP'
    have e₁ : WalkHomotopic (CutSystem.cells F n) (.cons g₁' (.cons g.symm .nil))
        (.cons g₁ .nil) :=
      triangle_homotopic o haU hc' hc hc'a.symm hcc'.symm hca hS hP' hP g₁' g.symm g₁
    have e₂ : WalkHomotopic (CutSystem.cells F n) (.cons g.symm (.cons g₂ .nil))
        (.cons g₂' .nil) :=
      triangle_homotopic o hc' hc hb hcc'.symm hcb hc'b.symm hP' hP hT g.symm g₂ g₂'
    exact (e₁.symm.append_right (.cons g₂ .nil)).trans (e₂.cons g₁')
  suffices key : ∀ (k : ℕ) (d d' : SimpleClosedCurve (𝓡 2) F), Dual d → Dual d' →
      d.IsTransverse d' → (d.range ∩ d'.range).ncard = k → Q d d' by
    -- general position
    obtain ⟨d'', hd'', hcl, -, -, hdt, hcount⟩ := exists_parallel_curve o hU hd'
      (g := fun j : Bool => bif j then a else b) (Bool.rec hd'b.1 hd'a.1)
      (fun _ : Unit => d) finite_empty
    refine key _ d d'' ⟨hd, hda, hdb⟩ ⟨hd'', ⟨(hcount true).1, (hcount true).2.trans hd'a.2⟩,
      ⟨(hcount false).1, (hcount false).2.trans hd'b.2⟩⟩ (hdt ()).symm rfl R R' hR ?_ h₁ h₂ h₁' h₂'
    rw [hcl, hR']
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
  intro d d' hD hD' hdd hk
  obtain ⟨hd, hda, hdb⟩ := hD
  obtain ⟨hd', hd'a, hd'b⟩ := hD'
  obtain rfl | rfl | h2 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · -- a curve crossing all four once
    have hdis : Disjoint d.range d'.range :=
      disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o hdd)).1 hk)
    obtain ⟨p, hp, -, hap, -, -, hpc⟩ := exists_parallel_curve o
      (hU.sdiff b.isCompact_range.isClosed) (subset_sdiff.2 ⟨haU, hab⟩)
      (g := fun j : Bool => bif j then d else d') (Bool.rec hd'a.1.symm hda.1.symm)
      (fun j : Empty => (j.elim : SimpleClosedCurve (𝓡 2) F)) finite_empty
    obtain ⟨hpU, hpb⟩ := subset_sdiff.1 hp
    have hpd : p.MeetsOnce d :=
      ⟨(hpc true).1, (hpc true).2.trans (by rw [cond_true, inter_comm, hda.2])⟩
    have hpd' : p.MeetsOnce d' :=
      ⟨(hpc false).1, (hpc false).2.trans (by rw [cond_false, inter_comm, hd'a.2])⟩
    obtain ⟨q, hq, -, hd'q, -, -, hqc⟩ := exists_parallel_curve o
      (hU.sdiff d.isCompact_range.isClosed) (subset_sdiff.2 ⟨hd', hdis.symm⟩)
      (g := ![a, b, p]) (Fin.forall_fin_succ.2 ⟨hd'a.1, Fin.forall_fin_two.2 ⟨hd'b.1, hpd'.1.symm⟩⟩)
      (fun j : Empty => (j.elim : SimpleClosedCurve (𝓡 2) F)) finite_empty
    obtain ⟨hqU, hqd⟩ := subset_sdiff.1 hq
    have hqp : q.MeetsOnce p :=
      ⟨(hqc 2).1, ((hqc 2).2).trans (by rw [inter_comm]; exact hpd'.2)⟩
    set K := a.range ∪ b.range ∪ (d.range ∪ d'.range)
    obtain ⟨f, hfU, hfK, hft⟩ := exists_resolution o hU hqU hpU hqp (K := K)
      ((a.isCompact_range.isClosed.union b.isCompact_range.isClosed).union
        (d.isCompact_range.isClosed.union d'.isCompact_range.isClosed))
      (disjoint_left.2 <| by
        rintro z ⟨hzq, hzp⟩ ((h | h) | (h | h))
        exacts [disjoint_left.1 hap h hzp, disjoint_left.1 hpb hzp h,
          disjoint_left.1 hqd hzq h, disjoint_left.1 hd'q h hzq])
    have hres : ∀ S ⊆ K, f.range ∩ S = q.range ∩ S ∪ p.range ∩ S := fun S hS => by
      have hk := congrArg (· ∩ S) hfK
      simpa only [inter_assoc, inter_eq_right.2 hS, union_inter_distrib_right] using hk
    have hfa : f.MeetsOnce a := ⟨hft a (fun _ h => .inl (.inl h)) (hqc 0).1
      (SimpleClosedCurve.isTransverse_of_disjoint hap.symm), by
        rw [hres _ (fun _ h => .inl (.inl h)), hap.symm.inter_eq, union_empty]
        exact (hqc 0).2.trans hd'a.2⟩
    have hfb : f.MeetsOnce b := ⟨hft b (fun _ h => .inl (.inr h)) (hqc 1).1
      (SimpleClosedCurve.isTransverse_of_disjoint hpb), by
        rw [hres _ (fun _ h => .inl (.inr h)), hpb.inter_eq, union_empty]
        exact (hqc 1).2.trans hd'b.2⟩
    have hfd : f.MeetsOnce d := ⟨hft d (fun _ h => .inr (.inl h))
      (SimpleClosedCurve.isTransverse_of_disjoint hqd) hpd.1, by
        rw [hres _ (fun _ h => .inr (.inl h)), hqd.inter_eq, empty_union, hpd.2]⟩
    have hfd' : f.MeetsOnce d' := ⟨hft d' (fun _ h => .inr (.inr h))
      (SimpleClosedCurve.isTransverse_of_disjoint hd'q.symm) hpd'.1, by
        rw [hres _ (fun _ h => .inr (.inr h)), hd'q.symm.inter_eq, empty_union, hpd'.2]⟩
    exact htrans ⟨hfU, hfa, hfb⟩ (hone ⟨hd, hda, hdb⟩ ⟨hfU, hfa, hfb⟩ hfd.symm)
      (hone ⟨hfU, hfa, hfb⟩ ⟨hd', hd'a, hd'b⟩ hfd')
  · exact hone ⟨hd, hda, hdb⟩ ⟨hd', hd'a, hd'b⟩ ⟨hdd, hk⟩
  -- the crossings of the duals away from both curves
  obtain ⟨c, hc, hcl, -, hPc, -, hcount⟩ := exists_parallel_curve o hU hd'
    (g := ![a, b, d]) (Fin.forall_fin_succ.2 ⟨hd'a.1, Fin.forall_fin_two.2 ⟨hd'b.1, hdd.symm⟩⟩)
    (fun j : Empty => (j.elim : SimpleClosedCurve (𝓡 2) F))
    ((finite_inter_range o hda.1).union (finite_inter_range o hdb.1))
  have hca : c.MeetsOnce a := ⟨(hcount 0).1, (hcount 0).2.trans hd'a.2⟩
  have hcb : c.MeetsOnce b := ⟨(hcount 1).1, (hcount 1).2.trans hd'b.2⟩
  have hdc : d.IsTransverse c := (hcount 2).1.symm
  have hck : (d.range ∩ c.range).ncard = k := by
    rw [inter_comm, show (c.range ∩ d.range).ncard = _ from (hcount 2).2]
    exact (congrArg ncard (inter_comm d'.range d.range)).trans hk
  obtain ⟨hPca, hPcb⟩ := disjoint_union_left.1 hPc
  suffices Q d c by
    intro P P' hP hP' g₁ g₂ g₁' g₂'
    exact this P P' hP (by rw [hcl, hP']) g₁ g₂ g₁' g₂'
  -- surgery along a free part of the second
  obtain ⟨φ₀, φ₁, hlt, hlt', hp, hq, hfree, -⟩ :=
    exists_gap_avoiding o hdc (hck.symm ▸ h2) (S := (∅ : Set F)) (by simp) (disjoint_empty _)
  have hpq : c φ₀ ≠ c φ₁ := fun e => hlt.ne
    (c.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hlt'⟩ e)
  have hnot : ∀ t, c t ∈ d.range → c t ∉ a.range ∧ c t ∉ b.range := fun t h =>
    ⟨fun h' => disjoint_left.1 hPca ⟨h, h'⟩ ⟨t, rfl⟩,
      fun h' => disjoint_left.1 hPcb ⟨h, h'⟩ ⟨t, rfl⟩⟩
  obtain ⟨x₀, x₁, hx, hx', hends, hγa1⟩ := exists_arc_ncard_eq_one hda.2 hp hq hpq (hnot _ hp).1
    (hnot _ hq).1 (S := c.toFun '' Ioo φ₀ φ₁)
    (Set.Subsingleton.anti
      (fun y hy z hz => (ncard_le_one (finite_inter_range o hca.1)).1 hca.2.le y hy z hz)
      (inter_subset_inter_left _ (image_subset_range _ _)))
  have hxc : d x₀ ∈ c.range ∧ d x₁ ∈ c.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
  obtain ⟨ec, hec, hecc, hecU⟩ := exists_annularBand_subset o hU hc
  obtain ⟨ed, hed, hedd, hedU⟩ := exists_annularBand_subset o hU hd
  subst hecc hedd
  have hcab : ∀ j : Fin 2, (hec.parallel 0).IsTransverse (![a, b] j) :=
    Fin.forall_fin_two.2 ⟨hca.1, hcb.1⟩
  have hdab : ∀ j : Fin 2, (hed.parallel 0).IsTransverse (![a, b] j) :=
    Fin.forall_fin_two.2 ⟨hda.1, hdb.1⟩
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 fun j => hec.eventually_ncard_eq o (hcab j)).and
    (eventually_all.2 fun j => hed.eventually_ncard_eq o (hdab j)))
  obtain ⟨r, hr, hrδ, hrt, hrcard⟩ := hec.exists_parallel_arc o hdc.symm hx hx' hxc.1 hδ
  obtain ⟨s, hs, hsδ, hst, hscard⟩ := hed.exists_parallel_arc o hdc hlt hlt' hp hδ
  obtain ⟨hevc, -⟩ := hev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
  obtain ⟨-, hevd⟩ := hev (show dist s 0 < δ by rwa [Real.dist_eq, sub_zero])
  set cr := hec.parallel r
  set ds := hed.parallel s
  have hcr : cr.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : cr.range ⊆ range ec).trans hecU
  have hds : ds.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : ds.range ⊆ range ed).trans hedU
  have hDc : Dual cr := ⟨hcr, ⟨(hevc 0).1, (hevc 0).2.trans hca.2⟩,
    ⟨(hevc 1).1, (hevc 1).2.trans hcb.2⟩⟩
  have hDd : Dual ds := ⟨hds, ⟨(hevd 0).1, (hevd 0).2.trans hda.2⟩,
    ⟨(hevd 1).1, (hevd 1).2.trans hdb.2⟩⟩
  have hcdis : Disjoint (hec.parallel 0).range cr.range := hec.disjoint_parallel (Ne.symm hr)
  have hddis : Disjoint (hed.parallel 0).range ds.range := hed.disjoint_parallel (Ne.symm hs)
  set K := a.range ∪ b.range ∪ (cr.range ∪ ds.range)
  have hend : ∀ z ∈ (hed.parallel 0).range ∩ (hec.parallel 0).range, z ∉ K := by
    rintro z ⟨hzd, hzc⟩ ((h | h) | (h | h))
    exacts [disjoint_left.1 hPca ⟨hzd, h⟩ hzc, disjoint_left.1 hPcb ⟨hzd, h⟩ hzc,
      disjoint_left.1 hcdis hzc h, disjoint_left.1 hddis hzd h]
  obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU hd hc hdc hx hx' hlt hlt'
    (hends.imp id id) hfree
    ((a.isCompact_range.isClosed.union b.isCompact_range.isClosed).union
      (cr.isCompact_range.isClosed.union ds.isCompact_range.isClosed) : IsClosed K)
    (hend _ ⟨⟨x₀, rfl⟩, hxc.1⟩) (hend _ ⟨⟨x₁, rfl⟩, hxc.2⟩)
  have hres : ∀ S ⊆ K, γ.range ∩ S = ((hed.parallel 0).toFun '' Ioo x₀ x₁ ∪
      (hec.parallel 0).toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
    have hk := congrArg (· ∩ S) hγK
    simp only [inter_assoc] at hk
    rwa [inter_eq_right.2 hS] at hk
  have haK : a.range ⊆ K := fun _ h => .inl (.inl h)
  have hbK : b.range ⊆ K := fun _ h => .inl (.inr h)
  have hcK : cr.range ⊆ K := fun _ h => .inr (.inl h)
  have hdK : ds.range ⊆ K := fun _ h => .inr (.inr h)
  have hγa : γ.MeetsOnce a := ⟨hγt a haK hda.1 hca.1, by rw [hres _ haK, hγa1]⟩
  have hγb : γ.MeetsOnce b := meetsOnce_of_separating o hU haU hb hab (x.isPreconnected_off_diff i)
    (isPreconnected_off_diff_of_meetsOnce o hb hd hdb.symm)
    (not_isPreconnected_off_diff_diff hb hab) hγU hγa (hγt b hbK hdb.1 hcb.1) <| by
      rw [hres _ hbK, union_inter_distrib_right]
      refine (ncard_union_le _ _).trans ?_
      have l₁ := ncard_le_ncard (inter_subset_inter_left b.range
        (image_subset_range (hed.parallel 0).toFun (Ioo x₀ x₁))) (finite_inter_range o hdb.1)
      have l₂ := ncard_le_ncard (inter_subset_inter_left b.range
        (image_subset_range (hec.parallel 0).toFun (Ioo φ₀ φ₁))) (finite_inter_range o hcb.1)
      have := hdb.2
      have := hcb.2
      simp only [SimpleClosedCurve.range] at *
      omega
  have hγcr : (γ.range ∩ cr.range).ncard < k := by
    rw [hres _ hcK, union_inter_distrib_right,
      (hcdis.mono_left (image_subset_range _ _)).inter_eq, union_empty, inter_comm, ← hck]
    refine hrcard.trans_lt ?_
    refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩
      (finite_inter_range o hdc)
    obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, hxc.1⟩).2
    obtain ⟨m, hm⟩ := (hed.parallel 0).injective_mod x₀ t hta.symm
    rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
      Int.cast_zero, add_zero] at hm
    linarith [htI.1]
  have hγds : (γ.range ∩ ds.range).ncard < k := by
    rw [hres _ hdK, union_inter_distrib_right,
      (hddis.mono_left (image_subset_range _ _)).inter_eq, empty_union, inter_comm]
    refine lt_of_le_of_lt (hscard.trans ((ncard_le_ncard ?_ (finite_singleton _)).trans
      (ncard_singleton ((hec.parallel 0) φ₁)).le)) h2
    rintro z ⟨hzd, t, ht, rfl⟩
    rcases ht.2.eq_or_lt with e | h
    exacts [e ▸ rfl, absurd hzd (hfree t ⟨ht.1, h⟩)]
  have hclass : ∀ {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e), range e ⊆ U → ∀ u,
      (he.parallel u).curveClass = (he.parallel 0).curveClass := by
    intro e he heU u
    obtain ⟨h, hh, hm⟩ := exists_isIsotopicToIdIn_parallel o hU he heU 0 u
    refine (SimpleClosedCurve.curveClass_eq_of_image hh.isCompactlyIsotopicToId ?_).symm
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext hm)
  intro P P' hP hP' g₁ g₂ g₁' g₂'
  obtain ⟨P'', hP'', k₁, k₂⟩ := hsys γ ⟨hγU, hγa, hγb⟩
  have q₁ := ih _ hγds γ ds ⟨hγU, hγa, hγb⟩ hDd
    (hγt ds hdK (SimpleClosedCurve.isTransverse_of_disjoint hddis) hst.symm) rfl P'' P hP''
    (by rw [hclass hed hedU s, hP]) k₁ k₂ g₁ g₂
  have q₂ := ih _ hγcr γ cr ⟨hγU, hγa, hγb⟩ hDc
    (hγt cr hcK hrt.symm (SimpleClosedCurve.isTransverse_of_disjoint hcdis)) rfl P'' P' hP''
    (by rw [hclass hec hecU r, hP']) k₁ k₂ g₁' g₂'
  exact q₁.symm.trans q₂

end FurtherProofs.DInvariant.Canon.CutVertex
