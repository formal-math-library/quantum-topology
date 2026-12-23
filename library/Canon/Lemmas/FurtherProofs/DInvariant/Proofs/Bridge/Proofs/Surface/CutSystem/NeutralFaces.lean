import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Pairs

/-!
# Three neutral steps

The detours round three vertices any two of which differ by a neutral step are homotopic: the three
replaced curves are crossed by one curve, or complete a pentagon.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.neutral_homotopic`
-/

noncomputable section

open Set Function Filter Surface SimpleGraph

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- What the curves in two places leave of the complement of the others is the complement of all. -/
theorem offPair_diff_diff (x : CutVertex n F) (i j : Fin n) :
    (x.offPair i j \ (x.curve i).range) \ (x.curve j).range = (⋃ k, (x.curve k).range)ᶜ := by
  ext w
  simp only [Set.mem_sdiff, mem_offPair, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h k hk => ?_, fun h => ⟨⟨fun k _ _ => h k, h i⟩, h j⟩⟩
  by_cases hki : k = i
  · exact h.1.2 (hki ▸ hk)
  by_cases hkj : k = j
  · exact h.2 (hkj ▸ hk)
  · exact h.1.1 k hki hkj hk

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A neutral step which is no isotopy changes one set of points for one missing it. -/
private theorem disjoint_of_disjointStep {y z z₂ : CutVertex n F} {k : Fin n}
    (hr : z₂.ranges = z.ranges) (h : IsDisjointStepAt k y z₂) {B C : Set F} (hB : B ∈ y.ranges)
    (hB' : B ∉ z.ranges) (hC : C ∈ z.ranges) (hC' : C ∉ y.ranges) :
    B = (y.curve k).range ∧ Disjoint B C := by
  obtain ⟨l, rfl⟩ := hB
  obtain ⟨m, rfl⟩ := hr.symm ▸ hC
  obtain rfl : l = k := by
    by_contra hl
    exact hB' (hr ▸ ⟨l, (h.2 l hl).symm⟩)
  obtain rfl : m = l := by
    by_contra hm
    exact hC' ⟨m, h.2 m hm⟩
  exact ⟨rfl, h.1⟩

/-- The detours round three systems with one changed place. -/
private theorem neutral_homotopic_place (o : ManifoldOrientation (𝓡 2) F) {x y z : CutVertex n F}
    {i : Fin n} (hxy : IsDisjointStepAt i x y) (hxz : IsDisjointStepAt i x z)
    (hbc : Disjoint (y.curve i).range (z.curve i).range) {S T U : CutSystem F n}
    (hS : x.toCutSystem o = S) (hT : y.toCutSystem o = T) (hU : z.toCutSystem o = U)
    {p : (CutSystem.moveGraph F n).Walk S T} {q : (CutSystem.moveGraph F n).Walk T U}
    {r : (CutSystem.moveGraph F n).Walk S U} (hp : StepWalk o p) (hq : StepWalk o q)
    (hr : StepWalk o r) : WalkHomotopic (CutSystem.cells F n) (p.append q) r := by
  have hb : (y.curve i).range ⊆ x.off i := off_congr hxy.2 ▸ y.range_subset_off i
  have hc : (z.curve i).range ⊆ x.off i := off_congr hxz.2 ▸ z.range_subset_off i
  obtain ⟨c, d, hc', hcl, hac, hbc', hd, hda, hdb, hdc⟩ := exists_duals_three o (x.isOpen_off i)
    (x.range_subset_off i) hb hc hxy.1 hxz.1 hbc (x.isPreconnected_off_diff i)
    (off_congr hxy.2 ▸ y.isPreconnected_off_diff i) (off_congr hxz.2 ▸ z.isPreconnected_off_diff i)
    (not_isPreconnected_off_diff_diff hb hxy.1) (not_isPreconnected_off_diff_diff hc hxz.1)
  obtain ⟨R, hRi, hR⟩ := exists_replace o x i hd
    (isPreconnected_off_diff_of_meetsOnce o hd (x.range_subset_off i) hda)
  obtain ⟨w, hwi, hw⟩ := exists_replace o x i hc'
    (isPreconnected_off_diff_of_meetsOnce o hc' hd hdc.symm)
  have hwU : w.toCutSystem o = U := by
    rw [← hU]
    refine CutSystem.ext ?_
    refine (w.range_curveClass i).trans (Eq.trans ?_ (z.range_curveClass i).symm)
    rw [hwi, hcl, classesOff_congr (y := z) fun k hk => by rw [hw k hk]; exact hxz.2 k hk]
  subst hwU
  subst hS hT
  have hxR : IsSimpleStepAt i x R := ⟨hRi ▸ hda.symm, fun k hk => by rw [hR k hk]⟩
  have hRy : IsSimpleStepAt i R y := ⟨hRi ▸ hdb, fun k hk => by rw [hR k hk]; exact hxy.2 k hk⟩
  have hRw : IsSimpleStepAt i R w := ⟨hRi ▸ hwi ▸ hdc, fun k hk => by rw [hR k hk, hw k hk]⟩
  have hyw : IsDisjointStepAt i y w :=
    ⟨hwi ▸ hbc', fun k hk => by rw [hw k hk]; exact (hxy.2 k hk).symm⟩
  have e₁ := hp.unique o (StepWalk.of_steps o hxy hxR hRy)
  have e₂ := hq.unique o (StepWalk.of_steps o hyw hRy.symm hRw)
  have e₃ := hr.unique o (StepWalk.of_steps o ⟨hwi ▸ hac, fun k hk => by rw [hw k hk]⟩ hxR hRw)
  refine (e₁.append e₂).trans (WalkHomotopic.trans ?_ e₃.symm)
  exact WalkHomotopic.backtrack (.cons (adj_of_isSimpleStepAt o hxR) .nil)
    (adj_of_isSimpleStepAt o hRy) (.cons (adj_of_isSimpleStepAt o hRw) .nil)

/-- The detours round three systems which have two by two one of three curves in two places. -/
private theorem neutral_homotopic_pair (o : ManifoldOrientation (𝓡 2) F) {x : CutVertex n F}
    {i j : Fin n} (hij : i ≠ j) {b : SimpleClosedCurve (𝓡 2) F}
    (hb : b.range ⊆ x.offPair i j) (hab : Disjoint (x.curve i).range b.range)
    (hcb : Disjoint (x.curve j).range b.range) {S T U : CutSystem F n}
    (hS : IsPair o x i j (x.curve i) (x.curve j) S) (hT : IsPair o x i j (x.curve i) b T)
    (hU : IsPair o x i j (x.curve j) b U)
    {p : (CutSystem.moveGraph F n).Walk S T} {q : (CutSystem.moveGraph F n).Walk T U}
    {r : (CutSystem.moveGraph F n).Walk S U} (hp : StepWalk o p) (hq : StepWalk o q)
    (hr : StepWalk o r) : WalkHomotopic (CutSystem.cells F n) (p.append q) r := by
  have hpre : ∀ {u v : SimpleClosedCurve (𝓡 2) F} {V : CutSystem F n}, IsPair o x i j u v V →
      IsPreconnected ((x.offPair i j \ u.range) \ v.range) := by
    rintro u v V ⟨z, hzi, hzj, hz, -⟩
    rw [← hzi, ← hzj]
    exact isPreconnected_offPair_diff_diff hz
  obtain ⟨A, C, D, E, G, hA, hC, hclA, hclC, hAC, hAb, hCb, hD, hE, hG, hDC, hDb, hDA, hEA, hEC,
      hEb, hED, hGA, hGb, hGD, hGC, hGE⟩ :=
    exists_duals_hexagon o isOpen_offPair (range_subset_offPair (z := x) (fun _ _ _ => rfl) (.inl rfl))
      (range_subset_offPair (z := x) (fun _ _ _ => rfl) (.inr rfl)) hb (x.isCutSystem.1 hij) hab
      hcb (hpre hS) (hpre hT) (hpre hU) (by
        rw [offPair_diff_diff]
        refine x.maximal b fun k => ?_
        rcases eq_or_ne k i with rfl | hki
        · exact hab
        rcases eq_or_ne k j with rfl | hkj
        exacts [hcb, disjoint_right.2 fun w hw => mem_offPair.1 (hb hw) k hki hkj])
  -- the systems
  obtain ⟨S', h1⟩ := exists_isPair o x hij hA hC hAC hG hGA.symm hGC hE hEC.symm
  obtain rfl : S = S' := hS.eq_of_curveClass_eq h1 hclA.symm hclC.symm
  obtain ⟨T', h3⟩ := exists_isPair o x hij hA hb hAb hE hEA.symm hEb hD hDb.symm
  obtain rfl : T = T' := hT.eq_of_curveClass_eq h3 hclA.symm rfl
  obtain ⟨U', h5⟩ := exists_isPair o x hij hC hb hCb hE hEC.symm hEb hD hDb.symm
  obtain rfl : U = U' := hU.eq_of_curveClass_eq h5 hclC.symm rfl
  obtain ⟨S₂, h2⟩ := exists_isPair o x hij hA hD hDA.symm hE hEA.symm hED hb hDb
  obtain ⟨S₄, h4⟩ := exists_isPair o x hij hE hb hEb hA hEA hAb hD hDb.symm
  obtain ⟨S₆, h6⟩ := exists_isPair o x hij hG hC hGC hA hGA hAC hE hEC.symm
  obtain ⟨S₈, h8⟩ := exists_isPair o x hij hE hD hED hA hEA hDA.symm hb hDb
  obtain ⟨S₉, h9⟩ := exists_isPair o x hij hE hG hGE.symm hC hEC hGC.symm hA hGA
  -- the edges
  have g12 := h1.adj' h2 hDC.symm
  have g23 := h2.adj' h3 hDb
  have g34 := h3.adj h4 hEA.symm
  have g45 := h4.adj h5 hEC
  have g16 := h1.adj h6 hGA.symm
  have g65 := h6.adj h5.swap hGb
  have g28 := h2.adj h8 hEA.symm
  have g84 := h8.adj' h4 hDb
  have g89 := h8.adj' h9 hGD.symm
  have g94 := h9.adj' h4 hGb
  have g69 := h6.swap.adj h9 hEC.symm
  -- the three detours
  have e₁ : WalkHomotopic (CutSystem.cells F n) p (.cons g12 (.cons g23 .nil)) :=
    hp.unique o (h1.swap.stepWalk h2.swap h3.swap hCb hDC.symm hDb)
  have e₂ : WalkHomotopic (CutSystem.cells F n) q (.cons g34 (.cons g45 .nil)) :=
    hq.unique o (h3.stepWalk h4 h5 hAC hEA.symm hEC)
  have e₃ : WalkHomotopic (CutSystem.cells F n) r (.cons g16 (.cons g65 .nil)) :=
    hr.unique o (h1.stepWalk h6 h5.swap hAb hGA.symm hGb)
  -- across the cells
  have s₁ : WalkHomotopic (CutSystem.cells F n) (.cons g23 (.cons g34 .nil))
      (.cons g28 (.cons g84 .nil)) :=
    (h2.square_homotopic h8 h4 h3 hij hEA.symm hDb g28 g84 g23 g34).symm
  have s₂ : WalkHomotopic (CutSystem.cells F n) (.cons g84 .nil) (.cons g89 (.cons g94 .nil)) :=
    (h8.swap.triangle_homotopic h9.swap h4.swap hij hGD.symm hGb hDb.symm g89 g94 g84).symm
  have s₃ : WalkHomotopic (CutSystem.cells F n) (.cons g12 (.cons g28 (.cons g89 .nil)))
      (.cons g16 (.cons g69 .nil)) :=
    h1.pentagon_homotopic h2 h8 h9 h6.swap hij hEA.symm hEC hDC.symm hGD.symm hGA g12 g28 g89
      g16 g69
  have s₄ : WalkHomotopic (CutSystem.cells F n) (.cons g69 (.cons g94 .nil))
      (.cons g65 (.cons g45.symm .nil)) :=
    h6.swap.square_homotopic h9 h4 h5 hij hEC.symm hGb g69 g94 g65 g45.symm
  exact ((((((e₁.append e₂).trans ((s₁.append_right (.cons g45 .nil)).cons g12)).trans
    (((s₂.cons g28).append_right (.cons g45 .nil)).cons g12)).trans
    (s₃.append_right (.cons g94 (.cons g45 .nil)))).trans
    ((s₄.append_right (.cons g45 .nil)).cons g16)).trans
    ((WalkHomotopic.backtrack (.cons g65 .nil) g45.symm .nil).cons g16)).trans e₃.symm

/-- The walks of three neutral steps round three vertices bound a null closed walk. -/
theorem neutral_homotopic (o : ManifoldOrientation (𝓡 2) F) {x y z : CutVertex n F}
    (hxy : x.IsNeutralStep y) (hyz : y.IsNeutralStep z) (hxz : x.IsNeutralStep z)
    {p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o)}
    {q : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) (z.toCutSystem o)}
    {r : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (z.toCutSystem o)}
    (hp : StepWalk o p) (hq : StepWalk o q) (hr : StepWalk o r) :
    WalkHomotopic (CutSystem.cells F n) (p.append q) r := by
  suffices key : ∀ {S T U : CutSystem F n} {p : (CutSystem.moveGraph F n).Walk S T}
      {q : (CutSystem.moveGraph F n).Walk T U} {r : (CutSystem.moveGraph F n).Walk S U},
      x.toCutSystem o = S → y.toCutSystem o = T → z.toCutSystem o = U → StepWalk o p →
      StepWalk o q → StepWalk o r → WalkHomotopic (CutSystem.cells F n) (p.append q) r from
    key rfl rfl rfl hp hq hr
  intro S T U p q r hS hT hU hp hq hr
  by_cases hST : S = T
  · subst hST
    exact ((hp.unique o (.same _)).append_right q).trans (hq.unique o hr)
  by_cases hTU : T = U
  · subst hTU
    exact (((hq.unique o (.same _)).append_left p).trans
      (WalkHomotopic.of_eq p.append_nil)).trans (hp.unique o hr)
  by_cases hSU : S = U
  · subst hSU
    exact (((hq.unique o (hp.reverse o)).append_left p).trans
      (WalkHomotopic.append_reverse_nil p)).trans (hr.unique o (.same _)).symm
  obtain e | ⟨y₁, i, hy₁, hry, hxy₁⟩ := hxy.eq_or_exists_disjointStep o
  · exact absurd (hS.symm.trans (e.trans hT)) hST
  obtain e | ⟨z₁, j, hz₁, hrz, hxz₁⟩ := hxz.eq_or_exists_disjointStep o
  · exact absurd (hS.symm.trans (e.trans hU)) hSU
  obtain e | ⟨z₂, k, -, hrz₂, hyz₂⟩ := hyz.eq_or_exists_disjointStep o
  · exact absurd (hT.symm.trans (e.trans hU)) hTU
  have hswap : ∀ {B C : Set F}, B ∈ y₁.ranges → B ∉ z₁.ranges → C ∈ z₁.ranges → C ∉ y₁.ranges →
      B = (y.curve k).range ∧ Disjoint B C := by
    rw [hry, hrz]
    exact disjoint_of_disjointStep hrz₂ hyz₂
  have hne : ∀ {A B : SimpleClosedCurve (𝓡 2) F}, Disjoint A.range B.range → A.range ≠ B.range :=
    fun h e => disjoint_left.1 h ⟨0, rfl⟩ (e ▸ ⟨0, rfl⟩)
  have hT₁ : y₁.toCutSystem o = T := hy₁.trans hT
  have hU₁ : z₁.toCutSystem o = U := hz₁.trans hU
  rcases eq_or_ne i j with rfl | hij
  · refine neutral_homotopic_place o hxy₁ hxz₁ ?_ hS hT₁ hU₁ hp hq hr
    have hsame : (y₁.curve i).range ≠ (z₁.curve i).range := fun e => hTU <| by
      rw [← hT₁, ← hU₁]
      refine CutSystem.ext ((y₁.range_curveClass i).trans (Eq.trans ?_ (z₁.range_curveClass i).symm))
      rw [SimpleClosedCurve.curveClass_eq_of_range_eq e,
        classesOff_congr (y := z₁) fun l hl => (hxy₁.2 l hl).symm.trans (hxz₁.2 l hl)]
    have hnot : ∀ {u v : CutVertex n F}, IsDisjointStepAt i x u → IsDisjointStepAt i x v →
        (u.curve i).range ≠ (v.curve i).range → (u.curve i).range ∉ v.ranges := by
      rintro u v hu hv hne' ⟨l, hl⟩
      rcases eq_or_ne l i with rfl | hli
      · exact hne' hl.symm
      · refine hli (u.injective_range_curve ?_)
        show (u.curve l).range = (u.curve i).range
        rw [← hu.2 l hli, hv.2 l hli]
        exact hl
    exact (hswap ⟨i, rfl⟩ (hnot hxy₁ hxz₁ hsame) ⟨i, rfl⟩ (hnot hxz₁ hxy₁ hsame.symm)).2
  -- the new curve of the one is that of the other
  have hbz : (y₁.curve i).range = (z₁.curve j).range := by
    by_contra hbc
    have haz : (x.curve j).range ∉ z₁.ranges := by
      rintro ⟨l, hl⟩
      rcases eq_or_ne l j with rfl | hlj
      · exact hne hxz₁.1 hl.symm
      · exact hlj (x.injective_range_curve ((hxz₁.2 l hlj).trans hl))
    have hby : (y₁.curve i).range ∉ z₁.ranges := by
      rintro ⟨l, hl⟩
      rcases eq_or_ne l j with rfl | hlj
      · exact hbc hl.symm
      rcases eq_or_ne l i with rfl | hli
      · exact hne hxy₁.1 ((hxz₁.2 _ hlj).trans hl)
      · exact hli (y₁.injective_range_curve
          (((hxy₁.2 l hli).symm.trans (hxz₁.2 l hlj)).trans hl))
    have hcy : (z₁.curve j).range ∉ y₁.ranges := by
      rintro ⟨l, hl⟩
      rcases eq_or_ne l i with rfl | hli
      · exact hbc hl
      rcases eq_or_ne l j with rfl | hlj
      · exact hne hxz₁.1 ((hxy₁.2 _ hli).trans hl)
      · exact hlj (z₁.injective_range_curve
          (((hxz₁.2 l hlj).symm.trans (hxy₁.2 l hli)).trans hl))
    refine hij (y₁.injective_range_curve ?_)
    exact (hswap ⟨i, rfl⟩ hby ⟨j, rfl⟩ hcy).1.trans
      (hswap ⟨j, (hxy₁.2 j hij.symm).symm⟩ haz ⟨j, rfl⟩ hcy).1.symm |>.trans
        (hxy₁.2 j hij.symm)
  refine neutral_homotopic_pair o hij.symm (b := y₁.curve i) ?_ ?_ hxy₁.1 ⟨x, rfl, rfl,
    fun _ _ _ => rfl, hS⟩ ⟨y₁, (hxy₁.2 j hij.symm).symm, rfl,
      fun l _ hli => (hxy₁.2 l hli).symm, hT₁⟩ (IsPair.swap ⟨z₁, hbz.symm,
      (hxz₁.2 i hij).symm, fun l hlj _ => (hxz₁.2 l hlj).symm, hU₁⟩) hp hq hr
  · exact range_subset_offPair (z := y₁) (fun l _ hli => (hxy₁.2 l hli).symm) (.inr rfl)
  · rw [hxy₁.2 j hij.symm]
    exact y₁.isCutSystem.1 hij.symm

end FurtherProofs.DInvariant.Canon.CutVertex
