import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.NeutralFaces

/-!
# Commuting steps, slides and triangles

The walks of two steps in different places commute up to homotopy, a slide gives a retraced edge
and three steps crossing once in one place a triangle.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.square_homotopic_of_steps`
* `FurtherProofs.DInvariant.Canon.CutVertex.slide_homotopic`,
  `FurtherProofs.DInvariant.Canon.CutVertex.triangle_homotopic_of_steps` -/

noncomputable section

open Set Function Filter Surface SimpleGraph

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

omit [CompactSpace F] [ConnectedSpace F] [T2Space F] in
/-- Each of two curves separating only together leaves a connected rest. -/
private theorem isPreconnected_diff_of_diff_diff {W : Set F} (hW : IsOpen W)
    (a b : SimpleClosedCurve (𝓡 2) F) (h : IsPreconnected ((W \ a.range) \ b.range)) :
    IsPreconnected (W \ a.range) ∧ IsPreconnected (W \ b.range) := by
  have hu : (⋃ k : Fin 2, (![a, b] k).range) = a.range ∪ b.range := by
    ext w
    simp [Fin.exists_fin_two]
  rw [Set.sdiff_sdiff, ← hu] at h
  exact ⟨isPreconnected_diff_of_subset_curves hW _ h (subset_iUnion (fun k => (![a, b] k).range) 0),
    isPreconnected_diff_of_subset_curves hW _ h (subset_iUnion (fun k => (![a, b] k).range) 1)⟩

variable {o : ManifoldOrientation (𝓡 2) F} {x : CutVertex n F} {i j : Fin n}
  {a b c e : SimpleClosedCurve (𝓡 2) F} {S T U V : CutSystem F n}

/-- The curves of such a system lie in the complement, are disjoint and leave it connected. -/
private theorem IsPair.subset_disjoint_isPreconnected (h : IsPair o x i j a c S) (hij : i ≠ j) :
    a.range ⊆ x.offPair i j ∧ c.range ⊆ x.offPair i j ∧ Disjoint a.range c.range ∧
      IsPreconnected ((x.offPair i j \ a.range) \ c.range) := by
  obtain ⟨z, hzi, hzj, hz, -⟩ := h
  rw [← hzi, ← hzj]
  exact ⟨range_subset_offPair hz (.inl rfl), range_subset_offPair hz (.inr rfl),
    z.isCutSystem.1 hij, isPreconnected_offPair_diff_diff hz⟩

/-- No curve missing the two of such a system leaves, with them, the complement connected. -/
private theorem IsPair.not_isPreconnected (h : IsPair o x i j a c S)
    (hb : b.range ⊆ x.offPair i j) (hab : Disjoint a.range b.range)
    (hcb : Disjoint c.range b.range) :
    ¬ IsPreconnected (((x.offPair i j \ a.range) \ c.range) \ b.range) := by
  obtain ⟨z, hzi, hzj, hz, -⟩ := h
  have hW : x.offPair i j = z.offPair i j := by
    ext w
    simp only [mem_offPair]
    exact ⟨fun h k hi hj => hz k hi hj ▸ h k hi hj, fun h k hi hj => hz k hi hj ▸ h k hi hj⟩
  rw [← hzi, ← hzj, hW, offPair_diff_diff]
  refine z.maximal b fun k => ?_
  by_cases hki : k = i
  · rw [hki, hzi]; exact hab
  by_cases hkj : k = j
  · rw [hkj, hzj]; exact hcb
  · rw [hz k hki hkj]
    exact disjoint_right.2 fun w hw => mem_offPair.1 (hb hw) k hki hkj

/-- A disjoint and a simple change in two places commute. -/
private theorem square_homotopic_mixed (hij : i ≠ j) (hX : IsPair o x i j a c S)
    (hY : IsPair o x i j b c T) (hZ : IsPair o x i j b e U) (hY' : IsPair o x i j a e V)
    (hab : Disjoint a.range b.range) (hce : c.MeetsOnce e)
    {p : (CutSystem.moveGraph F n).Walk S T} {q : (CutSystem.moveGraph F n).Walk T U}
    {p' : (CutSystem.moveGraph F n).Walk S V} {q' : (CutSystem.moveGraph F n).Walk V U}
    (hp : StepWalk o p) (hq : StepWalk o q) (hp' : StepWalk o p') (hq' : StepWalk o q') :
    WalkHomotopic (CutSystem.cells F n) (p.append q) (p'.append q') := by
  obtain ⟨ha, hc, hac, hnac⟩ := hX.subset_disjoint_isPreconnected hij
  obtain ⟨hb, -, hbc, hnbc⟩ := hY.subset_disjoint_isPreconnected hij
  obtain ⟨-, he, hbe, -⟩ := hZ.subset_disjoint_isPreconnected hij
  obtain ⟨-, -, hae, -⟩ := hY'.subset_disjoint_isPreconnected hij
  set W := x.offPair i j
  have hUc : IsOpen (W \ c.range) := isOpen_offPair.sdiff c.isCompact_range.isClosed
  have hV : IsOpen ((W \ c.range) \ e.range) := hUc.sdiff e.isCompact_range.isClosed
  have haV : a.range ⊆ (W \ c.range) \ e.range := subset_sdiff.2 ⟨subset_sdiff.2 ⟨ha, hac⟩, hae⟩
  obtain ⟨d₀, hd₀, had₀, had₀1⟩ := exists_dual o hV haV (by
    have := isPreconnected_diff_diff_of_meetsOnce o (isOpen_offPair.sdiff a.isCompact_range.isClosed)
      (subset_sdiff.2 ⟨hc, hac.symm⟩) (subset_sdiff.2 ⟨he, hae.symm⟩) hce.1 hce.2 hnac
    simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using this)
  obtain ⟨d, hd, hda, hda1, hdb, hdb1⟩ := exists_meetsOnce_both o hUc hV sdiff_subset haV hd₀
    had₀.symm (by rw [inter_comm, had₀1]) b
    (subset_sdiff.2 ⟨subset_sdiff.2 ⟨hb, hbc⟩, hbe⟩) hab (by rwa [Set.sdiff_sdiff_comm])
    (by
      simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using
        hX.not_isPreconnected hb hab hbc.symm)
  obtain ⟨hd', hde⟩ := subset_sdiff.1 hd
  obtain ⟨hdW, hdc⟩ := subset_sdiff.1 hd'
  have hdam : d.MeetsOnce a := ⟨hda, hda1⟩
  have hdbm : d.MeetsOnce b := ⟨hdb, hdb1⟩
  obtain ⟨S₁, hX₁⟩ := exists_isPair o x hij hdW hc hdc ha hdam hac he hce
  obtain ⟨S₂, hZ₁⟩ := exists_isPair o x hij hdW he hde ha hdam hae hc hce.symm
  have e₁ : WalkHomotopic (CutSystem.cells F n) p
      (.cons (hX.adj hX₁ hdam.symm) (.cons (hX₁.adj hY hdbm) .nil)) :=
    hp.unique o (hX.stepWalk hX₁ hY hab hdam.symm hdbm)
  have e₂ : WalkHomotopic (CutSystem.cells F n) q (.cons (hY.adj' hZ hce) .nil) :=
    hq.unique o (.edge _)
  have e₁' : WalkHomotopic (CutSystem.cells F n) p' (.cons (hX.adj' hY' hce) .nil) :=
    hp'.unique o (.edge _)
  have e₂' : WalkHomotopic (CutSystem.cells F n) q'
      (.cons (hY'.adj hZ₁ hdam.symm) (.cons (hZ₁.adj hZ hdbm) .nil)) :=
    hq'.unique o (hY'.stepWalk hZ₁ hZ hab hdam.symm hdbm)
  have s₁ : WalkHomotopic (CutSystem.cells F n)
      (.cons (hX₁.adj hY hdbm) (.cons (hY.adj' hZ hce) .nil))
      (.cons (hX₁.adj' hZ₁ hce) (.cons (hZ₁.adj hZ hdbm) .nil)) :=
    hX₁.square_homotopic hY hZ hZ₁ hij hdbm hce _ _ _ _
  have s₂ : WalkHomotopic (CutSystem.cells F n)
      (.cons (hX.adj hX₁ hdam.symm) (.cons (hX₁.adj' hZ₁ hce) .nil))
      (.cons (hX.adj' hY' hce) (.cons (hY'.adj hZ₁ hdam.symm) .nil)) :=
    hX.square_homotopic hX₁ hZ₁ hY' hij hdam.symm hce _ _ _ _
  exact ((((e₁.append e₂).trans (s₁.cons _)).trans
    (s₂.append_right (.cons (hZ₁.adj hZ hdbm) .nil)))).trans (e₁'.append e₂').symm

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A replacement of one curve by one missing it, with a renumbering, is a neutral step. -/
private theorem isNeutralStep_of_pair {u v : CutVertex n F} {σ : Equiv.Perm (Fin n)} {k : Fin n}
    (hd : Disjoint (u.curve k).range (v.curve (σ k)).range)
    (h : ∀ l, l ≠ k → (u.curve l).range = (v.curve (σ l)).range) : u.IsNeutralStep v :=
  .inr ⟨k, σ, hd, h⟩

/-- Two disjoint changes in two places commute when the two curves of one place make a system. -/
private theorem square_homotopic_completing (hij : i ≠ j) (hX : IsPair o x i j a c S)
    (hY : IsPair o x i j b c T) (hZ : IsPair o x i j b e U) (hY' : IsPair o x i j a e V)
    (hab : Disjoint a.range b.range) (hce : Disjoint c.range e.range)
    (hn : IsPreconnected ((x.offPair i j \ a.range) \ b.range))
    {p : (CutSystem.moveGraph F n).Walk S T} {q : (CutSystem.moveGraph F n).Walk T U}
    {p' : (CutSystem.moveGraph F n).Walk S V} {q' : (CutSystem.moveGraph F n).Walk V U}
    (hp : StepWalk o p) (hq : StepWalk o q) (hp' : StepWalk o p') (hq' : StepWalk o q') :
    WalkHomotopic (CutSystem.cells F n) (p.append q) (p'.append q') := by
  obtain ⟨ha, -, hac, -⟩ := hX.subset_disjoint_isPreconnected hij
  obtain ⟨hb, -, hbc, -⟩ := hY.subset_disjoint_isPreconnected hij
  obtain ⟨-, -, hbe, -⟩ := hZ.subset_disjoint_isPreconnected hij
  obtain ⟨-, -, hae, -⟩ := hY'.subset_disjoint_isPreconnected hij
  obtain ⟨-, hnb⟩ := isPreconnected_diff_of_diff_diff isOpen_offPair a b hn
  obtain ⟨s, hs, has, has1⟩ := exists_dual o (isOpen_offPair.sdiff b.isCompact_range.isClosed)
    (subset_sdiff.2 ⟨ha, hab⟩) (by rwa [Set.sdiff_sdiff_comm])
  obtain ⟨hsW, hsb⟩ := subset_sdiff.1 hs
  obtain ⟨t, ht, hbt, hbt1⟩ := exists_dual o isOpen_offPair hb hnb
  obtain ⟨w, hwi, hwj, hw⟩ := exists_vertex_pair o x hij ha hb hab hsW ⟨has, has1⟩ hsb ht ⟨hbt, hbt1⟩
  obtain ⟨u, hui, huj, hu, rfl⟩ := hX
  obtain ⟨y, hyi, hyj, hy, rfl⟩ := hY
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := hZ
  obtain ⟨y', hy'i, hy'j, hy', rfl⟩ := hY'
  have hσ : ∀ l, l ≠ i → l ≠ j → Equiv.swap i j l = l := fun l =>
    Equiv.swap_apply_of_ne_of_ne
  have huw : u.IsNeutralStep w := isNeutralStep_of_pair (σ := 1) (k := j)
    (by rw [huj, Equiv.Perm.one_apply, hwj]; exact hbc.symm) fun l hl => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hui, Equiv.Perm.one_apply, hwi]
      · rw [hu l hli hl, Equiv.Perm.one_apply, hw l hli hl]
  have hy'w : y'.IsNeutralStep w := isNeutralStep_of_pair (σ := 1) (k := j)
    (by rw [hy'j, Equiv.Perm.one_apply, hwj]; exact hbe.symm) fun l hl => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hy'i, Equiv.Perm.one_apply, hwi]
      · rw [hy' l hli hl, Equiv.Perm.one_apply, hw l hli hl]
  have hwz : w.IsNeutralStep z := isNeutralStep_of_pair (σ := Equiv.swap i j) (k := i)
    (by rw [hwi, Equiv.swap_apply_left, hzj]; exact hae) fun l hl => by
      rcases eq_or_ne l j with rfl | hlj
      · rw [hwj, Equiv.swap_apply_right, hzi]
      · rw [hw l hl hlj, hσ l hl hlj, hz l hl hlj]
  have hyw : y.IsNeutralStep w := isNeutralStep_of_pair (σ := Equiv.swap i j) (k := j)
    (by rw [hyj, Equiv.swap_apply_right, hwi]; exact hac.symm) fun l hl => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hyi, Equiv.swap_apply_left, hwj]
      · rw [hy l hli hl, hσ l hli hl, hw l hli hl]
  have huy : u.IsNeutralStep y := isNeutralStep_of_pair (σ := 1) (k := i)
    (by rw [hui, Equiv.Perm.one_apply, hyi]; exact hab) fun l hl => by
      rcases eq_or_ne l j with rfl | hlj
      · rw [huj, Equiv.Perm.one_apply, hyj]
      · rw [hu l hl hlj, Equiv.Perm.one_apply, hy l hl hlj]
  have huy' : u.IsNeutralStep y' := isNeutralStep_of_pair (σ := 1) (k := j)
    (by rw [huj, Equiv.Perm.one_apply, hy'j]; exact hce) fun l hl => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hui, Equiv.Perm.one_apply, hy'i]
      · rw [hu l hli hl, Equiv.Perm.one_apply, hy' l hli hl]
  have hyz : y.IsNeutralStep z := isNeutralStep_of_pair (σ := 1) (k := j)
    (by rw [hyj, Equiv.Perm.one_apply, hzj]; exact hce) fun l hl => by
      rcases eq_or_ne l i with rfl | hli
      · rw [hyi, Equiv.Perm.one_apply, hzi]
      · rw [hy l hli hl, Equiv.Perm.one_apply, hz l hli hl]
  have hy'z : y'.IsNeutralStep z := isNeutralStep_of_pair (σ := 1) (k := i)
    (by rw [hy'i, Equiv.Perm.one_apply, hzi]; exact hab) fun l hl => by
      rcases eq_or_ne l j with rfl | hlj
      · rw [hy'j, Equiv.Perm.one_apply, hzj]
      · rw [hy' l hl hlj, Equiv.Perm.one_apply, hz l hl hlj]
  obtain ⟨r, hr⟩ := exists_stepWalk o (.inl huw)
  obtain ⟨r₁, hr₁⟩ := exists_stepWalk o (.inl hyw)
  obtain ⟨r₂, hr₂⟩ := exists_stepWalk o (.inl hy'w)
  obtain ⟨r₃, hr₃⟩ := exists_stepWalk o (.inl hwz)
  have key : ∀ {v : CutVertex n F} {P : (CutSystem.moveGraph F n).Walk (u.toCutSystem o)
      (v.toCutSystem o)} {Q : (CutSystem.moveGraph F n).Walk (v.toCutSystem o) (z.toCutSystem o)}
      {R : (CutSystem.moveGraph F n).Walk (v.toCutSystem o) (w.toCutSystem o)},
      u.IsNeutralStep v → v.IsNeutralStep w → v.IsNeutralStep z → StepWalk o P → StepWalk o Q →
      StepWalk o R → WalkHomotopic (CutSystem.cells F n) (P.append Q) (r.append r₃) := by
    intro v P Q R huv hvw hvz hP hQ hR
    refine ((neutral_homotopic o hvw hwz hvz hR hr₃ hQ).symm.append_left P).trans ?_
    rw [Walk.append_assoc]
    exact (neutral_homotopic o huv hvw huw hP hR hr).append_right r₃
  exact (key huy hyw hyz hp hq hr₁).trans (key huy' hy'w hy'z hp' hq' hr₂).symm

/-- Two disjoint changes in two places commute. -/
private theorem square_homotopic_disjoint (hij : i ≠ j) (hX : IsPair o x i j a c S)
    (hY : IsPair o x i j b c T) (hZ : IsPair o x i j b e U) (hY' : IsPair o x i j a e V)
    (hab : Disjoint a.range b.range) (hce : Disjoint c.range e.range)
    {p : (CutSystem.moveGraph F n).Walk S T} {q : (CutSystem.moveGraph F n).Walk T U}
    {p' : (CutSystem.moveGraph F n).Walk S V} {q' : (CutSystem.moveGraph F n).Walk V U}
    (hp : StepWalk o p) (hq : StepWalk o q) (hp' : StepWalk o p') (hq' : StepWalk o q') :
    WalkHomotopic (CutSystem.cells F n) (p.append q) (p'.append q') := by
  by_cases hn₁ : IsPreconnected ((x.offPair i j \ a.range) \ b.range)
  · exact square_homotopic_completing hij hX hY hZ hY' hab hce hn₁ hp hq hp' hq'
  by_cases hn₂ : IsPreconnected ((x.offPair i j \ c.range) \ e.range)
  · exact (square_homotopic_completing (x := x) hij.symm
      (by obtain ⟨u, h₁, h₂, h₃, h₄⟩ := hX; exact ⟨u, h₂, h₁, fun k hk hk' => h₃ k hk' hk, h₄⟩)
      (by obtain ⟨u, h₁, h₂, h₃, h₄⟩ := hY'; exact ⟨u, h₂, h₁, fun k hk hk' => h₃ k hk' hk, h₄⟩)
      (by obtain ⟨u, h₁, h₂, h₃, h₄⟩ := hZ; exact ⟨u, h₂, h₁, fun k hk hk' => h₃ k hk' hk, h₄⟩)
      (by obtain ⟨u, h₁, h₂, h₃, h₄⟩ := hY; exact ⟨u, h₂, h₁, fun k hk hk' => h₃ k hk' hk, h₄⟩)
      hce hab (by rwa [offPair_comm]) hp' hq' hp hq).symm
  obtain ⟨ha, hc, hac, hnac⟩ := hX.subset_disjoint_isPreconnected hij
  obtain ⟨hb, -, hbc, hnbc⟩ := hY.subset_disjoint_isPreconnected hij
  obtain ⟨-, he, hbe, hnbe⟩ := hZ.subset_disjoint_isPreconnected hij
  obtain ⟨-, -, hae, hnae⟩ := hY'.subset_disjoint_isPreconnected hij
  obtain ⟨B, E, D, G, hB, hE, hclB, hclE, haB, hcE, haE, hBc, hBE, hD, hDa, hDB, hDc, hDE, hG,
      hGc, hGE, hGa, hGB, hDG⟩ :=
    exists_duals_square o isOpen_offPair ha hb hc he hab hac hae hbc hbe hce
      (isPreconnected_diff_of_diff_diff isOpen_offPair a c hnac).1
      (isPreconnected_diff_of_diff_diff isOpen_offPair b c hnbc).1
      (isPreconnected_diff_of_diff_diff isOpen_offPair a c hnac).2
      (isPreconnected_diff_of_diff_diff isOpen_offPair b e hnbe).2 hnac hnbc hnae hn₁ hn₂
  obtain ⟨T', hBC⟩ := exists_isPair o x hij hB hc hBc hD hDB.symm hDc hG hGc.symm
  obtain rfl : T = T' := hY.eq_of_curveClass_eq hBC hclB.symm rfl
  obtain ⟨U', hBE'⟩ := exists_isPair o x hij hB hE hBE hD hDB.symm hDE hG hGE.symm
  obtain rfl : U = U' := hZ.eq_of_curveClass_eq hBE' hclB.symm hclE.symm
  obtain ⟨V', hAE⟩ := exists_isPair o x hij ha hE haE hD hDa.symm hDE hG hGE.symm
  obtain rfl : V = V' := hY'.eq_of_curveClass_eq hAE rfl hclE.symm
  obtain ⟨S₁, hdc⟩ := exists_isPair o x hij hD hc hDc ha hDa hac hG hGc.symm
  obtain ⟨S₂, hag⟩ := exists_isPair o x hij ha hG hGa.symm hD hDa.symm hDG hc hGc
  obtain ⟨S₃, hdg⟩ := exists_isPair o x hij hD hG hDG ha hDa hGa.symm hc hGc
  obtain ⟨S₄, hbg⟩ := exists_isPair o x hij hB hG hGB.symm hD hDB.symm hDG hc hGc
  obtain ⟨S₅, hde⟩ := exists_isPair o x hij hD hE hDE ha hDa haE hG hGE.symm
  have g₁ := hX.adj hdc hDa.symm
  have g₂ := hdc.adj hBC hDB
  have g₃ := hBC.adj' hbg hGc.symm
  have g₄ := hbg.adj' hBE' hGE
  have g₅ := hX.adj' hag hGc.symm
  have g₆ := hag.adj' hAE hGE
  have g₇ := hAE.adj hde hDa.symm
  have g₈ := hde.adj hBE' hDB
  have k₁ := hdc.adj' hdg hGc.symm
  have k₂ := hdg.adj hbg hDB
  have k₃ := hag.adj hdg hDa.symm
  have k₄ := hdg.adj' hde hGE
  have e₁ : WalkHomotopic (CutSystem.cells F n) p (.cons g₁ (.cons g₂ .nil)) :=
    hp.unique o (hX.stepWalk hdc hBC haB hDa.symm hDB)
  have e₂ : WalkHomotopic (CutSystem.cells F n) q (.cons g₃ (.cons g₄ .nil)) :=
    hq.unique o (hBC.swap.stepWalk hbg.swap hBE'.swap hcE hGc.symm hGE)
  have e₁' : WalkHomotopic (CutSystem.cells F n) p' (.cons g₅ (.cons g₆ .nil)) :=
    hp'.unique o (hX.swap.stepWalk hag.swap hAE.swap hcE hGc.symm hGE)
  have e₂' : WalkHomotopic (CutSystem.cells F n) q' (.cons g₇ (.cons g₈ .nil)) :=
    hq'.unique o (hAE.stepWalk hde hBE' haB hDa.symm hDB)
  have s₁ : WalkHomotopic (CutSystem.cells F n) (.cons g₂ (.cons g₃ .nil))
      (.cons k₁ (.cons k₂ .nil)) :=
    hdc.square_homotopic hBC hbg hdg hij hDB hGc.symm g₂ g₃ k₁ k₂
  have s₂ : WalkHomotopic (CutSystem.cells F n) (.cons g₁ (.cons k₁ .nil))
      (.cons g₅ (.cons k₃ .nil)) :=
    hX.square_homotopic hdc hdg hag hij hDa.symm hGc.symm g₁ k₁ g₅ k₃
  have s₃ : WalkHomotopic (CutSystem.cells F n) (.cons k₂ (.cons g₄ .nil))
      (.cons k₄ (.cons g₈ .nil)) :=
    hdg.square_homotopic hbg hBE' hde hij hDB hGE k₂ g₄ k₄ g₈
  have s₄ : WalkHomotopic (CutSystem.cells F n) (.cons k₃ (.cons k₄ .nil))
      (.cons g₆ (.cons g₇ .nil)) :=
    hag.square_homotopic hdg hde hAE hij hDa.symm hGE k₃ k₄ g₆ g₇
  exact ((((e₁.append e₂).trans ((s₁.append_right (.cons g₄ .nil)).cons g₁)).trans
    (s₂.append_right (.cons k₂ (.cons g₄ .nil)))).trans ((s₃.cons k₃).cons g₅)).trans
    (((s₄.append_right (.cons g₈ .nil)).cons g₅).trans (e₁'.append e₂').symm)

/-- The walks of two steps in different places commute. -/
theorem square_homotopic_of_steps (o : ManifoldOrientation (𝓡 2) F) {x y y' z : CutVertex n F}
    {i j : Fin n} (hij : i ≠ j) (hxy : IsStepAt i x y) (hyz : IsStepAt j y z)
    (hxy' : IsStepAt j x y') (hy'z : IsStepAt i y' z)
    {p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o)}
    {q : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) (z.toCutSystem o)}
    {p' : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y'.toCutSystem o)}
    {q' : (CutSystem.moveGraph F n).Walk (y'.toCutSystem o) (z.toCutSystem o)}
    (hp : StepWalk o p) (hq : StepWalk o q) (hp' : StepWalk o p') (hq' : StepWalk o q') :
    WalkHomotopic (CutSystem.cells F n) (p.append q) (p'.append q') := by
  have r₁ : ∀ k, k ≠ i → (y.curve k).range = (x.curve k).range := fun k hk =>
    (hxy.elim (fun h => h.2 k hk) fun h => h.2 k hk).symm
  have r₂ : ∀ k, k ≠ j → (y'.curve k).range = (x.curve k).range := fun k hk =>
    (hxy'.elim (fun h => h.2 k hk) fun h => h.2 k hk).symm
  have r₃ : ∀ k, k ≠ j → (z.curve k).range = (y.curve k).range := fun k hk =>
    (hyz.elim (fun h => h.2 k hk) fun h => h.2 k hk).symm
  have r₄ : ∀ k, k ≠ i → (z.curve k).range = (y'.curve k).range := fun k hk =>
    (hy'z.elim (fun h => h.2 k hk) fun h => h.2 k hk).symm
  have hX : IsPair o x i j (x.curve i) (x.curve j) (x.toCutSystem o) :=
    ⟨x, rfl, rfl, fun _ _ _ => rfl, rfl⟩
  have hY : IsPair o x i j (y.curve i) (x.curve j) (y.toCutSystem o) :=
    ⟨y, rfl, r₁ j hij.symm, fun k hk _ => r₁ k hk, rfl⟩
  have hZ : IsPair o x i j (y.curve i) (y'.curve j) (z.toCutSystem o) :=
    ⟨z, r₃ i hij, r₄ j hij.symm, fun k hki hkj => (r₃ k hkj).trans (r₁ k hki), rfl⟩
  have hY' : IsPair o x i j (x.curve i) (y'.curve j) (y'.toCutSystem o) :=
    ⟨y', r₂ i hij, rfl, fun k _ hkj => r₂ k hkj, rfl⟩
  rcases hxy with hi | hi <;> rcases hxy' with hj | hj
  · exact square_homotopic_disjoint hij hX hY hZ hY' hi.1 hj.1 hp hq hp' hq'
  · exact square_homotopic_mixed hij hX hY hZ hY' hi.1 hj.1 hp hq hp' hq'
  · exact (square_homotopic_mixed (x := x) hij.symm
      ⟨x, rfl, rfl, fun _ _ _ => rfl, rfl⟩
      ⟨y', rfl, r₂ i hij, fun k hk _ => r₂ k hk, rfl⟩
      ⟨z, r₄ j hij.symm, r₃ i hij, fun k hkj hki => (r₃ k hkj).trans (r₁ k hki), rfl⟩
      ⟨y, r₁ j hij.symm, rfl, fun k _ hki => r₁ k hki, rfl⟩ hj.1 hi.1 hp' hq' hp hq).symm
  · have h₁ := hX.adj hY hi.1
    have h₂ := hY.adj' hZ hj.1
    have h₃ := hX.adj' hY' hj.1
    have h₄ := hY'.adj hZ hi.1
    exact ((hp.unique o (.edge h₁)).append (hq.unique o (.edge h₂))).trans
      ((hX.square_homotopic hY hZ hY' hij hi.1 hj.1 h₁ h₂ h₃ h₄).trans
        ((hp'.unique o (.edge h₃)).append (hq'.unique o (.edge h₄))).symm)

/-- A slide: a disjoint step followed by a simple one to a curve crossing both once is that simple
step. -/
theorem slide_homotopic (o : ManifoldOrientation (𝓡 2) F) {x y z : CutVertex n F} {i : Fin n}
    (hxy : IsDisjointStepAt i x y) (hyz : IsSimpleStepAt i y z) (hxz : IsSimpleStepAt i x z)
    {p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o)}
    {q : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) (z.toCutSystem o)}
    {r : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (z.toCutSystem o)}
    (hp : StepWalk o p) (hq : StepWalk o q) (hr : StepWalk o r) :
    WalkHomotopic (CutSystem.cells F n) (p.append q) r := by
  refine ((hp.unique o (StepWalk.of_steps o hxy hxz hyz.symm)).append
    (hq.unique o (.edge (adj_of_isSimpleStepAt o hyz)))).trans
    (WalkHomotopic.trans ?_ (hr.unique o (.edge (adj_of_isSimpleStepAt o hxz))).symm)
  exact WalkHomotopic.backtrack (.cons (adj_of_isSimpleStepAt o hxz) .nil)
    (adj_of_isSimpleStepAt o hyz.symm) .nil

/-- Three simple steps round one place give a triangle. -/
theorem triangle_homotopic_of_steps (o : ManifoldOrientation (𝓡 2) F) {x y z : CutVertex n F}
    {i : Fin n} (hxy : IsSimpleStepAt i x y) (hyz : IsSimpleStepAt i y z)
    (hxz : IsSimpleStepAt i x z)
    {p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o)}
    {q : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) (z.toCutSystem o)}
    {r : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (z.toCutSystem o)}
    (hp : StepWalk o p) (hq : StepWalk o q) (hr : StepWalk o r) :
    WalkHomotopic (CutSystem.cells F n) (p.append q) r :=
  ((hp.unique o (.edge (adj_of_isSimpleStepAt o hxy))).append
    (hq.unique o (.edge (adj_of_isSimpleStepAt o hyz)))).trans
    ((triangle_homotopic o (x.range_subset_off i) (off_congr hxy.2 ▸ y.range_subset_off i)
      (off_congr hxz.2 ▸ z.range_subset_off i) hxy.1 hyz.1 hxz.1.symm (x.range_curveClass i)
      (classesOff_congr hxy.2 ▸ y.range_curveClass i) (classesOff_congr hxz.2 ▸ z.range_curveClass i)
      _ _ (adj_of_isSimpleStepAt o hxz)).trans
      (hr.unique o (.edge (adj_of_isSimpleStepAt o hxz))).symm)

end FurtherProofs.DInvariant.Canon.CutVertex
