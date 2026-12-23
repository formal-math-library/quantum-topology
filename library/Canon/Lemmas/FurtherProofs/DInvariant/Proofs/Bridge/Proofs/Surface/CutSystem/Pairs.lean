import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Steps

/-!
# Two places of a vertex

Cut systems which agree with a vertex off two places, their edges, detours, triangles, squares and
pentagons.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.exists_isPair`
* `FurtherProofs.DInvariant.Canon.CutVertex.IsPair.square_homotopic`,
  `FurtherProofs.DInvariant.Canon.CutVertex.IsPair.pentagon_homotopic` -/

noncomputable section

open Set Function Filter Surface SimpleGraph

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

/-- The complement of the curves outside two places. -/
def offPair (x : CutVertex n F) (i j : Fin n) : Set F :=
  (⋃ k ∈ {k | k ≠ i ∧ k ≠ j}, (x.curve k).range)ᶜ

/-- The classes outside two places. -/
def classesPair (x : CutVertex n F) (i j : Fin n) : Set (CurveClass F) :=
  (fun k => (x.curve k).curveClass) '' {k | k ≠ i ∧ k ≠ j}

/-- The system of a vertex with given curves in two places and those of `x` in the others. -/
def IsPair (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (i j : Fin n)
    (p q : SimpleClosedCurve (𝓡 2) F) (S : CutSystem F n) : Prop :=
  ∃ z : CutVertex n F, (z.curve i).range = p.range ∧ (z.curve j).range = q.range ∧
    (∀ k, k ≠ i → k ≠ j → (z.curve k).range = (x.curve k).range) ∧ z.toCutSystem o = S

variable {o : ManifoldOrientation (𝓡 2) F} {x : CutVertex n F} {i j : Fin n}
  {p p' q q' r : SimpleClosedCurve (𝓡 2) F} {S T U V R : CutSystem F n}

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- The complement of the other places is open. -/
theorem isOpen_offPair : IsOpen (x.offPair i j) :=
  ((Set.toFinite _).isClosed_biUnion fun k _ => (x.curve k).isCompact_range.isClosed).isOpen_compl

omit [T2Space F] [CompactSpace F] [ConnectedSpace F] in
/-- The complement of the other places is connected. -/
theorem isPreconnected_offPair : IsPreconnected (x.offPair i j) :=
  x.isCutSystem.isPreconnected_compl _

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A point is in the complement when it is on none of those curves. -/
theorem mem_offPair {z : F} :
    z ∈ x.offPair i j ↔ ∀ k, k ≠ i → k ≠ j → z ∉ (x.curve k).range := by
  simp [offPair]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- The two places are interchangeable. -/
theorem offPair_comm : x.offPair i j = x.offPair j i := by
  ext z
  simp only [mem_offPair]
  exact ⟨fun h k hk hk' => h k hk' hk, fun h k hk hk' => h k hk' hk⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- A curve of a vertex which agrees outside the two places lies in the complement. -/
theorem range_subset_offPair {z : CutVertex n F}
    (hz : ∀ k, k ≠ i → k ≠ j → (z.curve k).range = (x.curve k).range) {l : Fin n}
    (hl : l = i ∨ l = j) : (z.curve l).range ⊆ x.offPair i j := fun w hw =>
  mem_offPair.2 fun k hki hkj hwk =>
    disjoint_left.1 (z.isCutSystem.1 (show l ≠ k by rintro rfl; exact hl.elim hki hkj)) hw
      (hz k hki hkj ▸ hwk)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- What the two curves of such a vertex leave of the complement is connected. -/
theorem isPreconnected_offPair_diff_diff {z : CutVertex n F}
    (hz : ∀ k, k ≠ i → k ≠ j → (z.curve k).range = (x.curve k).range) :
    IsPreconnected ((x.offPair i j \ (z.curve i).range) \ (z.curve j).range) := by
  convert z.isCutSystem.2.isPreconnected using 1
  ext w
  simp only [Set.mem_sdiff, mem_offPair, mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h k hk => ?_, fun h => ⟨⟨fun k hki hkj hk => h k (hz k hki hkj ▸ hk), h i⟩, h j⟩⟩
  by_cases hki : k = i
  · exact h.1.2 (hki ▸ hk)
  by_cases hkj : k = j
  · exact h.2 (hkj ▸ hk)
  · exact h.1.1 k hki hkj (hz k hki hkj ▸ hk)

omit [CompactSpace F] [ConnectedSpace F] in
/-- Two disjoint curves of the complement with duals there, that of the first missing the second,
make a vertex with the curves of the other places. -/
theorem exists_vertex_pair (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (hij : i ≠ j)
    (hp : p.range ⊆ x.offPair i j) (hq : q.range ⊆ x.offPair i j) (hpq : Disjoint p.range q.range)
    {s t : SimpleClosedCurve (𝓡 2) F} (hs : s.range ⊆ x.offPair i j) (hps : p.MeetsOnce s)
    (hsq : Disjoint s.range q.range) (ht : t.range ⊆ x.offPair i j) (hqt : q.MeetsOnce t) :
    ∃ z : CutVertex n F, z.curve i = p ∧ z.curve j = q ∧
      ∀ k, k ≠ i → k ≠ j → z.curve k = x.curve k := by
  set W := x.offPair i j
  have hnq : IsPreconnected (W \ q.range) := isPreconnected_diff_of_odd o isOpen_offPair
    isPreconnected_offPair hq ht hqt.1 (by rw [hqt.2]; exact odd_one)
  have hn : IsPreconnected ((W \ q.range) \ p.range) := isPreconnected_diff_of_odd o
    (isOpen_offPair.sdiff q.isCompact_range.isClosed) hnq (subset_sdiff.2 ⟨hp, hpq⟩)
    (subset_sdiff.2 ⟨hs, hsq⟩) hps.1 (by rw [hps.2]; exact odd_one)
  let e : Fin 2 ≃ {k : Fin n // k ∉ {k | k ≠ i ∧ k ≠ j}} :=
    { toFun := ![⟨i, fun h => h.1 rfl⟩, ⟨j, fun h => h.2 rfl⟩]
      invFun := fun k => if k.1 = i then 0 else 1
      left_inv := Fin.forall_fin_two.2 ⟨by simp, by simp [hij.symm]⟩
      right_inv := fun k => by
        by_cases h : k.1 = i
        · simp only [if_pos h]; exact Subtype.ext h.symm
        · simp only [if_neg h]
          refine Subtype.ext (Eq.symm (?_ : k.1 = j))
          by_contra h'
          exact k.2 ⟨h, h'⟩ }
  obtain ⟨z, hzs, hze⟩ := exists_eq_of_isSystemIn o x {k | k ≠ i ∧ k ≠ j} e (w := ![p, q])
    ⟨Fin.forall_fin_two.2 ⟨hp, hq⟩, by
      intro k l hkl
      fin_cases k <;> fin_cases l
      exacts [absurd rfl hkl, hpq, hpq.symm, absurd rfl hkl], by
      have hu : (⋃ k : Fin 2, (![p, q] k).range) = q.range ∪ p.range := by
        ext w
        simp [Fin.exists_fin_two, or_comm]
      rw [hu, ← Set.sdiff_sdiff]
      exact hn⟩
  exact ⟨z, hze 0, hze 1, fun k hki hkj => hzs k ⟨hki, hkj⟩⟩

/-- Two disjoint curves of the complement with duals there, that of the first missing the second,
make a system with the curves of the other places. -/
theorem exists_isPair (o : ManifoldOrientation (𝓡 2) F) (x : CutVertex n F) (hij : i ≠ j)
    (hp : p.range ⊆ x.offPair i j) (hq : q.range ⊆ x.offPair i j) (hpq : Disjoint p.range q.range)
    {s t : SimpleClosedCurve (𝓡 2) F} (hs : s.range ⊆ x.offPair i j) (hps : p.MeetsOnce s)
    (hsq : Disjoint s.range q.range) (ht : t.range ⊆ x.offPair i j) (hqt : q.MeetsOnce t) :
    ∃ S : CutSystem F n, IsPair o x i j p q S := by
  obtain ⟨z, hzi, hzj, hz⟩ := exists_vertex_pair o x hij hp hq hpq hs hps hsq ht hqt
  exact ⟨z.toCutSystem o, z, by rw [hzi], by rw [hzj], fun k hi hj => by rw [hz k hi hj], rfl⟩

/-- The classes of such a system. -/
theorem IsPair.curves_eq (h : IsPair o x i j p q S) :
    S.curves = insert p.curveClass (insert q.curveClass (x.classesPair i j)) := by
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := h
  rw [← SimpleClosedCurve.curveClass_eq_of_range_eq hzi,
    ← SimpleClosedCurve.curveClass_eq_of_range_eq hzj]
  show (Set.range fun k => (z.curve k).curveClass) = _
  ext c
  simp only [classesPair, mem_range, mem_insert_iff, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ => ?_, ?_⟩
  · rcases eq_or_ne k i with rfl | hki
    · exact .inl hk.symm
    rcases eq_or_ne k j with rfl | hkj
    · exact .inr (.inl hk.symm)
    · exact .inr (.inr ⟨k, ⟨hki, hkj⟩,
        (SimpleClosedCurve.curveClass_eq_of_range_eq (hz k hki hkj)).symm.trans hk⟩)
  · rintro (rfl | rfl | ⟨k, ⟨hki, hkj⟩, rfl⟩)
    exacts [⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, SimpleClosedCurve.curveClass_eq_of_range_eq (hz k hki hkj)⟩]

/-- Curves of the same classes give the same system. -/
theorem IsPair.eq_of_curveClass_eq (h : IsPair o x i j p q S) (h' : IsPair o x i j p' q' T)
    (hp : p.curveClass = p'.curveClass) (hq : q.curveClass = q'.curveClass) : S = T :=
  CutSystem.ext (by rw [h.curves_eq, h'.curves_eq, hp, hq])

/-- The same system in the exchanged places. -/
theorem IsPair.swap (h : IsPair o x i j p q S) : IsPair o x i j q p S := by
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := h
  obtain ⟨z', hz', -⟩ := exists_renumber z (Equiv.swap i j)
  refine ⟨z', by rw [hz', Equiv.swap_apply_left, hzj], by rw [hz', Equiv.swap_apply_right, hzi],
    fun k hki hkj => by rw [hz', Equiv.swap_apply_of_ne_of_ne hki hkj, hz k hki hkj],
    CutSystem.ext ?_⟩
  show (Set.range fun k => (z'.curve k).curveClass) = Set.range fun k => (z.curve k).curveClass
  simp only [hz']
  exact (Equiv.swap i j).surjective.range_comp fun k => (z.curve k).curveClass

/-- The classes of the two curves of such a system and those of the others. -/
theorem IsPair.spec (h : IsPair o x i j p q S) (hij : i ≠ j) :
    p.curveClass.intersection q.curveClass = 0 ∧ IsPreconnected p.rangeᶜ ∧
      IsPreconnected q.rangeᶜ ∧ (x.classesPair i j).ncard + 2 = n := by
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := h
  refine ⟨intersection_curveClass_eq_zero (hzi ▸ hzj ▸ z.isCutSystem.1 hij),
    hzi ▸ z.isPreconnected_compl_curve i, hzj ▸ z.isPreconnected_compl_curve j, ?_⟩
  have he : x.classesPair i j = (fun k => (z.curve k).curveClass) '' ({i, j} : Set (Fin n))ᶜ := by
    rw [show ({i, j} : Set (Fin n))ᶜ = {k | k ≠ i ∧ k ≠ j} by ext; simp]
    exact image_congr fun k hk => (SimpleClosedCurve.curveClass_eq_of_range_eq (hz k hk.1 hk.2)).symm
  rw [he, ncard_image_of_injective _ (z.injective_curveClass o), ← ncard_pair hij, add_comm,
    ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A change of the first curve by one crossing it once is an edge. -/
theorem IsPair.adj (h : IsPair o x i j p q S) (h' : IsPair o x i j p' q T)
    (hm : p.MeetsOnce p') : (CutSystem.moveGraph F n).Adj S T := by
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := h
  obtain ⟨z', hzi', hzj', hz', rfl⟩ := h'
  refine adj_of_isSimpleStepAt o (i := i)
    ⟨((hm.of_range_eq hzi.symm).symm.of_range_eq hzi'.symm).symm, fun k hk => ?_⟩
  rcases eq_or_ne k j with rfl | hkj
  exacts [hzj.trans hzj'.symm, (hz k hk hkj).trans (hz' k hk hkj).symm]

/-- A change of the second curve by one crossing it once is an edge. -/
theorem IsPair.adj' (h : IsPair o x i j p q S) (h' : IsPair o x i j p q' T)
    (hm : q.MeetsOnce q') : (CutSystem.moveGraph F n).Adj S T :=
  h.swap.adj h'.swap hm

/-- A change of the first curve by one missing it has a detour through one crossing both. -/
theorem IsPair.stepWalk (h : IsPair o x i j p q S) (hR : IsPair o x i j r q R)
    (h' : IsPair o x i j p' q T) (hd : Disjoint p.range p'.range) (hm : p.MeetsOnce r)
    (hm' : r.MeetsOnce p') :
    StepWalk o (.cons (h.adj hR hm) (.cons (hR.adj h' hm') .nil)) := by
  obtain ⟨z, hzi, hzj, hz, rfl⟩ := h
  obtain ⟨w, hwi, hwj, hw, rfl⟩ := hR
  obtain ⟨z', hzi', hzj', hz', rfl⟩ := h'
  refine StepWalk.of_steps o (i := i) (x := z) (R := w) (y := z') ⟨hzi ▸ hzi' ▸ hd, fun k hk => ?_⟩
    ⟨((hm.of_range_eq hzi.symm).symm.of_range_eq hwi.symm).symm, fun k hk => ?_⟩
    ⟨((hm'.of_range_eq hwi.symm).symm.of_range_eq hzi'.symm).symm, fun k hk => ?_⟩
  all_goals rcases eq_or_ne k j with rfl | hkj
  exacts [hzj.trans hzj'.symm, (hz k hk hkj).trans (hz' k hk hkj).symm, hzj.trans hwj.symm,
    (hz k hk hkj).trans (hw k hk hkj).symm, hwj.trans hzj'.symm,
    (hw k hk hkj).trans (hz' k hk hkj).symm]

/-- Two changes in the two places commute. -/
theorem IsPair.square_homotopic (hS : IsPair o x i j p q S) (hT : IsPair o x i j p' q T)
    (hU : IsPair o x i j p' q' U) (hV : IsPair o x i j p q' V) (hij : i ≠ j)
    (hp : p.MeetsOnce p') (hq : q.MeetsOnce q') (h₁ : (CutSystem.moveGraph F n).Adj S T)
    (h₂ : (CutSystem.moveGraph F n).Adj T U) (h₃ : (CutSystem.moveGraph F n).Adj S V)
    (h₄ : (CutSystem.moveGraph F n).Adj V U) :
    WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil)) (.cons h₃ (.cons h₄ .nil)) := by
  obtain ⟨hpq, hnp, hnq, hn⟩ := hS.spec hij
  exact CutSystem.IsSquare.walkHomotopic ⟨x.classesPair i j, p.curveClass, p'.curveClass,
    q.curveClass, q'.curveClass, hn, hS.curves_eq, hT.curves_eq, hU.curves_eq, hV.curves_eq,
    intersection_curveClass_eq_one o hp.1 hp.2 hnp, intersection_curveClass_eq_one o hq.1 hq.2 hnq,
    hpq, (hV.spec hij).1, (hT.spec hij).1, (hU.spec hij).1⟩ h₁ h₂ h₃ h₄

/-- Three curves in the first place crossing each other once bound a triangle. -/
theorem IsPair.triangle_homotopic (hS : IsPair o x i j p q S) (hT : IsPair o x i j p' q T)
    (hU : IsPair o x i j r q U) (hij : i ≠ j) (hp : p.MeetsOnce p') (hp' : p'.MeetsOnce r)
    (hr : r.MeetsOnce p) (h₁ : (CutSystem.moveGraph F n).Adj S T)
    (h₂ : (CutSystem.moveGraph F n).Adj T U) (h₃ : (CutSystem.moveGraph F n).Adj S U) :
    WalkHomotopic (CutSystem.cells F n) (.cons h₁ (.cons h₂ .nil)) (.cons h₃ .nil) := by
  obtain ⟨-, hnp, -, hn⟩ := hS.spec hij
  have hq : q.curveClass ∉ x.classesPair i j := by
    obtain ⟨z, -, hzj, hz, -⟩ := hS
    rintro ⟨k, hk, e⟩
    refine hk.2 (z.injective_curveClass o ?_)
    show (z.curve k).curveClass = (z.curve j).curveClass
    rw [SimpleClosedCurve.curveClass_eq_of_range_eq (hz k hk.1 hk.2),
      SimpleClosedCurve.curveClass_eq_of_range_eq hzj]
    exact e
  exact CutSystem.IsTriangle.walkHomotopic ⟨insert q.curveClass (x.classesPair i j), p.curveClass,
    p'.curveClass, r.curveClass, by
      rw [ncard_insert_of_notMem hq ((Set.toFinite _).image _)]; omega,
    hS.curves_eq, hT.curves_eq, hU.curves_eq,
    intersection_curveClass_eq_one o hp.1 hp.2 hnp,
    intersection_curveClass_eq_one o hp'.1 hp'.2 (hT.spec hij).2.1,
    intersection_curveClass_eq_one o hr.1 hr.2 (hU.spec hij).2.1⟩ h₁ h₂ h₃

/-- Five curves, each crossing its neighbours once, bound a pentagon. -/
theorem IsPair.pentagon_homotopic {a b c d e : SimpleClosedCurve (𝓡 2) F}
    {S₀ S₁ S₂ S₃ S₄ : CutSystem F n} (h0 : IsPair o x i j a c S₀) (h1 : IsPair o x i j a d S₁)
    (h2 : IsPair o x i j b d S₂) (h3 : IsPair o x i j b e S₃) (h4 : IsPair o x i j c e S₄)
    (hij : i ≠ j) (hab : a.MeetsOnce b) (hbc : b.MeetsOnce c) (hcd : c.MeetsOnce d)
    (hde : d.MeetsOnce e) (hea : e.MeetsOnce a) (g₀ : (CutSystem.moveGraph F n).Adj S₀ S₁)
    (g₁ : (CutSystem.moveGraph F n).Adj S₁ S₂) (g₂ : (CutSystem.moveGraph F n).Adj S₂ S₃)
    (g₃ : (CutSystem.moveGraph F n).Adj S₀ S₄) (g₄ : (CutSystem.moveGraph F n).Adj S₄ S₃) :
    WalkHomotopic (CutSystem.cells F n) (.cons g₀ (.cons g₁ (.cons g₂ .nil)))
      (.cons g₃ (.cons g₄ .nil)) := by
  obtain ⟨hac, hna, hnc, hn⟩ := h0.spec hij
  obtain ⟨had, -, hnd, -⟩ := h1.spec hij
  obtain ⟨hbd, hnb, -, -⟩ := h2.spec hij
  obtain ⟨hbe, -, hne, -⟩ := h3.spec hij
  obtain ⟨hce, -, -, -⟩ := h4.spec hij
  have hsymm : ∀ {u v : CurveClass F}, u.intersection v = 0 → v.intersection u = 0 := by
    intro u v h
    obtain ⟨C, hC, rfl⟩ := u.exists_mk
    obtain ⟨D, hD, rfl⟩ := v.exists_mk
    simpa [geometricIntersection_comm] using h
  refine CutSystem.IsPentagon.walkHomotopic (w := ![S₀, S₁, S₂, S₃, S₄])
    ⟨x.classesPair i j, ![a.curveClass, b.curveClass, c.curveClass, d.curveClass, e.curveClass],
      hn, h0.curves_eq, h1.curves_eq, h2.curves_eq, h3.curves_eq, h4.curves_eq, ?_, ?_⟩
    g₀ g₁ g₂ g₃ g₄ <;> intro k <;> fin_cases k
  exacts [intersection_curveClass_eq_one o hab.1 hab.2 hna,
    intersection_curveClass_eq_one o hbc.1 hbc.2 hnb,
    intersection_curveClass_eq_one o hcd.1 hcd.2 hnc,
    intersection_curveClass_eq_one o hde.1 hde.2 hnd,
    intersection_curveClass_eq_one o hea.1 hea.2 hne, hac, hbd, hce, hsymm had, hsymm hbe]

end FurtherProofs.DInvariant.Canon.CutVertex
