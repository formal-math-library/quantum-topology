/-
Removals, exchanges and Harer's third relation.
-/
import Canon.Lemmas.FurtherNotions.CutComplex.Commute

/-!
# Harer's third relation

Two disjoint cuts that a third curve crosses once each may be exchanged by way of that curve, or by
adding one and removing the other.  The complex of cut systems has this relation in a torus with two
holes, and so it holds on every closed surface.  Harer's relation of six exchanges follows.

## Main results

* `FurtherNotions.CutComplex.exchange_through`: the relation between removals and exchanges.
* `FurtherNotions.CutComplex.exchange_hexagon`: Harer's third relation.
-/

open Set
open scoped Manifold ContDiff

/-- Two ways of two steps are homotopic if a null closed walk of eight steps makes a detour round each
of the last two. -/
theorem Supplements.homotopic_of_octagon {V : Type*} {G : SimpleGraph V}
    {F : ∀ u, Set (G.Walk u u)} {a b c d a' d' c' d'' : V} {ab : G.Adj a b} {bc : G.Adj b c}
    {ad : G.Adj a d} {dc : G.Adj d c} {va : G.Adj a a'} {vd : G.Adj d d'} {ad' : G.Adj a' d'}
    {wc : G.Adj c c'} {wd : G.Adj d d''} {cd' : G.Adj c' d''}
    (h : SimpleGraph.WalkHomotopic F (.cons ab (.cons bc (.cons wc (.cons cd' (.cons wd.symm
      (.cons vd (.cons ad'.symm (.cons va.symm .nil)))))))) .nil)
    (h₁ : SimpleGraph.WalkHomotopic F (.cons ad (.cons vd .nil)) (.cons va (.cons ad' .nil)))
    (h₂ : SimpleGraph.WalkHomotopic F (.cons dc.symm (.cons wd .nil)) (.cons wc (.cons cd' .nil))) :
    SimpleGraph.WalkHomotopic F (.cons ab (.cons bc .nil)) (.cons ad (.cons dc .nil)) := by
  have k₁ := (h₁.reverse.symm.cons vd).trans
    ((SimpleGraph.WalkHomotopic.step_back vd).append_right (.cons ad.symm .nil))
  have k₂ := (h₂.symm.append_right (.cons wd.symm .nil)).trans
    ((SimpleGraph.WalkHomotopic.step_back wd).cons dc.symm)
  exact .of_append_reverse_nil ((((k₂.append k₁).symm.cons bc).cons ab).trans h)

namespace FurtherNotions.CutComplex

open Surface SimpleGraph Supplements Supplements.CutComplex
open Surface.ESurface.CutSystem (mk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {D : Set (Set S)} {c d e f U : Set S} {g n : ℕ}

/-- In a torus with two holes, two disjoint cuts that a curve crosses once each may be exchanged by
way of that curve, or by adding one and removing the other. -/
theorem _root_.Supplements.CutComplex.exchange_through_of_torus {x y : Set S}
    {C P Q R Cx Px Qy Py : Set (Set S)} {hC : X.IsCutSystem C} {hP : X.IsCutSystem P}
    {hQ : X.IsCutSystem Q} {hR : X.IsCutSystem R} {hCx : X.IsCutSystem Cx} {hPx : X.IsCutSystem Px}
    {hQy : X.IsCutSystem Qy} {hPy : X.IsCutSystem Py} (hU : IsHoledTorus I D U 2)
    (hcU : c ∪ d ∪ e ⊆ U) (hcd : Disjoint c d) (hx : IsEnclosedBy I D c e x)
    (hy : IsEnclosedBy I D d e y) (eC : C = insert c D) (eP : P = insert e D) (eQ : Q = insert d D)
    (eR : R = insert c Q) (eCx : Cx = insert x C) (ePx : Px = insert x P) (eQy : Qy = insert y Q)
    (ePy : Py = insert y P) (a₀ : (fullComplex X).Adj (mk C hC) (mk R hR))
    (a₁ : (fullComplex X).Adj (mk R hR) (mk Q hQ)) (a₂ : (fullComplex X).Adj (mk C hC) (mk P hP))
    (a₃ : (fullComplex X).Adj (mk P hP) (mk Q hQ)) (vC : (fullComplex X).Adj (mk C hC) (mk Cx hCx))
    (vP : (fullComplex X).Adj (mk P hP) (mk Px hPx)) (mx : (fullComplex X).Adj (mk Cx hCx) (mk Px hPx))
    (wQ : (fullComplex X).Adj (mk Q hQ) (mk Qy hQy)) (wP : (fullComplex X).Adj (mk P hP) (mk Py hPy))
    (my : (fullComplex X).Adj (mk Qy hQy) (mk Py hPy)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst eC eP eQ eR eCx ePx eQy ePy
  obtain ⟨hce, V, hV, -, hcV⟩ := id hx
  obtain ⟨hde, W, hW, -, hdW⟩ := id hy
  rw [union_singleton] at hV hW
  refine homotopic_of_octagon (va := vC) (vd := vP) (ad' := mx) (wc := wQ) (wd := wP) (cd' := my) ?_
    (exchange_enclose hx rfl rfl rfl rfl ..) (exchange_enclose hy rfl rfl rfl rfl ..)
  refine homotopic_mapLe (q := .nil)
    (p := .cons (adj_of_isMove a₀.ne.symm (isMove_remove (insert_comm ..))).symm
      (.cons (adj_of_isMove a₁.ne (isMove_remove rfl))
      (.cons (adj_of_isMove wQ.ne.symm (isMove_remove rfl)).symm
      (.cons (adj_of_isMove my.ne (isMove_exchange hW hdW hde (insert_comm ..) (insert_comm ..)))
      (.cons (adj_of_isMove wP.ne.symm (isMove_remove rfl))
      (.cons (adj_of_isMove vP.ne.symm (isMove_remove rfl)).symm
      (.cons (adj_of_isMove mx.ne (isMove_exchange hV hcV hce (insert_comm ..) (insert_comm ..))).symm
      (.cons (adj_of_isMove vC.ne.symm (isMove_remove rfl)) .nil)))))))) (.of_mem ⟨[⟨_, hC⟩, ⟨_, hR⟩,
        ⟨_, hQ⟩, ⟨_, hQy⟩, ⟨_, hPy⟩, ⟨_, hP⟩, ⟨_, hPx⟩, ⟨_, hCx⟩], ?_, rfl⟩)
  exact Or.inl (Or.inl (Or.inr ⟨D, U, c, d, e, x, y, hU, hcU, hcd, hx, hy, by
    simp [insert_comm x, insert_comm y]⟩))

/-- Beside the cuts of `D`, two ways from the cut `c` to the cut `d` are homotopic: to add `d` and
remove `c`, and to exchange them by way of `e`. -/
def ExchangesVia (X : ESurface I S) (c e d : Set S) (D : Set (Set S)) : Prop :=
  ∀ (hc : X.IsCutSystem (insert c D)) (hd : X.IsCutSystem (insert d D))
    (he : X.IsCutSystem (insert e D)) (hcd : X.IsCutSystem (insert c (insert d D)))
    (a₀ : (fullComplex X).Adj (mk _ hc) (mk _ hcd)) (a₁ : (fullComplex X).Adj (mk _ hcd) (mk _ hd))
    (a₂ : (fullComplex X).Adj (mk _ hc) (mk _ he)) (a₃ : (fullComplex X).Adj (mk _ he) (mk _ hd)),
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil))

/-- A further cut may be added first. -/
theorem ExchangesVia.of_insert (hS : IsOfType S g n 0) (hce : CrossOnce c e) (hde : CrossOnce d e)
    (hf : IsSimpleClosedCurve f) (hfb : Disjoint f (I.boundary S))
    (hfd : ∀ x ∈ insert c (insert d (insert e D)), Disjoint f x)
    (h : ExchangesVia X c e d (insert f D)) : ExchangesVia X c e d D := by
  intro hc hd he hcd a₀ a₁ a₂ a₃
  have hins : ∀ B ⊆ insert c (insert d (insert e D)), X.IsCutSystem B →
      f ∉ B ∧ X.IsCutSystem (insert f B) := fun B hB h =>
    ⟨notMem_of_disjoint hf fun x hx => hfd x (hB hx),
      isCutSystem_insert h hf hfb fun x hx => hfd x (hB hx)⟩
  obtain ⟨nc, kc⟩ := hins _ (by grind) hc
  obtain ⟨nd, kd⟩ := hins _ (by grind) hd
  obtain ⟨ne, ke⟩ := hins _ (by grind) he
  obtain ⟨ncd, kcd⟩ := hins _ (by grind) hcd
  have pd : d ∉ insert c D := fun h => a₀.ne (by
    congr 1
    rw [insert_comm, insert_eq_of_mem h])
  have pc' : c ∉ insert d D := fun h => a₁.ne (by
    congr 1
    rw [insert_eq_of_mem h])
  rw [insert_comm f] at kc kd ke
  rw [insert_comm f, insert_comm f] at kcd
  have a₀' := adj_insert kc kcd (c := d) (by grind) (insert_comm ..)
  have a₁' := (adj_insert kd kcd (c := c) (by grind) rfl).symm
  have a₂' := adj_exchange kc ke hce rfl rfl
  have a₃' := adj_exchange ke kd hde.symm rfl rfl
  have vc := adj_insert hc kc nc (insert_comm ..)
  have vd := adj_insert hd kd nd (insert_comm ..)
  have ve := adj_insert he ke ne (insert_comm ..)
  have vcd := adj_insert hcd kcd ncd (by rw [insert_comm f, insert_comm f])
  refine .cube (va := vc) (vb := vcd) (vc := ve) (vd := vd) (ab' := a₀') (bd' := a₁') (ac' := a₂')
    (cd' := a₃') ?_ ?_ ?_ ?_ (h ..)
  · exact insert_insert_homotopic (c := d) (d := f) (insert_comm ..)
      (by rw [insert_comm f, insert_comm f]) (insert_comm ..) ..
  · exact (insert_insert_homotopic (c := c) (d := f) rfl (by rw [insert_comm f, insert_comm f])
      (insert_comm ..) a₁.symm vcd vd a₁'.symm).turn
  · exact exchange_insert hS hce rfl rfl (insert_comm ..) (insert_comm ..) ..
  · exact exchange_insert hS hde.symm rfl rfl (insert_comm ..) (insert_comm ..) ..

/-- **The relation between removals and exchanges.** Two disjoint cuts that a curve crosses once
each may be exchanged by way of that curve, or by adding one and removing the other. -/
theorem exchangesVia (hS : IsOfType S g n 0) (hcd : Disjoint c d) (hce : CrossOnce c e)
    (hde : CrossOnce d e) : ExchangesVia X c e d D := by
  intro hc hd he hcd' a₀ a₁ a₂ a₃
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have hK : ∀ {x}, X.IsCutSystem (insert x D) → x ∉ D → Disjoint x (I.boundary S ∪ ⋃₀ D) :=
    fun {x} h hx => (h.disjoint_boundary x (mem_insert x D)).union_right <|
      disjoint_sUnion_right.2 fun y hy => h.pairwise_disjoint (mem_insert x D)
        (mem_insert_of_mem x hy) fun e => hx (e ▸ hy)
  obtain ⟨U, w, w', hw, hw', hww, hU, -, hcU, hdU, heU, hfr, hUK, hT⟩ :=
    exists_twoHoledTorus_interior hS (hc.isSimpleClosedCurve c (mem_insert c D))
      (hd.isSimpleClosedCurve d (mem_insert d D)) (he.isSimpleClosedCurve e (mem_insert e D)) hcd
      hce.symm hde.symm ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞)
        (by simp)).union (isClosed_sUnion hc (subset_insert c D)))
      (fun x hx => Or.inl ((boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two).ge hx))
      (hK hc (notMem_of_crossOnce he hce)) (hK hd (notMem_of_crossOnce he hde))
      (hK he (notMem_of_crossOnce hc hce.symm))
  have hUw : Disjoint (w ∪ w') U := hfr ▸ hU.frontier_eq ▸ disjoint_sdiff_left
  have hwU : w ∪ w' ⊆ closure U := hfr ▸ frontier_subset_closure
  have hwD : ∀ {x y : Set S}, x ⊆ w ∪ w' → y ∈ insert c (insert d (insert e D)) →
      Disjoint x y := by
    rintro x y hx (rfl | rfl | rfl | hy)
    · exact hUw.mono hx hcU
    · exact hUw.mono hx hdU
    · exact hUw.mono hx heU
    · exact hUK.mono (hx.trans hwU) (subset_union_of_subset_right (subset_sUnion_of_mem hy) _)
  have hwb : Disjoint (w ∪ w') (I.boundary S) := hUK.mono hwU subset_union_left
  refine ExchangesVia.of_insert hS hce hde hw (hwb.mono_left subset_union_left)
    (fun x hx => hwD subset_union_left hx) (ExchangesVia.of_insert hS hce hde hw'
      (hwb.mono_left subset_union_right) (fun x hx => ?_) fun kc kd ke kcd b₀ b₁ b₂ b₃ => ?_)
      hc hd he hcd' a₀ a₁ a₂ a₃
  · by_cases h : x = w
    · exact h ▸ hww.symm
    · exact hwD subset_union_right (by grind)
  · obtain ⟨x, hx, hx'⟩ := exists_isEnclosedBy hS hce kc ke
    obtain ⟨y, hy, hy'⟩ := exists_isEnclosedBy hS hde kd ke
    obtain ⟨n₀, k₀⟩ := hx' c (by simp)
    obtain ⟨n₁, k₁⟩ := hx' e (by simp)
    obtain ⟨n₂, k₂⟩ := hy' d (by simp)
    obtain ⟨n₃, k₃⟩ := hy' e (by simp)
    refine exchange_through_of_torus (isHoledTorus_of_closure hU hT ?_ ?_) (by simp [hcU, hdU, heU])
      hcd hx hy rfl rfl rfl rfl rfl rfl rfl rfl _ _ _ _ (adj_insert kc k₀ n₀ rfl)
      (adj_insert ke k₁ n₁ rfl) (adj_exchange k₀ k₁ hce (insert_comm ..) (insert_comm ..))
      (adj_insert kd k₂ n₂ rfl) (adj_insert ke k₃ n₃ rfl)
      (adj_exchange k₂ k₃ hde (insert_comm ..) (insert_comm ..))
    · rw [closure_eq_self_union_frontier, hfr, sUnion_insert, sUnion_insert, ← union_assoc w',
        union_comm w']
      exact union_subset_union_right U subset_union_left
    · rw [sUnion_insert, sUnion_insert, ← union_assoc w', union_comm w', union_left_comm]
      exact hUw.symm.union_right (hUK.mono_left subset_closure)

/-- The same for families that are given in another order. -/
theorem exchange_through (hS : IsOfType S g n 0) (hcd : Disjoint c d) (hce : CrossOnce c e)
    (hde : CrossOnce d e) {C P Q R : Set (Set S)} {hC : X.IsCutSystem C} {hP : X.IsCutSystem P}
    {hQ : X.IsCutSystem Q} {hR : X.IsCutSystem R} (eC : C = insert c D) (eP : P = insert e D)
    (eQ : Q = insert d D) (eR : R = insert c (insert d D))
    (a₀ : (fullComplex X).Adj (mk C hC) (mk P hP)) (a₁ : (fullComplex X).Adj (mk P hP) (mk Q hQ))
    (a₂ : (fullComplex X).Adj (mk C hC) (mk R hR)) (a₃ : (fullComplex X).Adj (mk R hR) (mk Q hQ)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst eC eP eQ eR
  exact (exchangesVia hS hcd hce hde ..).symm

/-- **Harer's third relation.** Three disjoint cuts `a`, `b`, `c`, of which two are taken at a time,
are exchanged in turn by way of curves `a'`, `b'`, `c'`.  Each of these misses the cut of its name
and crosses the two others once. -/
theorem exchange_hexagon (hS : IsOfType S g n 0) {a b c a' b' c' : Set S}
    {C₁ C₂ C₃ C₄ C₅ C₆ : Set (Set S)} {h₁ : X.IsCutSystem C₁} {h₂ : X.IsCutSystem C₂}
    {h₃ : X.IsCutSystem C₃} {h₄ : X.IsCutSystem C₄} {h₅ : X.IsCutSystem C₅} {h₆ : X.IsCutSystem C₆}
    (hba' : CrossOnce b a') (hca' : CrossOnce c a') (hab' : CrossOnce a b') (hcb' : CrossOnce c b')
    (hac' : CrossOnce a c') (hbc' : CrossOnce b c') (e₁ : C₁ = insert a (insert b D))
    (e₂ : C₂ = insert a' (insert a D)) (e₃ : C₃ = insert a (insert c D))
    (e₄ : C₄ = insert c' (insert c D)) (e₅ : C₅ = insert b (insert c D))
    (e₆ : C₆ = insert b' (insert b D)) (m₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (m₂ : (fullComplex X).Adj (mk C₂ h₂) (mk C₃ h₃))
    (m₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₄ h₄))
    (m₄ : (fullComplex X).Adj (mk C₄ h₄) (mk C₅ h₅))
    (m₅ : (fullComplex X).Adj (mk C₅ h₅) (mk C₆ h₆))
    (m₆ : (fullComplex X).Adj (mk C₆ h₆) (mk C₁ h₁)) :
    WalkHomotopic (fullComplex X).cells
      (.cons m₁ (.cons m₂ (.cons m₃ (.cons m₄ (.cons m₅ (.cons m₆ .nil)))))) .nil := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  have na := notMem_of_crossOnce h₄ hac'
  have nb := notMem_of_crossOnce h₂ hba'
  have nc := notMem_of_crossOnce h₂ hca'
  have nb' := notMem_of_crossOnce h₄ hbc'
  have hab : Disjoint a b := h₁.pairwise_disjoint (by grind) (by grind) (by grind)
  have hac : Disjoint a c := h₃.pairwise_disjoint (by grind) (by grind) (by grind)
  have hbc : Disjoint b c := h₅.pairwise_disjoint (by grind) (by grind) (by grind)
  have hT : X.IsCutSystem (insert a (insert b (insert c D))) := by
    refine isCutSystem_insert h₅ (h₁.isSimpleClosedCurve a (mem_insert a _))
      (h₁.disjoint_boundary a (mem_insert a _)) ?_
    rintro x (rfl | rfl | hx)
    exacts [hab, hac, h₁.pairwise_disjoint (by grind) (by grind) (by grind)]
  have n₁ := adj_insert h₁ hT (c := c) (by grind) (by grind)
  have n₃ := adj_insert h₃ hT (c := b) (by grind) (insert_comm ..)
  have n₅ := adj_insert h₅ hT (c := a) (by grind) rfl
  refine .hexagon (ta := n₁) (tc := n₃) (te := n₅) ?_ ?_ ?_
  · exact exchange_through hS hbc hba' hca' (insert_comm ..) rfl (insert_comm ..) (by grind) ..
  · exact exchange_through hS hab hac' hbc' rfl rfl rfl rfl ..
  · exact exchange_through hS hac.symm hcb' hab' (insert_comm ..) rfl rfl (by grind) ..

end FurtherNotions.CutComplex
