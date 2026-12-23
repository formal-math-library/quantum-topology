/-
Reidemeister moves of tangles, seen on links.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Boundary
import Canon.Lemmas.Tangle.EventBigonChange

/-!
# Reidemeister moves of tangles and of links

Two tangles that differ by a Reidemeister move in a disc lie on two links that agree outside the
disc.  Then the diagrams of the links differ by the same move.

## Main results

* `FurtherTheorems.TangleCobordism.exists_move`
-/

open Set Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv familyDomain)
open PlaneDiagram (OnArc InArc)
open FurtherTheorems.TangleMovie (disc openDisc SubArc doublePoints)

variable {k l n m : ℕ} {T T' : TangleB k l}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {κ : Fin k ⊕ Fin l → Fin n} {P : Fin k ⊕ Fin l → ℝ → ℝ} {U : Set (ℝ × ℝ)}
  {D D' : PlaneDiagram n} {c : ℝ × ℝ} {r : ℝ} {A : Fin m → SubArc k l}

/-- The double points of the arcs `A` in the diagram of `T` come from different points of `T`. -/
def HasTrueDoublePoints (T : TangleB k l) (A : Fin m → SubArc k l) : Prop :=
  ∀ i j, ∀ p ∈ doublePoints T A i j, T.curve (A i).1 p.1 ≠ T.curve (A j).1 p.2

/-- Two tangles with the same arcs in a disc have true double points alike. -/
theorem HasTrueDoublePoints.of_liesOn (h : LiesOn T L κ P U) (hU : disc c r ⊆ U)
    (hA : TangleMovie.MeetsDisc T c r A) (hT' : HasTrueDoublePoints T' A) :
    HasTrueDoublePoints T A := by
  intro i j p hp he
  obtain ⟨h1, h2⟩ := TangleB.EventBigon.sameParam_of_curve_eq T
    (h.mem_domain _ _ (hU (proj_mem_disc hA i hp.1)))
    (h.mem_domain _ _ (hU (proj_mem_disc hA j hp.2.1))) he
  have h3 : T'.curve (A i).1 p.1 = T'.curve (A j).1 p.2 := by
    rw [← h1]
    exact T'.curve_eq_of_sameParam h2
  exact hT' i j p ⟨hp.1, hp.2.1, hp.2.2.1, congrArg proj h3⟩ h3

/-- The links agree over the boundary of the disc, too. -/
theorem link_eq_of_notMem_ball (h : LiesOn T L κ P U) (h' : LiesOn T' L' κ P U)
    (hD : D.IsProjectionOf L) (hr : 0 ≤ r) (hU : disc c r ⊆ U)
    (hout : ∀ j u, D j u ∉ Metric.closedBall (planeEquiv c) r → L' j u = L j u)
    (hT : ∀ y s, proj (T.curve y s) ∉ openDisc c r → T'.curve y s = T.curve y s) (j : Fin n) (u : ℝ)
    (hu : D j u ∉ Metric.ball (planeEquiv c) r) : L' j u = L j u := by
  by_cases h1 : D j u ∈ Metric.closedBall (planeEquiv c) r
  · obtain ⟨p, hp⟩ := exists_toDiagramSpace_eq (L j u)
    have h2 : D j u = planeEquiv (proj p) := by rw [hD.1, ← hp, TangleB.vertProj_toDiagramSpace]
    rw [h2, planeEquiv_mem_closedBall_iff hr] at h1
    rw [h2, planeEquiv_mem_ball_iff hr] at hu
    obtain ⟨y, s, hs, rfl⟩ := h.exists_sameParam hp.symm (hU h1)
    have h3 := (h.sameParam_iff hs).2 hp.symm
    rw [PlaneDiagram.link_apply_eq_of_sameParam L' h3, h'.apply_eq y s hs, hT y s hu, hp]
  · exact hout j u h1

section Triangle

variable {A : Fin 3 → SubArc k l} {u : Fin 3 → Fin 3 → ℝ}

/-- The three arcs of a triangle have true double points. -/
theorem hasTrueDoublePoints_of_triangle (h1 : ∀ i, doublePoints T A i i = ∅)
    (h2 : ∀ i j, i < j → doublePoints T A i j = {(u i j, u j i)} ∧
      TangleMovie.IsOver T A i j (u i j, u j i)) : HasTrueDoublePoints T A := by
  have key : ∀ i j, i < j → ∀ p ∈ doublePoints T A i j,
      T.curve (A i).1 p.1 ≠ T.curve (A j).1 p.2 := by
    intro i j hij p hp he
    obtain ⟨h3, h4⟩ := h2 i j hij
    rw [h3] at hp
    obtain rfl := hp
    have h5 := h4.2
    simp only at he h5
    rw [he] at h5
    exact lt_irrefl _ h5
  intro i j p hp
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij p hp
  · rw [h1] at hp
    exact absurd hp (notMem_empty _)
  · exact (key j i hij (p.2, p.1) ⟨hp.2.1, hp.1, fun e => absurd e hij.ne, hp.2.2.2.symm⟩).symm

/-- On every arc of a triangle the two crossings are at different places. -/
theorem ne_of_triangle (hT : T.HasGenericProjection) (h : LiesOn T L κ P U) (hU : disc c r ⊆ U)
    (hA : TangleMovie.MeetsDisc T c r A) (h1 : ∀ i, doublePoints T A i i = ∅)
    (h2 : ∀ i j, i < j → doublePoints T A i j = {(u i j, u j i)} ∧
      TangleMovie.IsOver T A i j (u i j, u j i)) {i j m : Fin 3} (hij : i ≠ j) (him : i ≠ m)
    (hjm : j ≠ m) : u i j ≠ u i m := by
  have ht := hasTrueDoublePoints_of_triangle h1 h2
  have h3 : ∀ i j, i ≠ j → (u i j, u j i) ∈ doublePoints T A i j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h3 | h3
    · rw [(h2 i j h3).1]
      rfl
    · have h4 : (u j i, u i j) ∈ doublePoints T A j i := by
        rw [(h2 j i h3).1]
        rfl
      exact ⟨h4.2.1, h4.1, fun e => absurd e hij, h4.2.2.2.symm⟩
  have hc : ∀ i, ∀ s ∈ Icc (A i).2.1 (A i).2.2, T.curve (A i).1 s ∈ T.carrier := fun i s hs =>
    TangleB.EventBigon.curve_mem_carrier T (h.mem_domain _ _ (hU (proj_mem_disc hA i hs)))
  intro he
  have h4 := h3 i j hij
  have h5 := h3 i m him
  rw [← he] at h5
  have h6 : (u j i, u m i) ∈ doublePoints T A j m :=
    ⟨h4.2.1, h5.2.1, fun e => absurd e hjm, h4.2.2.2.symm.trans h5.2.2.2⟩
  rcases hT.2.2 _ (hc j _ h4.2.1) _ (hc i _ h4.1) _ (hc m _ h5.2.1) h4.2.2.2.symm h5.2.2.2 with
    h7 | h7 | h7
  · exact ht i j _ h4 h7.symm
  · exact ht i m _ h5 h7
  · exact ht j m _ h6 h7

/-- A triangle of the tangle is a triangle of the link. -/
theorem isTriangle (h : LiesOn T L κ P U) (hD : D.IsProjectionOf L) (hr : 0 ≤ r) (hU : disc c r ⊆ U)
    (hA : TangleMovie.MeetsDisc T c r A) (h1 : ∀ i, doublePoints T A i i = ∅)
    (h2 : ∀ i j, i < j → doublePoints T A i j = {(u i j, u j i)} ∧
      TangleMovie.IsOver T A i j (u i j, u j i)) :
    D.IsTriangle (planeEquiv c) r (κ (A 0).1) (κ (A 1).1) (κ (A 2).1) (P (A 0).1 (A 0).2.1)
      (P (A 0).1 (A 0).2.2) (P (A 1).1 (A 1).2.1) (P (A 1).1 (A 1).2.2) (P (A 2).1 (A 2).2.1)
      (P (A 2).1 (A 2).2.2) (P (A 0).1 (u 0 1), P (A 1).1 (u 1 0))
      (P (A 0).1 (u 0 2), P (A 2).1 (u 2 0)) (P (A 1).1 (u 1 2), P (A 2).1 (u 2 1)) := by
  have h3 := h.meetsDisc hD hr hU hA
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false] at h3
  have h4 : ∀ i, D.arcSelfMeet (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2) = ∅ :=
    fun i => by rw [h.arcSelfMeet_eq hD hU hA, h1, image_empty]
  have h5 : ∀ i j, i < j → D.arcMeet (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2)
      (κ (A j).1) (P (A j).1 (A j).2.1) (P (A j).1 (A j).2.2) =
        {(P (A i).1 (u i j), P (A j).1 (u j i))} := fun i j hij => by
    rw [h.arcMeet_eq hD hU hA hij.ne, (h2 i j hij).1, image_singleton]
    rfl
  have h6 : ∀ i j, i < j → D.IsOver (κ (A i).1) (P (A i).1 (u i j)) := fun i j hij =>
    h.isOver hD hU hA (p := (u i j, u j i)) (by rw [(h2 i j hij).1]; rfl) (h2 i j hij).2
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  exact ⟨h3, h4 0, h4 1, h4 2, h5 0 1 h01, h5 0 2 h02, h5 1 2 h12, h6 0 1 h01, h6 0 2 h02,
    h6 1 2 h12⟩

end Triangle

variable (h : LiesOn T L κ P U) (h' : LiesOn T' L' κ P U) (hD : D.IsProjectionOf L)
  (hD' : D'.IsProjectionOf L') (hr : 0 ≤ r) (hU : disc c r ⊆ U)
  (hout : ∀ j u, D j u ∉ Metric.ball (planeEquiv c) r → L' j u = L j u)
include h h' hD hD' hr hU hout

/-- A kink that is added to the tangle is added to the link. -/
theorem exists_addsKink (hm : TangleMovie.AddsKink T T' c r) :
    ∃ i a b u v, D.AddsKink D' (planeEquiv c) r i a b u v := by
  obtain ⟨A, hA, hA', h1, p, h2⟩ := hm
  have h3 := h.meetsDisc hD hr hU hA
  have h4 := h'.meetsDisc hD' hr hU hA'
  have h5 := changedInDisc hD hD' h3 h4 fun j u hj => hout j u (mt (h3.2 j u).1 hj)
  simp only [Fin.exists_fin_one] at h5
  refine ⟨κ (A 0).1, P (A 0).1 (A 0).2.1, P (A 0).1 (A 0).2.2, P (A 0).1 p.1, P (A 0).1 p.2, h5, ?_,
    ?_⟩
  · rw [h.arcSelfMeet_eq hD hU hA, h1, image_empty]
  · rw [h'.arcSelfMeet_eq hD' hU hA', h2, image_singleton]
    rfl

/-- A strand that is pushed over another one in the tangle is pushed over it in the link. -/
theorem exists_addsBigon (hm : TangleMovie.AddsBigon T T' c r) :
    ∃ i j a b a' b' p q, D.AddsBigon D' (planeEquiv c) r i j a b a' b' p q := by
  obtain ⟨A, hA, hA', h1, h2, p, q, h3, hpq, hp, hq⟩ := hm
  have h4 := h.meetsDisc hD hr hU hA
  have h5 := h'.meetsDisc hD' hr hU hA'
  have h6 := changedInDisc hD hD' h4 h5 fun j u hj => hout j u (mt (h4.2 j u).1 hj)
  simp only [Fin.exists_fin_two] at h6
  have h7 : p ∈ doublePoints T' A 0 1 ∧ q ∈ doublePoints T' A 0 1 := by
    rw [h3]
    exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩
  refine ⟨κ (A 0).1, κ (A 1).1, P (A 0).1 (A 0).2.1, P (A 0).1 (A 0).2.2, P (A 1).1 (A 1).2.1,
    P (A 1).1 (A 1).2.2, Prod.map (P (A 0).1) (P (A 1).1) p, Prod.map (P (A 0).1) (P (A 1).1) q, h6,
    ?_, ?_, ?_, ?_, ?_, ?_, h.strictMono _ hpq, h'.isOver hD' hU hA' h7.1 hp,
    h'.isOver hD' hU hA' h7.2 hq⟩
  · rw [h.arcSelfMeet_eq hD hU hA, h1, image_empty]
  · rw [h.arcSelfMeet_eq hD hU hA, h1, image_empty]
  · rw [h.arcMeet_eq hD hU hA zero_ne_one, h1, image_empty]
  · rw [h'.arcSelfMeet_eq hD' hU hA', h2, image_empty]
  · rw [h'.arcSelfMeet_eq hD' hU hA', h2, image_empty]
  · rw [h'.arcMeet_eq hD' hU hA' zero_ne_one, h3, image_pair]

/-- A strand that is moved across a crossing in the tangle is moved across it in the link. -/
theorem exists_slidesTriangle (hT : T.HasGenericProjection)
    (hm : TangleMovie.SlidesTriangle T T' c r) :
    ∃ i j k a b a' b' a'' b'' x y z x' y' z',
      D.SlidesTriangle D' (planeEquiv c) r i j k a b a' b' a'' b'' x y z x' y' z' := by
  obtain ⟨A, hA, hA', h1, u, u', h2, h3⟩ := hm
  have h4 := h.meetsDisc hD hr hU hA
  have h5 := h'.meetsDisc hD' hr hU hA'
  have h6 := (changedInDisc hD hD' h4 h5 fun j u hj => hout j u (mt (h4.2 j u).1 hj)).1
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, not_or] at h6
  have h7 : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → (P (A i).1 (u i j) < P (A i).1 (u i m) ∧
      P (A i).1 (u' i m) < P (A i).1 (u' i j)) ∨ (P (A i).1 (u i m) < P (A i).1 (u i j) ∧
      P (A i).1 (u' i j) < P (A i).1 (u' i m)) := by
    intro i j m hij him hjm
    have hne := ne_of_triangle hT h hU hA (fun i => (h1 i).1)
      (fun i j hij => ⟨(h2 i j hij).1, (h2 i j hij).2.1⟩) hij him hjm
    have hP := h.strictMono (A i).1
    rcases lt_or_gt_of_ne hne with h8 | h8
    · exact Or.inl ⟨hP h8, hP ((h3 i j m hij him hjm).1 h8)⟩
    · exact Or.inr ⟨hP h8, hP ((h3 i m j him hij hjm.symm).1 h8)⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fun j u h8 h9 h10 => h6 j u ⟨h8, h9, h10⟩,
    isTriangle h hD hr hU hA (fun i => (h1 i).1) fun i j hij => ⟨(h2 i j hij).1, (h2 i j hij).2.1⟩,
    isTriangle h' hD' hr hU hA' (fun i => (h1 i).2) fun i j hij => (h2 i j hij).2.2,
    h7 0 1 2 (by decide) (by decide) (by decide), h7 1 0 2 (by decide) (by decide) (by decide),
    h7 2 0 1 (by decide) (by decide) (by decide)⟩

omit hout in
/-- Links over tangles with the same arcs in a disc agree where the diagrams are outside the open
disc. -/
theorem link_eq_and_eq (hA : TangleMovie.MeetsDisc T c r A) (hA' : TangleMovie.MeetsDisc T' c r A)
    (hT : HasTrueDoublePoints T A)
    (hc : ∀ y s, proj (T.curve y s) ∉ disc c r → T'.curve y s = T.curve y s)
    (hcl : ∀ j u, D j u ∉ Metric.closedBall (planeEquiv c) r → L' j u = L j u) :
    (∀ j u, D j u ∉ Metric.ball (planeEquiv c) r → L' j u = L j u) ∧
      ∀ j u, D' j u ∉ Metric.ball (planeEquiv c) r → L j u = L' j u := by
  have h1 := link_eq_of_notMem_ball h h' hD hr hU hcl (curve_eq_of_notMem_openDisc hA hc hT)
  refine ⟨h1, fun j u hj => (h1 j u ?_).symm⟩
  rwa [(h.meetsDisc hD hr hU hA).2, ← (h'.meetsDisc hD' hr hU hA').2]

omit hout in
/-- **The move of the tangle is a move of the link.** -/
theorem exists_move (hT : T.HasGenericProjection)
    (hc : ∀ y s, proj (T.curve y s) ∉ disc c r → T'.curve y s = T.curve y s)
    (hcl : ∀ j u, D j u ∉ Metric.closedBall (planeEquiv c) r → L' j u = L j u)
    (hm : TangleMovie.AddsKink T T' c r ∨ TangleMovie.AddsKink T' T c r ∨
      TangleMovie.AddsBigon T T' c r ∨ TangleMovie.AddsBigon T' T c r ∨
      TangleMovie.SlidesTriangle T T' c r) :
    (∃ i a b u v, D.AddsKink D' (planeEquiv c) r i a b u v ∨
        D'.AddsKink D (planeEquiv c) r i a b u v) ∨
      (∃ i j a b a' b' p q, D.AddsBigon D' (planeEquiv c) r i j a b a' b' p q ∨
        D'.AddsBigon D (planeEquiv c) r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        D.SlidesTriangle D' (planeEquiv c) r i j k a b a' b' a'' b'' x y z x' y' z' := by
  have hk : ∀ {T : TangleB k l} {A : Fin 1 → SubArc k l}, doublePoints T A 0 0 = ∅ →
      HasTrueDoublePoints T A := fun {T A} h1 i j p hp => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h1] at hp
    exact absurd hp (notMem_empty _)
  have hb : ∀ {T : TangleB k l} {A : Fin 2 → SubArc k l}, (∀ i j, doublePoints T A i j = ∅) →
      HasTrueDoublePoints T A := fun {T A} h1 i j p hp => by
    rw [h1] at hp
    exact absurd hp (notMem_empty _)
  rcases hm with hm | hm | hm | hm | hm
  · obtain ⟨A, hA, hA', h1, -⟩ := id hm
    have h2 := (link_eq_and_eq h h' hD hD' hr hU hA hA' (hk h1) hc hcl).1
    obtain ⟨i, a, b, u, v, h3⟩ := exists_addsKink h h' hD hD' hr hU h2 hm
    exact Or.inl ⟨i, a, b, u, v, Or.inl h3⟩
  · obtain ⟨A, hA', hA, h1, -⟩ := id hm
    have h2 := (link_eq_and_eq h h' hD hD' hr hU hA hA' ((hk h1).of_liesOn h hU hA) hc hcl).2
    obtain ⟨i, a, b, u, v, h3⟩ := exists_addsKink h' h hD' hD hr hU h2 hm
    exact Or.inl ⟨i, a, b, u, v, Or.inr h3⟩
  · obtain ⟨A, hA, hA', h1, -⟩ := id hm
    have h2 := (link_eq_and_eq h h' hD hD' hr hU hA hA' (hb h1) hc hcl).1
    obtain ⟨i, j, a, b, a', b', p, q, h3⟩ := exists_addsBigon h h' hD hD' hr hU h2 hm
    exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inl h3⟩)
  · obtain ⟨A, hA', hA, h1, -⟩ := id hm
    have h2 := (link_eq_and_eq h h' hD hD' hr hU hA hA' ((hb h1).of_liesOn h hU hA) hc hcl).2
    obtain ⟨i, j, a, b, a', b', p, q, h3⟩ := exists_addsBigon h' h hD' hD hr hU h2 hm
    exact Or.inr (Or.inl ⟨i, j, a, b, a', b', p, q, Or.inr h3⟩)
  · obtain ⟨A, hA, hA', h1, u, u', h2, -⟩ := id hm
    have h3 := hasTrueDoublePoints_of_triangle (fun i => (h1 i).1)
      fun i j hij => ⟨(h2 i j hij).1, (h2 i j hij).2.1⟩
    exact Or.inr (Or.inr (exists_slidesTriangle h h' hD hD' hr hU
      (link_eq_and_eq h h' hD hD' hr hU hA hA' h3 hc hcl).1 hT hm))

end FurtherTheorems.TangleCobordism
