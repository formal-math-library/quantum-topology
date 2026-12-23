/-
States of coloured graphs in which an arc of a strip is replaced by another.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SubGraph
import Canon.Lemmas.Skein.StripGraph.Cells

/-!
# Replacing an arc of a state

The arcs of a state in the strip of an edge are given by their ends only: an arc may be replaced by
any other arc of the strip with these ends.  An arc which returns to the coloured point at which it
begins is a component of the whole state.

## Main results

* `FurtherTheorems.GraphLikeBasis.isTangleState_replace`
* `FurtherTheorems.GraphLikeBasis.isClosed_sdiff_arc`
-/

open scoped Manifold
open Set Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A connected subset of two disjoint closed sets lies in the one that it meets. -/
theorem subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {s u v : Set X}
    (hs : IsPreconnected s) (hu : IsClosed u) (hv : IsClosed v) (hd : Disjoint u v)
    (h : s ⊆ u ∪ v) {x : X} (hx : x ∈ s) (hxu : x ∈ u) : s ⊆ u :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hs u v hu hv h
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h' => disjoint_left.1 hd hxu (h' hx)

/-- **Components when a closed part is replaced.** -/
theorem connectedComponentIn_replace {X : Type*} [TopologicalSpace X] {Y A U : Set X}
    (hA : IsClosed A) (hYA : IsClosed (Y \ A)) (hU : IsClosed U) (hUp : IsPreconnected U)
    (hd : Disjoint U (Y \ A)) :
    (∀ x ∈ U, connectedComponentIn ((Y \ A) ∪ U) x = U) ∧
      ∀ x ∈ Y \ A, connectedComponentIn ((Y \ A) ∪ U) x = connectedComponentIn Y x := by
  constructor
  · intro x hx
    refine Subset.antisymm ?_ (hUp.subset_connectedComponentIn hx subset_union_right)
    refine subset_of_isPreconnected isPreconnected_connectedComponentIn hU hYA hd ?_
      (mem_connectedComponentIn (Or.inr hx)) hx
    rw [union_comm]
    exact connectedComponentIn_subset _ _
  · intro x hx
    refine Subset.antisymm ?_ ?_
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (Or.inl hx)) ?_
      exact (subset_of_isPreconnected isPreconnected_connectedComponentIn hYA hU hd.symm
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn (Or.inl hx)) hx).trans
          sdiff_subset
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx.1) ?_
      refine (subset_of_isPreconnected isPreconnected_connectedComponentIn hYA hA
        disjoint_sdiff_left ?_ (mem_connectedComponentIn hx.1) hx).trans subset_union_left
      exact (connectedComponentIn_subset _ _).trans fun y hy =>
        (em (y ∈ A)).elim Or.inr fun h => Or.inl ⟨hy, h⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C U : Set F}

/-- **Arcs of a state replaced.**  A component `A` of a state in a strip may be replaced by any
other connected set of the strip which has the same points on the ends of the strip. -/
theorem isTangleState_replace (hC : G.IsTangleState colour D C) {e : Fin nE} {x₀ : F}
    (hx₀ : x₀ ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) {A : Set F}
    (hA : A = connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) x₀)
    (hAc : IsClosed A) (hCA : IsClosed (C \ A)) (hU : IsClosed U) (hUp : IsPreconnected U)
    (hUs : U ⊆ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (hd : Disjoint U (C \ A))
    (hends : ∀ b : Bool, U ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
      A ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1) :
    G.IsTangleState colour D ((C \ A) ∪ U) := by
  have hAC : A ⊆ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := hA ▸ connectedComponentIn_subset _ _
  have hmem : ∀ b : Bool, ∀ t ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun b t ht => ⟨by cases b <;> simp, ht⟩
  -- away from the inside of the strip nothing changes
  have hQ : ∀ Q : Set F, (∀ x ∈ Q, x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) → ∃ b : Bool,
      x ∈ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1) →
      ((C \ A) ∪ U) ∩ Q = C ∩ Q := by
    intro Q hQ
    ext x
    constructor
    · rintro ⟨hx | hx, hxQ⟩
      · exact ⟨hx.1, hxQ⟩
      · obtain ⟨b, hb⟩ := hQ x hxQ (hUs hx)
        exact ⟨(hAC ((hends b).subset ⟨hx, hb⟩).1).1, hxQ⟩
    · rintro ⟨hx, hxQ⟩
      refine ⟨?_, hxQ⟩
      by_cases hxA : x ∈ A
      · obtain ⟨b, hb⟩ := hQ x hxQ (hAC hxA).2
        exact Or.inr ((hends b).superset ⟨hxA, hb⟩).1
      · exact Or.inl ⟨hx, hxA⟩
  refine ⟨?_, fun e' b => ?_, fun e' => ?_, fun v hv => ?_⟩
  · exact union_subset (sdiff_subset.trans hC.1)
      (hUs.trans fun x hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩))
  · rw [hQ _ ?_, hC.2.1]
    rintro _ ⟨t, ht, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := (G.strip_injective _ _ q hq _ (hmem b t ht) h).1
    exact ⟨b, t, ht, rfl⟩
  · rcases eq_or_ne e' e with rfl | he
    · set Y := C ∩ G.strip e' '' (Icc 0 1 ×ˢ Icc (-1) 1)
      have hY : ((C \ A) ∪ U) ∩ G.strip e' '' (Icc 0 1 ×ˢ Icc (-1) 1) = (Y \ A) ∪ U := by
        rw [union_inter_distrib_right, inter_eq_left.2 hUs, inter_sdiff_right_comm]
      have hYA : IsClosed (Y \ A) := by
        have h := hCA.inter (isCompact_strip G e').isClosed
        rwa [← inter_sdiff_right_comm] at h
      obtain ⟨h1, h2⟩ := connectedComponentIn_replace hAc hYA hU hUp
        (hd.mono_right (sdiff_subset_sdiff_left inter_subset_left))
      rw [hY]
      rintro x (hx | hx)
      · rw [h2 x hx]
        exact hC.2.2.1 e' x hx.1
      · rw [h1 x hx]
        obtain ⟨a, ha⟩ := hC.2.2.1 e' x₀ hx₀
        refine ⟨a, Eq.trans ?_ ha⟩
        rw [← hA]
        have hr : ∀ x ∈ range (G.diagramPoint colour e'), ∃ b : Bool,
            x ∈ (fun s => G.strip e' (if b then 1 else 0, s)) '' Icc (-1) 1 := by
          rintro _ ⟨k | k, rfl⟩
          · exact ⟨false, ((hC.2.1 e' false).superset ⟨k, rfl⟩).2⟩
          · exact ⟨true, ((hC.2.1 e' true).superset ⟨k, rfl⟩).2⟩
        ext y
        constructor
        · rintro ⟨hy, hyr⟩
          obtain ⟨b, hb⟩ := hr y hyr
          exact ⟨((hends b).subset ⟨hy, hb⟩).1, hyr⟩
        · rintro ⟨hy, hyr⟩
          obtain ⟨b, hb⟩ := hr y hyr
          exact ⟨((hends b).superset ⟨hy, hb⟩).1, hyr⟩
    · rw [hQ _ ?_]
      · exact hC.2.2.1 e'
      · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
        exact (he (G.strip_injective _ _ q' hq' q hq h).1.symm).elim
  · rw [hQ _ ?_]
    · exact hC.2.2.2 v hv
    · intro x hx hxe
      obtain ⟨b, -, h⟩ := (G.strip_inter_disc e v).subset ⟨hxe, hx⟩
      exact ⟨b, h⟩

/-- The boundary point of a diagram on an edge at the end `b` of the edge. -/
def sidePoint {n : ℕ} (b : Bool) (k : Fin n) : Fin n ⊕ Fin n := bif b then .inr k else .inl k

omit [T2Space F] in
theorem diagramPoint_sidePoint (e : Fin nE) (b : Bool) (k : Fin (colour e)) :
    G.diagramPoint colour e (sidePoint b k) = G.endPoint colour e b k := by
  cases b <;> rfl

omit [T2Space F] in
/-- The points of a state on the ends of a strip are those of the diagram. -/
theorem endPoint_mem (hC : G.IsTangleState colour D C) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) : G.endPoint colour e b k ∈ C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) :=
  ⟨((hC.2.1 e b).superset ⟨k, rfl⟩).1, G.endPoint_mem_strip colour e b k⟩

/-- **Arcs that return to a coloured point.**  An arc of a state in the strip of a coloured point
which joins two of its strands is open and closed in the state. -/
theorem isClosed_sdiff_arc (hC : G.IsTangleState colour D C) (hCc : IsClosed C) {e : Fin nE}
    {b : Bool} (he : (G.halfEdges (G.ends e b)).card = 1) {k k' : Fin (colour e)}
    (hk : (D e).1 (sidePoint b k) = sidePoint b k') {A : Set F}
    (hA : A = connectedComponentIn (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))
      (G.endPoint colour e b k)) :
    IsClosed A ∧ IsClosed (C \ A) ∧
      A ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
        {G.endPoint colour e b k, G.endPoint colour e b k'} ∧
      A ∩ (fun s => G.strip e (if !b then 1 else 0, s)) '' Icc (-1) 1 = ∅ := by
  set Y := C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) with hYdef
  have hY : IsClosed Y := hCc.inter (isCompact_strip G e).isClosed
  have hcc : ∀ x, IsClosed (connectedComponentIn Y x) := fun x => by
    by_cases hx : x ∈ Y
    · refine isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) ?_)
      exact closure_minimal (connectedComponentIn_subset _ _) hY
    · rw [connectedComponentIn_eq_empty hx]
      exact isClosed_empty
  have hp := endPoint_mem hC e b k
  have hAr : A ∩ range (G.diagramPoint colour e) =
      {G.endPoint colour e b k, G.endPoint colour e b k'} := by
    obtain ⟨a, ha⟩ := hC.2.2.1 e _ hp
    rw [← hYdef, ← hA] at ha
    have h1 : G.diagramPoint colour e (sidePoint b k) ∈ A ∩ range (G.diagramPoint colour e) :=
      ⟨by rw [diagramPoint_sidePoint, hA]; exact mem_connectedComponentIn hp, _, rfl⟩
    rw [ha, ← diagramPoint_sidePoint, ← diagramPoint_sidePoint, ← hk]
    rw [ha] at h1
    rcases h1 with h1 | h1
    · rw [G.diagramPoint_injective colour e h1]
    · rw [G.diagramPoint_injective colour e h1, (D e).2.1, pair_comm]
  have hAY : A ⊆ Y := hA ▸ connectedComponentIn_subset _ _
  have hr : ∀ b', range (G.endPoint colour e b') ⊆ range (G.diagramPoint colour e) := by
    rintro b' _ ⟨l, rfl⟩
    exact ⟨_, diagramPoint_sidePoint e b' l⟩
  have hend : ∀ b' : Bool, A ∩ (fun s => G.strip e (if b' then 1 else 0, s)) '' Icc (-1) 1 =
      {G.endPoint colour e b k, G.endPoint colour e b k'} ∩ range (G.endPoint colour e b') := by
    intro b'
    rw [← hAr, inter_assoc, inter_eq_right.2 (hr b'), ← hC.2.1 e b', ← inter_assoc,
      inter_eq_left.2 fun x hx => (hAY hx).1]
  have h1 : A ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
      {G.endPoint colour e b k, G.endPoint colour e b k'} := by
    rw [hend, inter_eq_left]
    rintro _ (rfl | rfl)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have h2 : A ∩ (fun s => G.strip e (if !b then 1 else 0, s)) '' Icc (-1) 1 = ∅ := by
    rw [hend, eq_empty_iff_forall_notMem]
    rintro _ ⟨h | h, l, rfl⟩ <;> simp [G.endPoint_eq_iff] at h
  refine ⟨hA ▸ hcc _, ?_, h1, h2⟩
  -- the rest consists of the other arcs in the strip and what lies in the other parts
  have hR : C \ A = C ∩ partSupport G {v | (G.halfEdges v).card ≠ 1} {e}ᶜ ∪
      ⋃ a ∈ {a | G.diagramPoint colour e a ∉ A},
        connectedComponentIn Y (G.diagramPoint colour e a) := by
    have hmem : ∀ a, G.diagramPoint colour e a ∈ Y := by
      rintro (l | l)
      exacts [endPoint_mem hC e false l, endPoint_mem hC e true l]
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      by_cases hxe : x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)
      · obtain ⟨a, ha⟩ := hC.2.2.1 e x ⟨hx, hxe⟩
        have h3 := connectedComponentIn_eq (ha.superset (Or.inl rfl)).1
        refine Or.inr (mem_iUnion₂.2 ⟨a, fun h4 => hxA ?_, ?_⟩)
        · rw [hA] at h4 ⊢
          rw [connectedComponentIn_eq h4, ← h3]
          exact mem_connectedComponentIn ⟨hx, hxe⟩
        · rw [← h3]
          exact mem_connectedComponentIn ⟨hx, hxe⟩
      · refine Or.inl ⟨hx, ?_⟩
        rcases hC.1 hx with h | h
        · exact Or.inl h
        · obtain ⟨e', he'⟩ := mem_iUnion.1 h
          exact Or.inr (mem_iUnion₂.2 ⟨e', fun h => hxe (h ▸ he'), he'⟩)
    · rintro (⟨hx, hxp⟩ | hx)
      · refine ⟨hx, fun hxA => ?_⟩
        rcases hxp with h | h
        · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 h
          obtain ⟨b', hb', h⟩ := (G.strip_inter_disc e v).subset ⟨(hAY hxA).2, hxv⟩
          have hbb : b' = !b := Bool.eq_not_of_ne fun h => hv (hb' ▸ h ▸ he)
          exact (h2.subset ⟨hxA, hbb ▸ h⟩).elim
        · obtain ⟨e', he', q, hq, rfl⟩ := mem_iUnion₂.1 h
          obtain ⟨q', hq', h⟩ := (hAY hxA).2
          exact he' (G.strip_injective _ _ q' hq' q hq h).1.symm
      · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
        refine ⟨(connectedComponentIn_subset _ _ hx).1, fun hxA => ha ?_⟩
        rw [hA] at hxA ⊢
        rw [connectedComponentIn_eq hxA, ← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn (hmem a)
  rw [hR]
  exact (hCc.inter (isClosed_partSupport G _ _)).union
    (Set.toFinite _ |>.isClosed_biUnion fun a _ => hcc _)

end FurtherTheorems.GraphLikeBasis
