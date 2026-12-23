/-
Spheres in one region, with circles of edges, pierced by lines.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedComplex
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Canon.Lemmas.Supplements.RTDefect.RealisedTables

/-!
# Spheres pierced by lines

In every region there are spheres with a circle of edges of any length, and any vertices of them can
be put on lines without walls.

## Main results

* `FurtherTheory.RTDefect.isDefectSphere_link`: the link of a vertex of a sphere is a circle.
* `FurtherTheory.RTDefect.exists_regionSphere`: the spheres with long circles.
* `FurtherTheory.RTDefect.exists_piercedSphere`: the pierced spheres.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- If the edge between the first two vertices of a circle of edges is cut, there is a circle with
one more vertex. -/
theorem chain_starEdge {K : StratifiedComplex L c} {p q w : ℕ} {l : List ℕ} (hl : l ≠ [])
    (hn : (w :: p :: q :: l).Nodup)
    (h : Cycle.Chain (fun a b => {a, b} ∈ K.faces) (p :: q :: l : List ℕ)) :
    Cycle.Chain (fun a b => {a, b} ∈ (K.starEdge p q w).faces) (p :: w :: q :: l : List ℕ) := by
  rw [Cycle.chain_coe_cons] at h ⊢
  rw [List.cons_append, List.isChain_cons_cons] at h
  obtain ⟨hpq, h⟩ := h
  have hn' : (q :: (l ++ [p])).Nodup := by
    have := (List.nodup_cons.1 hn).2
    exact (List.perm_append_singleton p (q :: l)).nodup_iff.2 this
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨hwp, hwq, hwl⟩, ⟨hpq', hpl⟩, hql, hl'⟩ := hn
  have hw {u : ℕ} (hu : u = p ∨ u = q) : {u, w} ∈ (K.starEdge p q w).faces := by
    refine mem_faces_starEdge.2 ⟨?_, ?_⟩
    · rcases hu with rfl | rfl <;> simp [insert_subset_iff, hpq', Ne.symm hwp, Ne.symm hwq,
        Ne.symm hpq']
    · have : starParent p q w {u, w} = {p, q} := by
        rcases hu with rfl | rfl <;>
          simp [starParent, hwp, hwq, erase_insert_of_ne, Ne.symm hwp, Ne.symm hwq]
      rwa [this]
  refine .cons_cons (hw (.inl rfl)) (.cons_cons (by rw [pair_comm]; exact hw (.inr rfl)) ?_)
  change List.IsChain _ (q :: (l ++ [p]))
  change List.IsChain _ (q :: (l ++ [p])) at h
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  have hlen : (q :: (l ++ [p])).length = l.length + 2 := by simp
  have hl0 := List.length_pos_iff.2 hl
  have hq : (q :: (l ++ [p]))[0] = q := rfl
  have hp : (q :: (l ++ [p]))[l.length + 1] = p := by simp
  have hiw : ∀ j (hj : j < (q :: (l ++ [p])).length), w ≠ (q :: (l ++ [p]))[j] := fun j hj e => by
    have := List.getElem_mem hj
    rw [← e] at this
    simp [hwp, hwq, hwl] at this
  refine mem_faces_starEdge.2 ⟨fun hsub => ?_, ?_⟩
  · have h₁ := hsub (mem_insert_self p {q})
    have h₂ := hsub (mem_insert_of_mem (mem_singleton_self q))
    simp only [mem_insert, mem_singleton] at h₁ h₂
    have e₁ : l.length + 1 = i ∨ l.length + 1 = i + 1 :=
      h₁.imp (fun e => hn'.getElem_inj_iff.1 (hp.trans e)) fun e =>
        hn'.getElem_inj_iff.1 (hp.trans e)
    have e₂ : 0 = i ∨ 0 = i + 1 :=
      h₂.imp (fun e => hn'.getElem_inj_iff.1 (hq.trans e)) fun e =>
        hn'.getElem_inj_iff.1 (hq.trans e)
    omega
  · rw [starParent_of_notMem]
    · exact h i hi
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hiw _ _, hiw _ _⟩

/-- A surface with a triangle of edges is isomorphic to one with a circle of edges of any length. -/
theorem exists_circle {L : Fin 4 → Type u} {K : StratifiedComplex L 1}
    (hK : Supplements.IsRealisable K) {p q w : ℕ} (hn : [p, q, w].Nodup)
    (h : Cycle.Chain (fun a b => {a, b} ∈ K.faces) ([p, q, w] : List ℕ)) (m : ℕ) :
    ∃ (S : StratifiedComplex L 1) (l : List ℕ), (Equivalent K S ∧ Supplements.IsRealisable S) ∧
      l.length = m + 2 ∧ l.Nodup ∧ Cycle.Chain (fun a b => {a, b} ∈ S.faces) (l : Cycle ℕ) := by
  match m with
  | 0 =>
    refine ⟨K, [p, q], ⟨equivalence_equivalent.refl K, hK⟩, rfl, hn.sublist (by simp), ?_⟩
    have h := (Cycle.chain_coe_cons _ _ _).1 h
    have h₁ := (List.isChain_cons_cons.1 h).1
    exact (Cycle.chain_coe_cons _ _ _).2 (.cons_cons h₁ (.cons_cons (pair_comm p q ▸ h₁)
      (.singleton _)))
  | 1 => exact ⟨K, _, ⟨equivalence_equivalent.refl K, hK⟩, rfl, hn, h⟩
  | m + 2 =>
    obtain ⟨S, l, hS, hl, hn', hc⟩ := exists_circle hK hn h (m + 1)
    match l, hl with
    | a :: b :: l, hl =>
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (S.vertexFinset ∪ (a :: b :: l).toFinset)
      rw [mem_union, not_or, mem_vertexFinset, List.mem_toFinset] at hz
      have hab : a ≠ b := fun e => (List.nodup_cons.1 hn').1 (e ▸ List.mem_cons_self)
      have he : {a, b} ∈ S.faces :=
        (List.isChain_cons_cons.1 ((Cycle.chain_coe_cons _ _ _).1 hc)).1
      refine ⟨S.starEdge a b z, a :: z :: b :: l,
        ⟨equivalence_equivalent.trans hS.1 ⟨isoStarEdge hab hz.1 he⟩, hS.2.starEdge hab hz.1 he⟩,
        by simpa using hl, ?_,
        chain_starEdge (List.ne_nil_of_length_eq_add_one (n := m) (by simpa using hl))
          (List.nodup_cons.2 ⟨hz.2, hn'⟩) hc⟩
      exact (List.Perm.swap a z (b :: l)).nodup_iff.1 (List.nodup_cons.2 ⟨hz.2, hn'⟩)

end DefectTQFT.StratifiedComplex

namespace FurtherTheory.RTDefect

/-- A complex in the bulk is its own underlying complex. -/
theorem underlying_bulk {n c : ℕ} (P : StratifiedComplex (bulkLabels.{u} n) c) :
    P.underlying = P := by
  have hl (s : Finset ℕ) : P.underlying.label s = P.label s := by
    change (P.label s).map _ = P.label s
    cases P.label s with
    | none => rfl
    | some x =>
      obtain ⟨i, ⟨⟨⟩, rfl⟩⟩ := x
      rfl
  exact ext_of_isTop hl fun s hs => if_pos hs

/-- The plain sphere in the bulk. -/
theorem isDefectSphere_bulk (o : ℤˣ) :
    IsDefectSphere (L := bulkLabels.{u} 3) (DefectData.closed.{u} 3).adjacency (i := 0)
      (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (StratifiedComplex.empty (bulkLabels.{u} 3) 4)) := by
  have h : IsDefectSphere (L := bulkLabels.{u} 3) (DefectData.closed.{u} 3).adjacency (i := 0)
      (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ 1 (StratifiedComplex.empty (bulkLabels.{u} 3) 4)) := by
    refine ⟨(sphereObj (D := DefectData.closed.{u} 3) ⟨⟨⟩, rfl⟩).isModelled, 1, ?_⟩
    rw [underlying_bulk]
    exact equivalence_equivalent.refl _
  rcases Int.units_eq_one_or o with rfl | rfl
  · exact h
  · exact reverse_joinSphere 1 (⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{u} 3 i) 1
      (StratifiedComplex.empty _ _) ▸ h.reverse

/-- The link in the underlying manifold. -/
private theorem link_underlying {n c : ℕ} {L : Fin (n + 1) → Type u} (P : StratifiedComplex L c)
    (v : ℕ) : P.underlying.link v = (P.link v).underlying := by
  have ho {d : ℕ} (Q : StratifiedComplex L d) {s : Finset ℕ} (h : Q.underlying.IsTop s) :
      Q.IsTop s ∧ Q.underlying.orient s = Q.orient s := by
    first
      | exact orient_underlying h
      | exact ⟨by simpa [StratifiedComplex.IsTop, StratifiedComplex.underlying] using h, if_pos h⟩
  have hl : ∀ u, (P.underlying.link v).label u = (P.link v).underlying.label u := fun u => by
    simp only [StratifiedComplex.link, StratifiedComplex.underlying]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : (P.link v).underlying.IsTop u := by
    simpa only [StratifiedComplex.IsTop, mem_faces, hl] using hu
  rw [orient_link hu, (ho _ ((isTop_link hu.mem_faces).1 hu)).2, (ho _ hu').2,
    orient_link (ho _ hu').1]

variable {D : DefectTQFT.DefectData.{u} 3}

/-- The link of a vertex of a decorated sphere is a decorated circle. -/
theorem isDefectSphere_link {S : StratifiedComplex D.Label 1}
    (hS : IsDefectSphere D.adjacency (i := 0) S) {v : ℕ} (hv : v ∈ S.vertices) :
    IsDefectSphere D.adjacency (i := 1) (S.link v) := by
  refine ⟨fun m hm => PointDefects.isModelledAt_link (hS.1 v hv) hm, ?_⟩
  obtain ⟨o, h⟩ := hS.2
  obtain ⟨⟨i, ⟨⟨⟩, rfl⟩⟩, o', -, -, h⟩ :=
    (PointDefects.hasInvariantModels (DefectData.closed.{u} 3) 1).of_equivalent h
      (isDefectSphere_bulk o).1 v (mem_faces.2 (Option.isSome_map.trans (mem_faces.1 hv)))
  obtain ⟨-, -, h⟩ := h.resolve_right fun ⟨i, y, h⟩ => (Fin.castSucc_lt_last i).ne y.2
  exact ⟨o', link_underlying S v ▸ h⟩

variable (D) in
/-- In every region there are spheres with circles of edges of any length. -/
theorem exists_regionSphere (r : D.Label 3) (m : ℕ) :
    ∃ (S : StratifiedComplex D.Label 1) (l : List ℕ),
      (IsDefectSphere D.adjacency (i := 0) S ∧ Supplements.IsRealisable S) ∧
      (∀ s y, S.label s = some y → y = ⟨3, r⟩) ∧ l.length = m + 2 ∧ l.Nodup ∧
      Cycle.Chain (fun a b => {a, b} ∈ S.faces) (l : Cycle ℕ) := by
  let K : StratifiedComplex (bulkLabels.{u} 3) 1 :=
    tetrahedronComplex (D := DefectData.closed.{u} 3) ⟨⟨⟩, rfl⟩
  obtain ⟨S, l, ⟨hS, hSK⟩, hl, hn, hc⟩ := exists_circle (K := K) (p := 0) (q := 2) (w := 4)
    (Supplements.isRealisable_tetrahedron (D := DefectData.closed.{u} 3) _) (by decide) (by
      have h (s : Finset ℕ) (hs : s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ)) : s ∈ K.faces := by
        rw [mem_faces]
        exact (congrArg Option.isSome (label_tetrahedron _ s)).trans (by rw [if_pos hs]; rfl)
      exact (Cycle.chain_coe_cons _ _ _).2 (.cons_cons (h _ (by decide))
        (.cons_cons (h _ (by decide)) (.cons_cons (h _ (by decide)) (.singleton _))))) m
  have hS' : IsDefectSphere (L := bulkLabels.{u} 3) (DefectData.closed.{u} 3).adjacency
      (i := 0) S :=
    ⟨(PointDefects.hasInvariantModels (DefectData.closed.{u} 3) 1).of_equivalent
      (equivalence_equivalent.symm hS) (isDefectSphere_bulk 1).1, 1, by
        rw [underlying_bulk]
        exact equivalence_equivalent.symm hS⟩
  let g (i : Fin 4) (x : bulkLabels.{u} 3 i) : D.Label i := x.2 ▸ r
  refine ⟨S.mapLabel g, l, ⟨hS'.mapLabel g fun i y => ((Fin.castSucc_lt_last i).ne y.2).elim,
    hSK.mapLabel g⟩, fun s y hy => ?_, hl, hn, by rwa [faces_mapLabel]⟩
  obtain ⟨⟨i, ⟨⟨⟩, rfl⟩⟩, -, rfl⟩ := Option.map_eq_some_iff.1 hy
  rfl

/-- Any vertices of a decorated sphere can be put on lines without walls in their region. -/
theorem exists_piercedSphere (A : AdjacencyReading D) {r : D.Label 3}
    {S : StratifiedComplex D.Label 1} (hS : IsDefectSphere D.adjacency (i := 0) S) {κ : Type*}
    (s : Finset κ) {e : κ → ℕ} (he : Function.Injective e) (hr : ∀ i, S.label {e i} = some ⟨3, r⟩)
    {x : κ → D.Label 1} (hx : ∀ i, A.fold (x i) = .inl r) (ε : κ → ℤˣ) :
    ∃ S' : StratifiedComplex D.Label 1, IsDefectSphere D.adjacency (i := 0) S' ∧
      (∀ i ∈ s, S'.label {e i} = some ⟨1, x i⟩ ∧ S'.orient {e i} = ε i) ∧
      ∀ u, (∀ i ∈ s, u ≠ {e i}) → S'.label u = S.label u ∧ S'.orient u = S.orient u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, hS, fun i hi => absurd hi (notMem_empty i), fun _ _ => ⟨rfl, rfl⟩⟩
  | insert j s hj ih =>
    obtain ⟨T, hT, h, h'⟩ := ih
    have hjr : T.label {e j} = some ⟨3, r⟩ :=
      (h' _ fun i hi e' => hj (by rwa [he (singleton_injective e')])).1.trans (hr j)
    have hv : e j ∈ T.vertices := mem_faces.2 (by rw [hjr]; rfl)
    refine ⟨pierce T hv (x j) (ε j), ⟨fun w hw => ?_, ?_⟩, fun i hi => ?_, fun u hu => ?_⟩
    · exact isModelledAt_pierce hv _ _ A (hx j) hjr
        (hT.1 w (show {w} ∈ T.faces from faces_pierce hv (x j) (ε j) ▸ hw))
    · rw [underlying_pierce]
      exact hT.2
    · rcases eq_or_ne i j with rfl | hij
      · exact pierce_self hv _ _
      · have hne : ({e i} : Finset ℕ) ≠ {e j} := fun e' => hij (he (singleton_injective e'))
        rw [(pierce_of_ne hv _ _ hne).1, (pierce_of_ne hv _ _ hne).2]
        exact h i (mem_of_mem_insert_of_ne hi hij)
    · have h₁ := pierce_of_ne hv (x j) (ε j) (hu j (mem_insert_self j s))
      have h₂ := h' u fun i hi => hu i (mem_insert_of_mem hi)
      exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

end FurtherTheory.RTDefect

end
