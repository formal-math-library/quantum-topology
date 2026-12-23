/-
Relations between surfaces with intervals in place of incoming circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles.Surfaces

/-!
# Intervals in place of incoming circles: relations and degenerations

Two surfaces with incoming circles are related as the surfaces with intervals in place of the
circles are, and the latter degenerate in the same ways.

## Main results

* `FurtherNotions.CircleCap.relation_openCircles`,
  `FurtherNotions.CircleCap.exists_relation_of_openCircles`: the relations.
* `FurtherNotions.CircleCap.boundaryTerms_openCircles`: the degenerations.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {α β γ : OpenClosedBoundary L} (b : L)
  (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin γ.numOpen)

/-- Slots may be renamed before or after. -/
theorem openCircles_mapSlots (g : ℕ → ℕ) (l : CellList α β) :
    openCircles b e (l.map (mapSlots g)) = (openCircles b e l).map (mapSlots g) := by
  simp only [openCircles, map_map, Function.comp_def, openItem_mapSlots]

/-- Edges and boundaries may be moved before or after. -/
theorem openCircles_mapEnds (g : ℕ → ℕ) (l : CellList α β) :
    openCircles b e (l.map (mapEnds g)) = (openCircles b e l).map (mapEnds g) := by
  simp only [openCircles, map_map, Function.comp_def, openItem_mapEnds]

section Boundary

variable (l : CellList α β) (d : ℤ)

/-- The degree does not change. -/
theorem degree_openCircles : (openCircles b e l).degree d = l.degree d := by
  simp only [CellList.degree, openCircles, map_map, Function.comp_def, degree_openItem]

/-- **Degenerations** of a surface with intervals in place of incoming circles. -/
theorem boundaryTerms_openCircles : (openCircles b e l).boundaryTerms d =
    (l.boundaryTerms d).map (Prod.map id (openCircles b e)) := by
  rw [CellList.boundaryTerms, CellList.boundaryTerms, ← openCircles_mapSlots]
  induction l.map (mapSlots (· + 2)) with
  | nil => rfl
  | cons x l ih =>
    change CellList.splitList d (openItem b e x :: openCircles b e l) = _
    rw [CellList.splitList, CellList.splitList, splitTerms_openItem, degree_openItem, ih,
      map_append, map_map, map_map, map_map, map_map]
    exact congrArg₂ (· ++ ·) (map_congr_left fun t _ => Prod.ext rfl map_append.symm) rfl

end Boundary

variable {b e} {l l' : CellList α β} {m : CellList γ β} {d c : ℤ}

/-- **Related surfaces** are related with intervals in place of incoming circles. -/
theorem relation_openCircles (h : CellRelation d l c l') :
    CellRelation d (openCircles b e l) c (openCircles b e l') := by
  have key {w : List (ℕ × Option L)} {v : Option L} (h : w.getLast?.map Prod.snd = some v) :
      (w.map (fillCorner b)).getLast?.map Prod.snd = some (some (v.getD b)) := by
    have := congrArg (Option.map fun v => some (v.getD b)) h
    rw [Option.map_map] at this
    rw [getLast?_map, Option.map_map]
    exact this
  cases h with
  | rename l σ =>
    rw [openCircles_mapSlots]
    exact .rename _ _
  | exchange pre post x y =>
    rw [openCircles, openCircles, map_append, map_append]
    rw [← degree_openItem (CI' := Fin γ.numClosed) b e x d,
      ← degree_openItem (CI' := Fin γ.numClosed) b e y d]
    exact .exchange _ _ _ _
  | rotate pre post q t =>
    convert CellRelation.rotate (d := d) (openCircles b e pre) (openCircles b e post)
      (fillCorner b q) (t.map (fillCorner b)) using 1 <;> simp [openCircles, openItem, rotationSign]
  | reverse pre post p q =>
    rw [openCircles, openCircles, map_append, map_append]
    exact .reverse _ _ _ _
  | absorbBivalent pre post p q y lp lq hne =>
    rw [openCircles_mapEnds, openCircles, openCircles, map_append, map_append]
    exact .absorbBivalent _ _ _ _ _ _ _ hne
  | absorbUnit pre post p q lp lq x y hp hy =>
    rw [openCircles, openCircles, map_append, map_append]
    exact .absorbUnit _ _ _ _ _ _ _ _ (hp ▸ rfl) (hy ▸ rfl)
  | absorbUnitPair pre post p q v lq hq =>
    subst hq
    rw [openCircles, openCircles, map_append, map_append]
    exact .absorbUnitPair _ _ _ _ _ _ rfl
  | unitAtDisc pre post p q lp lq w hw hp hlast =>
    rw [openCircles, openCircles, map_append, map_append]
    exact .unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) (hp ▸ rfl) (key hlast)
  | unitAtAnnulus pre post p q lp lq c v w hv hp hlast =>
    convert CellRelation.unitAtAnnulus (d := d) (openCircles b e pre) (openCircles b e post) p q
      (some (lp.getD b)) (some (lq.getD b)) c (v.map (fillCorner b)) (w.map (fillCorner b))
      (by simpa using hv) (hp ▸ rfl) (key hlast) using 1 <;>
      simp [openItem, openCircles, fillCorner]

/-- The items at a disc with one slot. -/
theorem exists_unit_of_openCircles {pre post : CellList γ β} {p q : ℕ} {lq : Option L}
    {z : CellItem L _ _ _ _}
    (h : openCircles b e l = pre ++ disc [(q, lq)] :: edge p q :: z :: post) :
    ∃ pre' v z' post', l = pre' ++ disc [(q, v)] :: edge p q :: z' :: post' ∧
      openCircles b e pre' = pre ∧ openItem b e z' = z ∧ openCircles b e post' = post := by
  obtain ⟨pre', r, rfl, rfl, h₁⟩ := map_eq_append_iff.1 h
  obtain ⟨x, r, rfl, hx, h₂⟩ := map_eq_cons_iff.1 h₁
  obtain ⟨y, r, rfl, hy, h₃⟩ := map_eq_cons_iff.1 h₂
  obtain ⟨z', post', rfl, rfl, rfl⟩ := map_eq_cons_iff.1 h₃
  obtain ⟨v, rfl, hv⟩ := openItem_eq_disc.1 hx
  obtain rfl := openItem_eq_edge.1 hy
  obtain ⟨lq, v, rfl, -, h₄⟩ := map_fillCorner_eq_cons.1 hv
  obtain rfl := map_eq_nil_iff.1 h₄
  exact ⟨pre', lq, z', post', rfl, rfl, rfl, rfl⟩

/-- A disc with one slot at the end of an edge to another one has a brane. -/
theorem ne_none_of_unitPair {p q : ℕ} {lp lq : Option L} (hl : l.IsNodal) (hE : edge p q ∈ l)
    (hP : disc [(p, lp)] ∈ l) (hQ : disc [(q, lq)] ∈ l) : lp ≠ none := fun hn => by
  obtain ⟨s, hs, hps⟩ := hl.closed_face p (hl.end_mem_slots hE (by simp [ends]))
    ((CellList.labelAfter_eq hl.nodup_slots hP (by simp [word])).trans hn)
  obtain ⟨c, hc⟩ := CellList.mem_closedInSlots.1 hs
  have hnext {a : ℕ} {v : Option L} (h : disc [(a, v)] ∈ l) : l.next a = a := by
    rw [CellList.next_apply_of_mem_word hl.nodup_slots h (by simp [word])]
    simp [word]
  have := mem_of_sameCycle (S := {p, q}) (Set.toFinite _) (fun x hx => ?_) hps (by simp)
  · cases hl.eq_of_mem_ends hE hc (a := s) (by simpa [ends] using this) (by simp [ends])
  · obtain ⟨h₁, h₂⟩ := hl.opposite_edge hE
    obtain rfl | rfl := hx
    · simp [CellList.faceStep, hnext hP, h₁]
    · simp [CellList.faceStep, hnext hQ, h₂]

/-- **Surfaces that are related with intervals in place of incoming circles** are related. -/
theorem exists_relation_of_openCircles (hl : l.IsNodal)
    (h : CellRelation d (openCircles b e l) c m) :
    ∃ l', openCircles b e l' = m ∧ CellRelation d l c l' := by
  generalize hm : openCircles b e l = m' at h
  cases h with
  | rename m' σ =>
    subst hm
    exact ⟨_, openCircles_mapSlots b e σ l, .rename l σ⟩
  | exchange pre post x y =>
    obtain ⟨pre, r, rfl, rfl, h₁⟩ := map_eq_append_iff.1 hm
    obtain ⟨x, r, rfl, rfl, h₂⟩ := map_eq_cons_iff.1 h₁
    obtain ⟨y, post, rfl, rfl, rfl⟩ := map_eq_cons_iff.1 h₂
    refine ⟨pre ++ y :: x :: post, map_append, ?_⟩
    rw [degree_openItem, degree_openItem]
    exact .exchange _ _ _ _
  | rotate pre post q t =>
    obtain ⟨pre, r, rfl, rfl, h₁⟩ := map_eq_append_iff.1 hm
    obtain ⟨x, post, rfl, hx, rfl⟩ := map_eq_cons_iff.1 h₁
    obtain ⟨v, rfl, hv⟩ := openItem_eq_disc.1 hx
    obtain ⟨q, t, rfl, rfl, rfl⟩ := map_eq_cons_iff.1 hv
    refine ⟨pre ++ disc (t ++ [q]) :: post, by simp [openCircles, openItem], ?_⟩
    convert CellRelation.rotate (d := d) pre post q t using 1
    simp [rotationSign]
  | reverse pre post p q =>
    obtain ⟨pre, r, rfl, rfl, h₁⟩ := map_eq_append_iff.1 hm
    obtain ⟨x, post, rfl, hx, rfl⟩ := map_eq_cons_iff.1 h₁
    obtain rfl := openItem_eq_edge.1 hx
    exact ⟨pre ++ edge q p :: post, map_append, .reverse _ _ _ _⟩
  | absorbBivalent pre post p q y lp lq hne =>
    obtain ⟨pre, r, rfl, rfl, h₁⟩ := map_eq_append_iff.1 hm
    obtain ⟨x, r, rfl, hx, h₂⟩ := map_eq_cons_iff.1 h₁
    obtain ⟨z, post, rfl, hz, rfl⟩ := map_eq_cons_iff.1 h₂
    obtain ⟨v, rfl, hv⟩ := openItem_eq_disc.1 hx
    obtain rfl := openItem_eq_edge.1 hz
    obtain ⟨lp, v, rfl, -, h₃⟩ := map_fillCorner_eq_cons.1 hv
    obtain ⟨lq, v, rfl, -, h₄⟩ := map_fillCorner_eq_cons.1 h₃
    obtain rfl := map_eq_nil_iff.1 h₄
    refine ⟨_, ?_, .absorbBivalent pre post p q y lp lq hne⟩
    rw [openCircles_mapEnds, openCircles, map_append]
  | absorbUnit pre post p q lp lq x y hp hy =>
    obtain ⟨pre, lq, z, post, rfl, rfl, hz, rfl⟩ := exists_unit_of_openCircles hm
    obtain ⟨w, rfl, hw⟩ := openItem_eq_disc.1 hz
    obtain ⟨lp, w, rfl, -, h₁⟩ := map_fillCorner_eq_cons.1 hw
    obtain ⟨x, w, rfl, rfl, h₂⟩ := map_eq_cons_iff.1 h₁
    obtain ⟨y, w, rfl, rfl, h₃⟩ := map_eq_cons_iff.1 h₂
    obtain rfl := map_eq_nil_iff.1 h₃
    have hu := hl.unit_labels (v := []) (w := [x, y]) (a := p) (b := q) (la := lp) (lb := lq)
      (x := disc [(p, lp), x, y]) (by simp) (by simp) (by simp) rfl (by simp)
    exact ⟨pre ++ disc [x, y] :: post, map_append,
      .absorbUnit pre post p q lp lq x y hu.1 (by simpa using hu.2)⟩
  | absorbUnitPair pre post p q v lq hq =>
    obtain ⟨pre, lq, z, post, rfl, rfl, hz, rfl⟩ := exists_unit_of_openCircles hm
    obtain ⟨w, rfl, hw⟩ := openItem_eq_disc.1 hz
    obtain ⟨lp, w, rfl, hv, h₁⟩ := map_fillCorner_eq_cons.1 hw
    obtain rfl := map_eq_nil_iff.1 h₁
    have hne := ne_none_of_unitPair hl (p := p) (q := q) (lp := lp) (lq := lq) (by simp) (by simp)
      (by simp)
    obtain rfl : lp = lq := hl.unit_label_eq (a := p) (b := q) (x := disc [(p, lp)]) (by simp)
      (by simp) (by simp) (by simp [word])
    obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hne
    obtain rfl : u = v := by simpa using hv
    exact ⟨pre ++ freeDisc u :: post, map_append, .absorbUnitPair pre post p q u _ rfl⟩
  | unitAtDisc pre post p q lp lq w hw hp hlast =>
    obtain ⟨pre, lq, z, post, rfl, rfl, hz, rfl⟩ := exists_unit_of_openCircles hm
    obtain ⟨u, rfl, hu⟩ := openItem_eq_disc.1 hz
    obtain ⟨lp, w, rfl, -, rfl⟩ := map_fillCorner_eq_cons.1 hu
    rw [length_map] at hw
    have hu := hl.unit_labels (v := []) (w := w) (a := p) (b := q) (la := lp) (lb := lq)
      (x := disc ((p, lp) :: w)) (by simp) (by simp) (by simp) rfl (by rintro h; simp_all)
    exact ⟨pre ++ post, map_append, .unitAtDisc pre post p q lp lq w hw hu.1 (by simpa using hu.2)⟩
  | unitAtAnnulus pre post p q lp lq c v w hv hp hlast =>
    obtain ⟨pre, lq, z, post, rfl, rfl, hz, rfl⟩ := exists_unit_of_openCircles hm
    obtain ⟨u, rfl, hu⟩ := openItem_eq_annulus.1 hz
    obtain ⟨v, t, rfl, rfl, h₁⟩ := map_eq_append_iff.1 hu
    obtain ⟨lp, w, rfl, -, rfl⟩ := map_fillCorner_eq_cons.1 h₁
    have hv' : v ≠ [] := by simpa using hv
    have hu := hl.unit_labels (v := v) (w := w) (a := p) (b := q) (la := lp) (lb := lq)
      (x := annulus c (v ++ (p, lp) :: w)) (by simp) (by simp) (by simp) rfl (by simp [hv'])
    rw [getLast?_append_of_ne_nil _ hv'] at hu
    exact ⟨pre ++ post, map_append, .unitAtAnnulus pre post p q lp lq c v w hv' hu.1 hu.2⟩

end FurtherNotions.CircleCap
