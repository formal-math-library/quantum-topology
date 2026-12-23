import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkDarts
import Canon.Lemmas.LinkPoly.FoamEvaluation.SurfaceRestrict

/-!
# The surface of a unit cycle in a closed foam

The triangles on which a unit cycle `w` does not vanish, read backwards where it is `-1`, are a
closed oriented surface.

* `GlFoam.Foam.IsUnitCycle.exists_partner`: every edge of the surface has two sides in it.
* `GlFoam.Foam.IsUnitCycle.isTriangleSurface`: it is a triangle surface without boundary.
* `GlFoam.Foam.IsUnitCycle.even_eulerChar`: its Euler characteristic is even.
* `GlFoam.Foam.IsUnitCycle.isUnitCycle_cut`, `GlFoam.Foam.IsUnitCycle.eulerChar_component_le_two`:
  its components.
* `GlFoam.Foam.IsUnitCycle.eulerChar_emod_two_part`: a part of it with circles as boundary has the
  parity of their number.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α]

namespace Foam

variable {F : Foam α}

/-- The first end of a side in the orientation of a weight: the tail where the weight is positive,
the head elsewhere. -/
def dirTail (F : Foam α) (w : Fin F.numTriangles → ℤ) (s : F.Side) : α :=
  if 0 < w s.1 then tail F.vertex s else head F.vertex s

/-- The second end of a side in the orientation of a weight. -/
def dirHead (F : Foam α) (w : Fin F.numTriangles → ℤ) (s : F.Side) : α :=
  if 0 < w s.1 then head F.vertex s else tail F.vertex s

/-- The third vertex of the triangle of a side. -/
def apex (F : Foam α) (s : F.Side) : α := F.vertex s.1 (s.2 + 2)

/-- A side is the edge between its two directed ends. -/
theorem edge_eq_dir (w : Fin F.numTriangles → ℤ) (s : F.Side) :
    edge F.vertex s = s(F.dirTail w s, F.dirHead w s) := by
  unfold dirTail dirHead edge
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- The directed ends of a side differ. -/
theorem dirTail_ne_dirHead (w : Fin F.numTriangles → ℤ) (s : F.Side) :
    F.dirTail w s ≠ F.dirHead w s := by
  unfold dirTail dirHead
  split_ifs
  · exact tail_ne_head s
  · exact (tail_ne_head s).symm

/-- Sides along one edge have different third vertices. -/
theorem eq_of_apex_eq {s s' : F.Side} (he : edge F.vertex s' = edge F.vertex s)
    (ha : F.apex s' = F.apex s) : s' = s := by
  refine eq_of_edge_eq (F.triangle_injective ?_) he
  have key : ∀ r : F.Side, Finset.univ.image (F.vertex r.1) =
      {tail F.vertex r, head F.vertex r, F.apex r} := by
    intro r
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, tail, head, apex]
    constructor
    · rintro ⟨k, rfl⟩
      rcases (show k = r.2 ∨ k = r.2 + 1 ∨ k = r.2 + 2 by omega) with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  show Finset.univ.image (F.vertex s'.1) = Finset.univ.image (F.vertex s.1)
  rw [key, key, ha]
  rcases ends_of_edge_eq he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.insert_comm]

/-- In a closed foam the link of every vertex is that of an interior point. -/
theorem IsClosed.isInteriorLink (hF : F.IsClosed) {v : α} (hv : v ∈ points F.vertex) :
    IsInteriorLink (linkGraph F.vertex v) := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  exact isInteriorLink_of_closed hF ((t, k), true)

namespace IsUnitCycle

variable {w : Fin F.numTriangles → ℤ}

/-- Where a unit cycle does not vanish on a side, it does not vanish on exactly one further side
along the same edge, and the two are directed against each other. -/
theorem exists_partner (hF : F.IsClosed) (hw : F.IsUnitCycle w) {s : F.Side} (hs : w s.1 ≠ 0) :
    ∃ s', s' ≠ s ∧ w s'.1 ≠ 0 ∧ edge F.vertex s' = edge F.vertex s ∧
      F.dirTail w s' = F.dirHead w s ∧ F.dirHead w s' = F.dirTail w s ∧
      ∀ r, edge F.vertex r = edge F.vertex s → w r.1 ≠ 0 → r = s ∨ r = s' := by
  rcases hF.regular_or_binding s with h | h
  · obtain ⟨s', hne, h1, h2, hall⟩ := exists_opposite h
    have he : edge F.vertex s' = edge F.vertex s := mem_sidesAlong.1 (by rw [hall]; simp)
    have hws := hw.regular s s' h he
    refine ⟨s', hne, hws ▸ hs, he, ?_, ?_, fun r hr _ => ?_⟩
    · simp only [dirTail, dirHead, hws]
      split_ifs <;> assumption
    · simp only [dirTail, dirHead, hws]
      split_ifs <;> assumption
    · have := mem_sidesAlong.2 hr
      rw [hall] at this
      simpa using this
  · obtain ⟨d, ⟨hd, hde⟩, -⟩ := existsUnique_thick h
    obtain ⟨n1, n2, n3, hall⟩ := sidesAlong_of_binding hd.1
    obtain ⟨a1, a2, b1, b2⟩ := ends_of_thick hd
    have e1 := (edge_prev hd.1).trans hde
    have e2 := ((edge_prev (isBinding_prev hd.1)).trans (edge_prev hd.1)).trans hde
    have hsum := hw.binding d hd
    have hmem : ∀ r, edge F.vertex r = edge F.vertex s →
        r = d ∨ r = F.prev d ∨ r = F.prev (F.prev d) := fun r hr => by
      have := mem_sidesAlong.2 (hr.trans hde.symm)
      rw [hall] at this
      simpa using this
    rcases hw.bound d.1 with hd' | hd' | hd' <;>
      rcases hw.bound (F.prev d).1 with ha | ha | ha <;>
      rcases hw.bound (F.prev (F.prev d)).1 with hb | hb | hb <;>
      first
        | omega
        | (rcases hmem s rfl with hsd | hsd | hsd <;> rw [hsd] at hs hde e1 e2 hmem ⊢ <;>
            first
              | omega
              | (refine ⟨d, ?_⟩
                 refine ⟨by first | exact n1.symm | exact n2.symm, by omega, hde, ?_, ?_,
                   fun r hr hr0 => ?_⟩
                 all_goals first
                   | (rcases hmem r hr with rfl | rfl | rfl <;> tauto)
                   | simp [dirTail, dirHead, hd', ha, hb, a1, a2, b1, b2])
              | (refine ⟨F.prev d, ?_⟩
                 refine ⟨by first | exact n1 | exact n3.symm, by omega, e1, ?_, ?_,
                   fun r hr hr0 => ?_⟩
                 all_goals first
                   | (rcases hmem r hr with rfl | rfl | rfl <;> tauto)
                   | simp [dirTail, dirHead, hd', ha, hb, a1, a2, b1, b2])
              | (refine ⟨F.prev (F.prev d), ?_⟩
                 refine ⟨by first | exact n2 | exact n3, by omega, e2, ?_, ?_,
                   fun r hr hr0 => ?_⟩
                 all_goals first
                   | (rcases hmem r hr with rfl | rfl | rfl <;> tauto)
                   | simp [dirTail, dirHead, hd', ha, hb, a1, a2, b1, b2]))

/-- The vertices of a selected triangle in the order of its orientation in the surface. -/
def orientedVertex (F : Foam α) (w : Fin F.numTriangles → ℤ) (t : {t // w t ≠ 0}) (k : Fin 3) : α :=
  F.vertex t.1 (if 0 < w t.1 then k else -k)

/-- The side of the foam of a side of the surface. -/
def underlyingSide (F : Foam α) (w : Fin F.numTriangles → ℤ) (x : {t // w t ≠ 0} × Fin 3) :
    F.Side :=
  (x.1.1, if 0 < w x.1.1 then x.2 else -x.2 - 1)

/-- A side of the surface runs between the directed ends of its side in the foam. -/
theorem triSide_orientedVertex (x : {t // w t ≠ 0} × Fin 3) :
    triSide (orientedVertex F w) x =
      (F.dirTail w (underlyingSide F w x), F.dirHead w (underlyingSide F w x)) := by
  unfold triSide orientedVertex underlyingSide dirTail dirHead tail head
  split_ifs
  · rfl
  · have h1 : -x.2 - 1 + 1 = -x.2 := sub_add_cancel _ _
    have h2 : -(x.2 + 1) = -x.2 - 1 := by rw [neg_add, sub_eq_add_neg]
    simp only [h1, h2]

/-- Different sides of the surface are different sides of the foam. -/
theorem underlyingSide_injective : Function.Injective (underlyingSide F w) := by
  rintro ⟨⟨t, ht⟩, k⟩ ⟨⟨t', ht'⟩, k'⟩ h
  simp only [underlyingSide, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  split_ifs at h <;> simp_all

/-- Every selected side of the foam is a side of the surface. -/
theorem exists_underlyingSide {s : F.Side} (hs : w s.1 ≠ 0) :
    ∃ x : {t // w t ≠ 0} × Fin 3, x.1 = ⟨s.1, hs⟩ ∧ underlyingSide F w x = s := by
  refine ⟨(⟨s.1, hs⟩, if 0 < w s.1 then s.2 else -s.2 - 1), rfl, ?_⟩
  unfold underlyingSide
  split_ifs with h
  · rfl
  · simp [sub_eq_add_neg]

/-- The selected triangles around a vertex are connected. -/
theorem link_connected (hF : F.IsClosed) (hw : F.IsUnitCycle w)
    (a b : {t // w t ≠ 0} × Fin 3)
    (hab : orientedVertex F w a.1 a.2 = orientedVertex F w b.1 b.2) :
    Relation.EqvGen (CornerAdj (orientedVertex F w)) a b := by
  classical
  set q := orientedVertex F w
  set v := q a.1 a.2 with hv
  have hmem : v ∈ points F.vertex :=
    Finset.mem_image.2 ⟨(a.1.1, _), Finset.mem_univ _, rfl⟩
  have hL := hF.isInteriorLink hmem
  let G := linkGraph F.vertex v
  let H : SimpleGraph (neighbours F.vertex v) :=
    { Adj := fun x y => x ≠ y ∧ ∃ t, w t ≠ 0 ∧ v ∈ Set.range (F.vertex t) ∧
        (x : α) ∈ Set.range (F.vertex t) ∧ (y : α) ∈ Set.range (F.vertex t)
      symm := ⟨fun _ _ ⟨h, t, h0, h1, h2, h3⟩ => ⟨h.symm, t, h0, h1, h3, h2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hle : H ≤ G := fun x y ⟨h, t, _, h1, h2, h3⟩ => ⟨h, t, h1, h2, h3⟩
  have hrange : ∀ (t : {t // w t ≠ 0}) (x : α),
      x ∈ Set.range (q t) ↔ x ∈ Set.range (F.vertex t.1) := by
    intro t x
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨if 0 < w t.1 then k else -k, ?_⟩
      show F.vertex t.1 _ = _
      split_ifs <;> simp
  -- selected sides along the edge from `v` to a neighbour
  have side_of : ∀ (x : neighbours F.vertex v) (t : Fin F.numTriangles),
      v ∈ Set.range (F.vertex t) → (x : α) ∈ Set.range (F.vertex t) →
      ∃ r : F.Side, r.1 = t ∧ edge F.vertex r = s(v, x.1) := by
    rintro x t ⟨k, hk⟩ ⟨l, hl⟩
    have hkl : k ≠ l := fun e => by
      obtain ⟨r, hr⟩ := x.2
      have : v ≠ x.1 := fun e' => tail_ne_head r
        ((Sym2.eq_iff.1 hr).elim (fun h => h.1.trans (e'.trans h.2.symm))
          fun h => h.1.trans (e'.symm.trans h.2.symm))
      exact this (hk.symm.trans ((congrArg _ e).trans hl))
    rcases (show l = k + 1 ∨ k = l + 1 by omega) with rfl | rfl
    · exact ⟨(t, k), rfl, Sym2.eq_iff.2 (Or.inl ⟨hk, hl⟩)⟩
    · exact ⟨(t, l), rfl, Sym2.eq_iff.2 (Or.inr ⟨hl, hk⟩)⟩
  have third : ∀ (x y : neighbours F.vertex v) (r : F.Side), x ≠ y →
      edge F.vertex r = s(v, x.1) → (y : α) ∈ Set.range (F.vertex r.1) → F.apex r = y.1 := by
    rintro x y r hne hr ⟨m, hm⟩
    have hvy : y.1 ≠ v := fun e => by
      obtain ⟨u, hu⟩ := y.2
      rw [e] at hu
      exact tail_ne_head u ((Sym2.eq_iff.1 hu).elim (fun h => h.1.trans h.2.symm)
        fun h => h.1.trans h.2.symm)
    have hxy : y.1 ≠ x.1 := fun e => hne (Subtype.ext e.symm)
    rcases (show m = r.2 ∨ m = r.2 + 1 ∨ m = r.2 + 2 by omega) with rfl | rfl | rfl
    · rcases Sym2.eq_iff.1 hr with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd (hm.symm.trans h1) hvy
      · exact absurd (hm.symm.trans h1) hxy
    · rcases Sym2.eq_iff.1 hr with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact absurd (hm.symm.trans h2) hxy
      · exact absurd (hm.symm.trans h2) hvy
    · exact hm
  have other : ∀ (x : neighbours F.vertex v) (r : F.Side), w r.1 ≠ 0 →
      edge F.vertex r = s(v, x.1) → ∃ y, H.Adj x y ∧ y.1 = F.apex r := by
    intro x r hr0 hr
    have hv' : v ∈ Set.range (F.vertex r.1) ∧ (x : α) ∈ Set.range (F.vertex r.1) := by
      rcases Sym2.eq_iff.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨_, h1⟩, _, h2⟩
      · exact ⟨⟨_, h2⟩, _, h1⟩
    have hmem' : F.apex r ∈ neighbours F.vertex v := by
      rcases Sym2.eq_iff.1 hr with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨(r.1, r.2 + 2), by
          simp [edge, tail, head, apex, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, ← h1,
            Sym2.eq_swap]⟩
      · exact ⟨(r.1, r.2 + 1), by
          simp [edge, tail, head, apex, add_assoc, show (1 : Fin 3) + 1 = 2 from rfl, ← h2]⟩
    refine ⟨⟨F.apex r, hmem'⟩, ⟨fun e => ?_, r.1, hr0, hv'.1, hv'.2, ⟨_, rfl⟩⟩, rfl⟩
    have e' : x.1 = F.apex r := congrArg Subtype.val e
    rcases Sym2.eq_iff.1 hr with ⟨-, h2⟩ | ⟨h1, -⟩
    · have := F.vertex_injective r.1 (h2.trans e'); omega
    · have := F.vertex_injective r.1 (h1.trans e'); omega
  have hsel : ∀ x, (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2 := by
    intro x
    by_cases hx : ∃ r : F.Side, w r.1 ≠ 0 ∧ edge F.vertex r = s(v, x.1)
    · obtain ⟨r, hr0, hr⟩ := hx
      obtain ⟨r', hne, hr'0, hr', -, -, huniq⟩ := exists_partner hF hw hr0
      obtain ⟨y, hy, hy'⟩ := other x r hr0 hr
      obtain ⟨z, hz, hz'⟩ := other x r' hr'0 (hr'.trans hr)
      refine Or.inr (Set.ncard_eq_two.2 ⟨y, z,
        fun e => hne (eq_of_apex_eq hr' (by rw [← hz', ← hy', e])), ?_⟩)
      ext u
      constructor
      · rintro ⟨hne', t, ht0, h1, h2, h3⟩
        obtain ⟨s, rfl, hs⟩ := side_of x t h1 h2
        have ha := third x u s hne' hs h3
        rcases huniq s (hs.trans hr.symm) ht0 with rfl | rfl
        · exact Or.inl (Subtype.ext (ha.symm.trans hy'.symm))
        · exact Or.inr (Subtype.ext (ha.symm.trans hz'.symm))
      · rintro (rfl | rfl)
        · exact hy
        · exact hz
    · refine Or.inl ?_
      suffices H.neighborSet x = ∅ by rw [this, Set.ncard_empty]
      refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨_, t, ht0, h1, h2, _⟩ => hx ?_
      obtain ⟨s, rfl, hs⟩ := side_of x t h1 h2
      exact ⟨s, ht0, hs⟩
  -- corners with a common edge at `v`
  let Has : {t // w t ≠ 0} × Fin 3 → neighbours F.vertex v → Prop := fun c x =>
    q c.1 c.2 = v ∧ (q c.1 (c.2 + 1) = x.1 ∨ q c.1 (c.2 + 2) = x.1)
  have same : ∀ c c' x, Has c x → Has c' x → CornerAdj q c c' := by
    rintro c c' x ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨h1.trans h1'.symm, ?_⟩
    rcases h2 with h2 | h2 <;> rcases h2' with h2' | h2'
    · exact Or.inl (h2.trans h2'.symm)
    · exact Or.inr (Or.inl (h2.trans h2'.symm))
    · exact Or.inr (Or.inr (Or.inl (h2.trans h2'.symm)))
    · exact Or.inr (Or.inr (Or.inr (h2.trans h2'.symm)))
  have along : ∀ x y, H.Walk x y → ∀ c c', Has c x → Has c' y →
      Relation.EqvGen (CornerAdj q) c c' := by
    intro x y p
    induction p with
    | nil => exact fun c c' h h' => .rel _ _ (same c c' _ h h')
    | @cons x y z hxy p ih =>
      intro c c' h h'
      obtain ⟨hne, t, ht0, hvt, hxt, hyt⟩ := hxy
      obtain ⟨k, hk⟩ := (hrange ⟨t, ht0⟩ v).2 hvt
      have hany : ∀ u : neighbours F.vertex v, (u : α) ∈ Set.range (F.vertex t) →
          Has (⟨t, ht0⟩, k) u := by
        intro u hu
        obtain ⟨m, hm⟩ := (hrange ⟨t, ht0⟩ u.1).2 hu
        rcases (show m = k ∨ m = k + 1 ∨ m = k + 2 by omega) with rfl | rfl | rfl
        · exfalso
          obtain ⟨r, hr⟩ := u.2
          rw [hm.symm.trans hk] at hr
          exact tail_ne_head r ((Sym2.eq_iff.1 hr).elim (fun h => h.1.trans h.2.symm)
            fun h => h.1.trans h.2.symm)
        · exact ⟨hk, Or.inl hm⟩
        · exact ⟨hk, Or.inr hm⟩
      exact Relation.EqvGen.trans _ _ _ (.rel _ _ (same c _ _ h (hany x hxt)))
        (ih _ _ (hany y hyt) h')
  -- every corner has an edge at `v` with selected triangles on both sides
  have start : ∀ c, q c.1 c.2 = v → ∃ x, Has c x ∧ (H.neighborSet x).ncard ≠ 0 := by
    intro c hc
    have hside := triSide_orientedVertex (F := F) (w := w) c
    have he : edge F.vertex (underlyingSide F w c) = s(v, q c.1 (c.2 + 1)) := by
      rw [edge_eq_dir w, ← hc]
      exact congrArg (fun z : α × α => s(z.1, z.2)) hside.symm
    let x : neighbours F.vertex v := ⟨q c.1 (c.2 + 1), _, he⟩
    obtain ⟨y, hy, -⟩ := other x (underlyingSide F w c) c.1.2 he
    refine ⟨x, ⟨hc, Or.inl rfl⟩, fun h0 => ?_⟩
    have hfin : (H.neighborSet x).Finite :=
      (Set.finite_of_ncard_pos (s := (linkGraph F.vertex v).neighborSet x)
        (by rcases hL.2.1 x with h | h <;> omega)).subset fun z hz => hle hz
    rw [Set.ncard_eq_zero hfin] at h0
    exact Set.eq_empty_iff_forall_notMem.1 h0 y hy
  obtain ⟨x, hx, hx2⟩ := start a rfl
  obtain ⟨y, hy, hy2⟩ := start b hab.symm
  obtain ⟨p⟩ := hL.selection_reachable hle hsel hx2 hy2
  exact along x y p a b hx hy

/-- The selected triangles of a unit cycle of a closed foam are a triangle surface. -/
theorem isTriangleSurface (hF : F.IsClosed) (hw : F.IsUnitCycle w) :
    IsTriangleSurface (orientedVertex F w) ∧
      ∀ x, ¬ IsBoundarySide (orientedVertex F w) x := by
  have closed : ∀ x, ¬ IsBoundarySide (orientedVertex F w) x := by
    intro x hx
    obtain ⟨s', -, hs'0, -, h1, h2, -⟩ := exists_partner hF hw
      (s := underlyingSide F w x) x.1.2
    obtain ⟨y, -, hy⟩ := exists_underlyingSide hs'0
    refine hx y ?_
    rw [triSide_orientedVertex, triSide_orientedVertex, hy, Prod.swap_prod_mk, h1, h2]
  refine ⟨⟨fun x => ?_, fun x y hxy => ?_, fun x _ hx _ => absurd hx (closed x),
    fun x _ hx _ => absurd hx (closed x), link_connected hF hw⟩, closed⟩
  · rw [triSide_orientedVertex]
    exact dirTail_ne_dirHead w _
  · rw [triSide_orientedVertex, triSide_orientedVertex, Prod.mk.injEq] at hxy
    refine underlyingSide_injective ?_
    obtain ⟨s', -, -, -, h1, -, huniq⟩ := exists_partner hF hw
      (s := underlyingSide F w x) x.1.2
    have he : edge F.vertex (underlyingSide F w y) = edge F.vertex (underlyingSide F w x) := by
      rw [edge_eq_dir w, edge_eq_dir w, hxy.1, hxy.2]
    rcases huniq _ he y.1.2 with h | h
    · exact h.symm
    · exfalso
      rw [h, h1] at hxy
      exact dirTail_ne_dirHead w _ hxy.1

/-- The Euler characteristic of some selected triangles, counted in the surface. -/
theorem eulerChar_eq_natCard (A : Finset (Fin F.numTriangles)) (T : Type) [Finite T]
    (e : T → {t // w t ≠ 0}) (hinj : Function.Injective e)
    (hA : ∀ t, t ∈ A ↔ ∃ x, (e x).1 = t) :
    eulerChar F.vertex A =
      (Nat.card (Set.range fun x : T × Fin 3 => orientedVertex F w (e x.1) x.2) : ℤ) -
        Nat.card (Set.range fun x : T × Fin 3 =>
          s(orientedVertex F w (e x.1) x.2, orientedVertex F w (e x.1) (x.2 + 1))) +
        Nat.card T := by
  classical
  have h1 : Set.range (fun x : T × Fin 3 => orientedVertex F w (e x.1) x.2) =
      ↑((A ×ˢ Finset.univ).image fun s => tail F.vertex s) := by
    ext u
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨x, k⟩, rfl⟩
      exact ⟨((e x).1, if 0 < w (e x).1 then k else -k), (hA _).2 ⟨x, rfl⟩, rfl⟩
    · rintro ⟨⟨t, k⟩, ht, rfl⟩
      obtain ⟨x, rfl⟩ := (hA t).1 ht
      refine ⟨(x, if 0 < w (e x).1 then k else -k), ?_⟩
      unfold orientedVertex tail
      split_ifs <;> simp
  have h2 : Set.range (fun x : T × Fin 3 =>
      s(orientedVertex F w (e x.1) x.2, orientedVertex F w (e x.1) (x.2 + 1))) =
      ↑((A ×ˢ Finset.univ).image fun s => edge F.vertex s) := by
    ext u
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_univ, and_true]
    have key : ∀ x : T × Fin 3,
        s(orientedVertex F w (e x.1) x.2, orientedVertex F w (e x.1) (x.2 + 1)) =
          edge F.vertex (underlyingSide F w (e x.1, x.2)) := by
      intro x
      rw [edge_eq_dir w]
      exact congrArg (fun z : α × α => s(z.1, z.2)) (triSide_orientedVertex (e x.1, x.2))
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨underlyingSide F w (e x.1, x.2), (hA _).2 ⟨x.1, rfl⟩, (key x).symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, hx⟩ := (hA s.1).1 hs
      obtain ⟨y, hy1, hy2⟩ := exists_underlyingSide (w := w) (s := s) (hx ▸ (e x).2)
      have : e x = y.1 := Subtype.ext (hx.trans (congrArg Subtype.val hy1).symm)
      exact ⟨(x, y.2), by rw [key, this, hy2]⟩
  have h3 : Nat.card T = A.card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨(e x).1, (hA _).2 ⟨x, rfl⟩⟩) ⟨?_, ?_⟩)
    · exact fun x y h => hinj (Subtype.ext (congrArg Subtype.val h :))
    · rintro ⟨t, ht⟩
      obtain ⟨x, rfl⟩ := (hA t).1 ht
      exact ⟨x, rfl⟩
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h1, h2, Set.ncard_coe_finset,
    Set.ncard_coe_finset, h3]
  rfl

/-- The triangles on which a weight does not vanish. -/
def selection (F : Foam α) (w : Fin F.numTriangles → ℤ) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => w t ≠ 0

/-- The Euler characteristic of the surface of a unit cycle is even. -/
theorem even_eulerChar (hF : F.IsClosed) (hw : F.IsUnitCycle w) :
    Even (eulerChar F.vertex (selection F w)) := by
  rw [eulerChar_eq_natCard (selection F w) {t // w t ≠ 0} id Function.injective_id
    (by simp [selection])]
  exact (isTriangleSurface hF hw).1.even_euler (isTriangleSurface hF hw).2

/-- The connected component of a selected triangle. -/
abbrev Component (F : Foam α) (w : Fin F.numTriangles → ℤ) : Type :=
  Quot (TrianglesMeet (orientedVertex F w))

/-- A weight cut down to one component of its surface. -/
noncomputable def cut (F : Foam α) (w : Fin F.numTriangles → ℤ) (C : Component F w)
    (t : Fin F.numTriangles) : ℤ := by
  classical exact if h : w t ≠ 0 then if Quot.mk _ (⟨t, h⟩ : {t // w t ≠ 0}) = C then w t else 0 else 0

/-- Selected triangles with a common edge lie in one component. -/
theorem component_eq_of_edge_eq {s s' : F.Side} (he : edge F.vertex s' = edge F.vertex s)
    (hs : w s.1 ≠ 0) (hs' : w s'.1 ≠ 0) :
    (Quot.mk _ ⟨s'.1, hs'⟩ : Component F w) = Quot.mk _ ⟨s.1, hs⟩ := by
  refine Quot.sound ?_
  have : ∀ (t : {t // w t ≠ 0}) k, ∃ l, orientedVertex F w t l = F.vertex t.1 k := fun t k => by
    refine ⟨if 0 < w t.1 then k else -k, ?_⟩
    unfold orientedVertex
    split_ifs <;> simp
  rcases ends_of_edge_eq he with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨k, hk⟩ := this ⟨s'.1, hs'⟩ s'.2
    obtain ⟨l, hl⟩ := this ⟨s.1, hs⟩ s.2
    exact ⟨k, l, hk.trans (h.trans hl.symm)⟩
  · obtain ⟨k, hk⟩ := this ⟨s'.1, hs'⟩ s'.2
    obtain ⟨l, hl⟩ := this ⟨s.1, hs⟩ (s.2 + 1)
    exact ⟨k, l, hk.trans (h.trans hl.symm)⟩

/-- A unit cycle cut down to a component is a unit cycle. -/
theorem isUnitCycle_cut (hw : F.IsUnitCycle w) (C : Component F w) :
    F.IsUnitCycle (cut F w C) := by
  classical
  have val : ∀ (t : Fin F.numTriangles), cut F w C t = w t ∨ cut F w C t = 0 := fun t => by
    unfold cut; split_ifs <;> simp
  have same : ∀ s s' : F.Side, edge F.vertex s' = edge F.vertex s → w s.1 ≠ 0 → w s'.1 ≠ 0 →
      (cut F w C s.1 = w s.1 ↔ cut F w C s'.1 = w s'.1) := by
    intro s s' he h h'
    unfold cut
    rw [dif_pos h, dif_pos h', component_eq_of_edge_eq he h h']
    split_ifs <;> simp [Ne.symm h, Ne.symm h']
  refine { regular := fun s s' hs he => ?_, binding := fun s hs => ?_, bound := fun t => ?_ }
  · have h1 := hw.regular s s' hs he
    by_cases h : w s.1 = 0
    · rcases val s.1 with a | a <;> rcases val s'.1 with b | b <;> omega
    · have := same s s' he h (h1 ▸ h)
      rcases val s.1 with a | a <;> rcases val s'.1 with b | b <;> omega
  · have h1 := hw.binding s hs
    have e1 := edge_prev hs.1
    have e2 := (edge_prev (isBinding_prev hs.1)).trans e1
    have s1 := same s (F.prev s) e1
    have s2 := same s (F.prev (F.prev s)) e2
    have s3 := same (F.prev s) (F.prev (F.prev s)) (e2.trans e1.symm)
    have b0 := hw.bound s.1
    have b1 := hw.bound (F.prev s).1
    have b2 := hw.bound (F.prev (F.prev s)).1
    rcases val s.1 with a | a <;> rcases val (F.prev s).1 with b | b <;>
      rcases val (F.prev (F.prev s)).1 with c | c <;> omega
  · rcases val t with h | h <;> rw [h]
    · exact hw.bound t
    · simp

/-- The triangles of a component. -/
theorem mem_selection_cut {C : Component F w} {t : Fin F.numTriangles} :
    t ∈ selection F (cut F w C) ↔ ∃ h : w t ≠ 0, Quot.mk _ ⟨t, h⟩ = C := by
  classical
  simp only [selection, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold cut
  split_ifs with h h'
  · exact ⟨fun _ => ⟨h, h'⟩, fun _ => h⟩
  · exact ⟨fun c => absurd rfl c, fun ⟨_, e⟩ => absurd e h'⟩
  · exact ⟨fun c => absurd rfl c, fun ⟨e, _⟩ => absurd e h⟩

/-- The Euler characteristic of a component of the surface is at most two. -/
theorem eulerChar_component_le_two (hF : F.IsClosed) (hw : F.IsUnitCycle w) (C : Component F w) :
    eulerChar F.vertex (selection F (cut F w C)) ≤ 2 := by
  classical
  obtain ⟨hS, hclosed⟩ := isTriangleSurface hF hw
  let A : Set {t // w t ≠ 0} := {t | Quot.mk _ t = C}
  have key : ∀ x : A × Fin 3, ¬ IsBoundarySide (fun t : A => orientedVertex F w t) x := by
    intro x hx
    have hex : ∃ y, triSide (orientedVertex F w) y =
        (triSide (orientedVertex F w) (x.1.1, x.2)).swap := by
      simpa [IsBoundarySide] using hclosed (x.1.1, x.2)
    obtain ⟨y, hy⟩ := hex
    have hyA : Quot.mk _ y.1 = C := by
      rw [← x.1.2]
      refine Quot.sound ⟨y.2, x.2 + 1, ?_⟩
      exact congrArg Prod.fst hy
    exact hx (⟨y.1, hyA⟩, y.2) hy
  have hR := hS.restrict A (fun x _ hx _ => absurd hx (key x)) fun x _ hx _ => absurd hx (key x)
  rw [eulerChar_eq_natCard (selection F (cut F w C)) A Subtype.val Subtype.val_injective
    (fun t => by
      rw [mem_selection_cut]
      exact ⟨fun ⟨h, e⟩ => ⟨⟨⟨t, h⟩, e⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ ⟨x.1.2, x.2⟩⟩)]
  refine hR.euler_le_two fun s t => ?_
  have key2 : ∀ {u v}, Relation.EqvGen (TrianglesMeet (orientedVertex F w)) u v →
      ∀ (hu : u ∈ A) (hv : v ∈ A), Relation.EqvGen
        (TrianglesMeet fun t : A => orientedVertex F w t) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v huv
    induction huv with
    | rel a b h => exact fun _ _ => .rel _ _ h
    | refl a => exact fun _ _ => .refl _
    | symm a b _ ih => exact fun hu hv => (ih hv hu).symm _ _
    | trans a b c h1 _ ih1 ih2 =>
      intro hu hv
      have hb : b ∈ A := (Quot.eqvGen_sound h1).symm.trans hu
      exact (ih1 hu hb).trans _ _ _ (ih2 hb hv)
  exact key2 (Quot.eqvGen_exact (s.2.trans t.2.symm)) s.2 t.2

/-- A boundary side of a part of the surface: a side of one of its triangles whose edge has no
other side in the part. -/
def IsPartBoundary (F : Foam α) (A : Finset (Fin F.numTriangles)) (s : F.Side) : Prop :=
  s.1 ∈ A ∧ ∀ r : F.Side, edge F.vertex r = edge F.vertex s → r.1 ∈ A → r = s

/-- A part of the surface of a unit cycle with at most one boundary edge in and one out at every
vertex has the parity of the number of its boundary circles. -/
theorem eulerChar_emod_two_part (hF : F.IsClosed) (hw : F.IsUnitCycle w)
    (A : Finset (Fin F.numTriangles)) (hA : ∀ t ∈ A, w t ≠ 0)
    (hout : ∀ s s', IsPartBoundary F A s → IsPartBoundary F A s' →
      F.dirTail w s = F.dirTail w s' → s = s')
    (hin : ∀ s s', IsPartBoundary F A s → IsPartBoundary F A s' →
      F.dirHead w s = F.dirHead w s' → s = s') :
    eulerChar F.vertex A % 2 =
      (Nat.card (Quot fun s s' : {s // IsPartBoundary F A s} =>
        ∃ v, v ∈ edge F.vertex s.1 ∧ v ∈ edge F.vertex s'.1) : ℤ) % 2 := by
  classical
  obtain ⟨hS, -⟩ := isTriangleSurface hF hw
  let B : Set {t // w t ≠ 0} := {t | t.1 ∈ A}
  let q := fun t : B => orientedVertex F w t
  let u : B × Fin 3 → F.Side := fun x => underlyingSide F w (x.1.1, x.2)
  have side : ∀ x, triSide q x = (F.dirTail w (u x), F.dirHead w (u x)) :=
    fun x => triSide_orientedVertex (x.1.1, x.2)
  have uinj : Function.Injective u := fun x y h => by
    have := underlyingSide_injective h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  have lift : ∀ s : F.Side, s.1 ∈ A → ∃ x, u x = s := by
    intro s hs
    obtain ⟨y, h1, h2⟩ := exists_underlyingSide (w := w) (hA _ hs)
    exact ⟨(⟨y.1, show y.1.1 ∈ A by rw [h1]; exact hs⟩, y.2), h2⟩
  have bd : ∀ x, IsBoundarySide q x ↔ IsPartBoundary F A (u x) := by
    intro x
    refine ⟨fun hx => ⟨x.1.2, fun r he hr => ?_⟩, fun hx y hy => ?_⟩
    · obtain ⟨y, rfl⟩ := lift r hr
      obtain ⟨s', -, -, -, h1, h2, huniq⟩ := exists_partner hF hw (s := u x) x.1.1.2
      rcases huniq (u y) he y.1.1.2 with h | h
      · exact h
      · refine absurd ?_ (hx y)
        rw [side, side, h, h1, h2]
        rfl
    · rw [side, side, Prod.swap_prod_mk, Prod.mk.injEq] at hy
      have he : edge F.vertex (u y) = edge F.vertex (u x) := by
        rw [edge_eq_dir w, edge_eq_dir w, hy.1, hy.2]
        exact Sym2.eq_swap
      rw [hx.2 (u y) he y.1.2] at hy
      exact dirTail_ne_dirHead w (u x) hy.1
  have hout' : ∀ x y, IsBoundarySide q x → IsBoundarySide q y →
      (triSide q x).1 = (triSide q y).1 → x = y := fun x y hx hy e => by
    rw [side, side] at e
    exact uinj (hout _ _ ((bd x).1 hx) ((bd y).1 hy) e)
  have hin' : ∀ x y, IsBoundarySide q x → IsBoundarySide q y →
      (triSide q x).2 = (triSide q y).2 → x = y := fun x y hx hy e => by
    rw [side, side] at e
    exact uinj (hin _ _ ((bd x).1 hx) ((bd y).1 hy) e)
  rw [eulerChar_eq_natCard (w := w) A B Subtype.val Subtype.val_injective
    (fun t => ⟨fun h => ⟨⟨⟨t, hA t h⟩, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩),
    hS.euler_emod_two_restrict B hout' hin']
  let e : {x // IsBoundarySide q x} ≃ {s // IsPartBoundary F A s} :=
    Equiv.ofBijective (fun x => ⟨u x.1, (bd x.1).1 x.2⟩)
      ⟨fun x y h => Subtype.ext (uinj (congrArg Subtype.val h :)), fun s => by
        obtain ⟨x, hx⟩ := lift s.1 s.2.1
        exact ⟨⟨x, (bd x).2 (hx.symm ▸ s.2)⟩, Subtype.ext hx⟩⟩
  rw [Nat.card_congr (Quot.congr e fun x y => ?_)]
  show (∃ v, (v = (triSide q x.1).1 ∨ v = (triSide q x.1).2) ∧
      (v = (triSide q y.1).1 ∨ v = (triSide q y.1).2)) ↔
    ∃ v, v ∈ edge F.vertex (u x.1) ∧ v ∈ edge F.vertex (u y.1)
  simp only [edge_eq_dir w, Sym2.mem_iff, side]

end IsUnitCycle

end Foam

end GlFoam
