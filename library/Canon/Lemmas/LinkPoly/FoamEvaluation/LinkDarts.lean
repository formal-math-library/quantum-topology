/-
The darts of the link of a vertex of a closed foam and the sector function of a selection.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding
import Canon.Lemmas.LinkPoly.FoamEvaluation.PlanarRotation

/-!
# Darts at a vertex of a closed foam

A dart is a side of a triangle with one of its ends; it stands at the point of the link of that
end which is given by the other end. At every point of a link there are the two darts of a regular
edge or the three of a binding.

* `GlFoam.Foam.dartsWith_cases`: the darts at a point of a link.
* `GlFoam.Foam.exists_third_dart`: the link has no end points.
* `GlFoam.Foam.mem_branchPoints_iff`: the branch points of a link are the bindings.
* `GlFoam.Foam.turnsTo_total`: the turn.
* `GlFoam.Foam.exists_sector`: a function on the darts at a vertex changing by a given unit cycle
  across a triangle and along a turn; this is where compatibility of the cyclic orders is used.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α]

namespace Foam

variable {F : Foam α}

/-- A side with one of its ends, the first one for `true`. -/
abbrev Dart (F : Foam α) : Type := F.Side × Bool

/-- The other end of the side of a dart. -/
def dartNode (d : F.Dart) : α := if d.2 then head F.vertex d.1 else tail F.vertex d.1

/-- The darts at the same point of the same link as a given one. -/
def dartsWith (d : F.Dart) : Finset F.Dart :=
  Finset.univ.filter fun e =>
    dartPoint F.vertex e = dartPoint F.vertex d ∧ dartNode e = dartNode d

/-- Membership in the darts at one point of a link. -/
theorem mem_dartsWith {d e : F.Dart} :
    e ∈ dartsWith d ↔
      dartPoint F.vertex e = dartPoint F.vertex d ∧ dartNode e = dartNode d := by
  simp [dartsWith]

/-- The point and the node of a dart span its edge. -/
theorem edge_eq (d : F.Dart) : edge F.vertex d.1 = s(dartPoint F.vertex d, dartNode d) := by
  rcases d with ⟨s, _ | _⟩ <;> simp [edge, dartPoint, dartNode, Sym2.eq_swap]

/-- A dart is determined by its side and its point. -/
theorem dart_ext {d e : F.Dart} (hs : e.1 = d.1)
    (hp : dartPoint F.vertex e = dartPoint F.vertex d) : e = d := by
  obtain ⟨s, b⟩ := d
  obtain ⟨s', b'⟩ := e
  obtain rfl : s' = s := hs
  cases b <;> cases b' <;> simp_all [dartPoint, tail_ne_head, (tail_ne_head s').symm]

/-- The darts at one point of a link are given by the sides along their edge. -/
theorem mem_dartsWith_iff {d e : F.Dart} :
    e ∈ dartsWith d ↔
      edge F.vertex e.1 = edge F.vertex d.1 ∧ dartPoint F.vertex e = dartPoint F.vertex d := by
  rw [mem_dartsWith, edge_eq, edge_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, h2], h1⟩
  · rintro ⟨h1, h2⟩
    rw [h2] at h1
    exact ⟨h2, (Sym2.congr_right).1 h1⟩

/-- The dart of a side that runs against that of a given dart, at the same point. -/
theorem dartPoint_not {s s' : F.Side} (h1 : tail F.vertex s' = head F.vertex s)
    (h2 : head F.vertex s' = tail F.vertex s) (b : Bool) :
    dartPoint F.vertex (s', !b) = dartPoint F.vertex (s, b) := by
  cases b <;> simp [dartPoint, h1, h2]

/-- The three darts at a point of a link that lies on a binding: those of the two thin sides
look one way and that of the thick side the other. -/
theorem dartsWith_of_thick {s : F.Side} (h : IsThick F.vertex F.prev s) (b : Bool) :
    dartsWith (s, b) =
      ({(s, b), (F.prev s, !b), (F.prev (F.prev s), !b)} : Finset F.Dart) := by
  classical
  obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick h
  have hs := (sidesAlong_of_binding h.1).2.2.2
  ext e
  rw [mem_dartsWith_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hp⟩
    have hm : e.1 ∈ sidesAlong F.vertex s := mem_sidesAlong.2 he
    rw [hs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm
    · exact Or.inl (dart_ext (d := (s, b)) hm hp)
    · exact Or.inr (Or.inl (dart_ext (d := (F.prev s, !b)) hm
        (hp.trans (dartPoint_not a1 a2 b).symm)))
    · exact Or.inr (Or.inr (dart_ext (d := (F.prev (F.prev s), !b)) hm
        (hp.trans (dartPoint_not a3 a4 b).symm)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨edge_prev h.1, dartPoint_not a1 a2 b⟩
    · exact ⟨(edge_prev (isBinding_prev h.1)).trans (edge_prev h.1), dartPoint_not a3 a4 b⟩

/-- The two darts at a point of a link that lies on a regular edge. -/
theorem dartsWith_of_regular {d : F.Dart} (h : Triangulation.IsRegular F.vertex d.1) :
    ∃ e : F.Dart, e.1 ≠ d.1 ∧ e.2 = !d.2 ∧ dartsWith d = ({d, e} : Finset F.Dart) := by
  classical
  obtain ⟨s, b⟩ := d
  obtain ⟨s', hne, a1, a2, hs⟩ := exists_opposite h
  refine ⟨(s', !b), hne, rfl, ?_⟩
  ext e
  rw [mem_dartsWith_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨he, hp⟩
    have hm : e.1 ∈ sidesAlong F.vertex s := mem_sidesAlong.2 he
    rw [hs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · exact Or.inl (dart_ext (d := (s, b)) hm hp)
    · exact Or.inr (dart_ext (d := (s', !b)) hm (hp.trans (dartPoint_not a1 a2 b).symm))
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · have hm : s' ∈ sidesAlong F.vertex s := by rw [hs]; simp
      exact ⟨mem_sidesAlong.1 hm, dartPoint_not a1 a2 b⟩

/-- In a closed foam a point of a link has the two darts of a regular edge or the three of a
binding. -/
theorem dartsWith_cases (hF : F.IsClosed) (d : F.Dart) :
    (∃ e : F.Dart, Triangulation.IsRegular F.vertex d.1 ∧ e.1 ≠ d.1 ∧ e.2 = !d.2 ∧
      dartsWith d = ({d, e} : Finset F.Dart)) ∨
      ∃ s b, IsThick F.vertex F.prev s ∧ (s, b) ∈ dartsWith d ∧
        dartsWith d = ({(s, b), (F.prev s, !b), (F.prev (F.prev s), !b)} : Finset F.Dart) := by
  rcases hF.regular_or_binding d.1 with h | h
  · obtain ⟨e, h1, h2, h3⟩ := dartsWith_of_regular h
    exact Or.inl ⟨e, h, h1, h2, h3⟩
  · obtain ⟨s, ⟨hs, he⟩, -⟩ := existsUnique_thick h
    obtain ⟨b, hb⟩ : ∃ b, dartPoint F.vertex (s, b) = dartPoint F.vertex d := by
      have hm : dartPoint F.vertex d ∈ edge F.vertex s := by
        rw [he, edge_eq]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hm with h1 | h1
      · exact ⟨true, h1.symm⟩
      · exact ⟨false, h1.symm⟩
    have hm : (s, b) ∈ dartsWith d := mem_dartsWith_iff.2 ⟨he, hb⟩
    refine Or.inr ⟨s, b, hs, hm, ?_⟩
    rw [← dartsWith_of_thick hs b]
    ext e
    rw [mem_dartsWith_iff, mem_dartsWith_iff]
    simp only [he, hb]

/-- The number of darts at a point of a link is the number of sides along its edge. -/
theorem card_dartsWith (hF : F.IsClosed) (d : F.Dart) :
    (dartsWith d).card = (sidesAlong F.vertex d.1).card := by
  classical
  rcases dartsWith_cases hF d with ⟨e, hr, hne, -, heq⟩ | ⟨s, b, hs, hm, heq⟩
  · have : d ≠ e := fun h => hne (by rw [h])
    rw [heq, Finset.card_pair this, hr]
  · obtain ⟨h1, h2, h3, -⟩ := sidesAlong_of_binding hs.1
    have he : edge F.vertex d.1 = edge F.vertex s := ((mem_dartsWith_iff.1 hm).1).symm
    rw [heq, Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]),
      Finset.card_insert_of_notMem (by simp [h3.symm]), Finset.card_singleton,
      sidesAlong_congr he, hs.1]

/-- The turn to the other corner changes the end. -/
theorem otherCorner_snd (d : F.Dart) : (otherCorner d).2 = !d.2 := by
  rcases d with ⟨s, _ | _⟩ <;> rfl

/-- The turn to the other corner stays in the triangle. -/
theorem otherCorner_fst (d : F.Dart) : (otherCorner d).1.1 = d.1.1 := by
  rcases d with ⟨s, _ | _⟩ <;> rfl

/-- The turn to the other corner is an involution. -/
theorem otherCorner_otherCorner (d : F.Dart) : otherCorner (otherCorner d) = d := by
  rcases d with ⟨⟨t, k⟩, _ | _⟩ <;> simp [otherCorner]

/-- The turn to the other corner stays at the vertex. -/
theorem dartPoint_otherCorner (d : F.Dart) :
    dartPoint F.vertex (otherCorner d) = dartPoint F.vertex d := by
  rcases d with ⟨⟨t, k⟩, _ | _⟩ <;> simp [otherCorner, dartPoint, tail, head]

/-- The two darts at a corner of a triangle. -/
theorem dartPoint_mem (d : F.Dart) :
    dartPoint F.vertex d ∈ Set.range (F.vertex d.1.1) ∧
      dartNode d ∈ Set.range (F.vertex d.1.1) := by
  rcases d with ⟨⟨t, k⟩, _ | _⟩ <;> simp [dartPoint, dartNode, tail, head]

/-- The two darts at a corner stand at two different points of the link. -/
theorem dartNode_otherCorner_ne (d : F.Dart) : dartNode (otherCorner d) ≠ dartNode d := by
  intro h
  have h1 : edge F.vertex (otherCorner d).1 = edge F.vertex d.1 := by
    rw [edge_eq, edge_eq, dartPoint_otherCorner, h]
  have h2 := eq_of_edge_eq (otherCorner_fst d) h1
  rcases d with ⟨⟨t, k⟩, _ | _⟩ <;> simp [otherCorner] at h2

/-- Two darts at a vertex with the same two points of the link at their corners are one. -/
theorem dart_eq_of_nodes {d e : F.Dart} (hp : dartPoint F.vertex e = dartPoint F.vertex d)
    (hn : dartNode e = dartNode d)
    (ho : dartNode (otherCorner e) = dartNode (otherCorner d)) : e = d := by
  classical
  have himg : ∀ x : F.Dart, Finset.univ.image (F.vertex x.1.1) =
      ({dartPoint F.vertex x, dartNode x, dartNode (otherCorner x)} : Finset α) := by
    rintro ⟨⟨t, k⟩, b⟩
    have hu : (Finset.univ : Finset (Fin 3)) = {k, k + 1, k + 2} := by
      fin_cases k <;> decide
    rw [hu]
    have e1 : k - 1 = k + 2 := by omega
    have e2 : k + 1 + 1 = k + 2 := by omega
    cases b <;> ext x <;>
      simp [otherCorner, dartPoint, dartNode, tail, head, e1, e2, or_left_comm]
  have ht : e.1.1 = d.1.1 := F.triangle_injective (by
    show Finset.univ.image (F.vertex e.1.1) = Finset.univ.image (F.vertex d.1.1)
    rw [himg, himg, hp, hn, ho])
  exact dart_ext (eq_of_edge_eq ht (by rw [edge_eq, edge_eq, hp, hn])) hp

/-- Every arc of a link is a corner. -/
theorem exists_dart_of_adj {v : α} {z z' : neighbours F.vertex v}
    (h : (linkGraph F.vertex v).Adj z z') :
    ∃ d : F.Dart, dartPoint F.vertex d = v ∧ dartNode d = z ∧
      dartNode (otherCorner d) = z' := by
  obtain ⟨hne, t, ⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have hnv : ∀ w : neighbours F.vertex v, (w : α) ≠ v := by
    rintro ⟨w, s, hs⟩ hw
    obtain rfl : w = v := hw
    exact tail_ne_head s (Sym2.eq_iff.1 hs |>.elim (fun h => h.1.trans h.2.symm)
      fun h => h.1.trans h.2.symm)
  have hak : a ≠ k := fun e => hnv z (by rw [← ha, e, hk])
  have hbk : b ≠ k := fun e => hnv z' (by rw [← hb, e, hk])
  have hab : a ≠ b := fun e => hne (Subtype.ext (by rw [← ha, ← hb, e]))
  rcases (by omega : a = k + 1 ∨ a = k - 1) with rfl | rfl
  · obtain rfl : b = k - 1 := by omega
    exact ⟨((t, k), true), hk, ha, by simp [otherCorner, dartNode, tail, hb]⟩
  · obtain rfl : b = k + 1 := by omega
    refine ⟨((t, k - 1), false), ?_, by simp [dartNode, tail, ha], ?_⟩
    · simpa [dartPoint, head] using hk
    · simpa [otherCorner, dartNode, head] using hb

/-- The point of the link of a dart. -/
theorem dartNode_mem_neighbours (d : F.Dart) :
    dartNode d ∈ neighbours F.vertex (dartPoint F.vertex d) :=
  ⟨d.1, edge_eq d⟩

/-- Every point of a link has a dart. -/
theorem exists_dart_of_neighbour {v : α} (z : neighbours F.vertex v) :
    ∃ d : F.Dart, dartPoint F.vertex d = v ∧ dartNode d = z := by
  obtain ⟨z, s, hs⟩ := z
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(s, true), h1, h2⟩
  · exact ⟨(s, false), h2, h1⟩

/-- The degree of a point of a link is the number of sides along its edge. -/
theorem ncard_neighborSet (hF : F.IsClosed) (d : F.Dart)
    {z : neighbours F.vertex (dartPoint F.vertex d)} (hz : (z : α) = dartNode d) :
    ((linkGraph F.vertex (dartPoint F.vertex d)).neighborSet z).ncard =
      (sidesAlong F.vertex d.1).card := by
  classical
  rw [← card_dartsWith hF]
  let g : ∀ e ∈ (dartsWith d : Set F.Dart), neighbours F.vertex (dartPoint F.vertex d) :=
    fun e he => ⟨dartNode (otherCorner e), by
      rw [← (mem_dartsWith.1 (Finset.mem_coe.1 he)).1, ← dartPoint_otherCorner e]
      exact dartNode_mem_neighbours _⟩
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr g ?_ ?_ ?_).symm
  · intro e he
    obtain ⟨h1, h2⟩ := mem_dartsWith.1 (Finset.mem_coe.1 he)
    refine ⟨fun h => dartNode_otherCorner_ne e ?_, e.1.1, ?_, ?_, ?_⟩
    · have : (z : α) = (g e he : α) := congrArg Subtype.val h
      rw [hz, ← h2] at this
      exact this.symm
    · rw [← h1]; exact (dartPoint_mem e).1
    · rw [hz, ← h2]; exact (dartPoint_mem e).2
    · show dartNode (otherCorner e) ∈ _
      rw [← otherCorner_fst]; exact (dartPoint_mem (otherCorner e)).2
  · intro e e' he he' h
    obtain ⟨h1, h2⟩ := mem_dartsWith.1 (Finset.mem_coe.1 he)
    obtain ⟨h1', h2'⟩ := mem_dartsWith.1 (Finset.mem_coe.1 he')
    exact dart_eq_of_nodes (h1.trans h1'.symm) (h2.trans h2'.symm) (congrArg Subtype.val h)
  · intro y hy
    obtain ⟨e, h1, h2, h3⟩ := exists_dart_of_adj hy
    exact ⟨e, Finset.mem_coe.2 (mem_dartsWith.2 ⟨h1, h2.trans hz⟩), Subtype.ext h3⟩

/-- The branch points of a link are the bindings. -/
theorem mem_branchPoints_iff (hF : F.IsClosed) (d : F.Dart)
    {z : neighbours F.vertex (dartPoint F.vertex d)} (hz : (z : α) = dartNode d) :
    z ∈ branchPoints (linkGraph F.vertex (dartPoint F.vertex d)) ↔
      IsBinding F.vertex d.1 := by
  rw [branchPoints, Set.mem_ofPred_eq, ncard_neighborSet hF d hz, IsBinding]

/-- The vertices of a closed foam have the links of interior points. -/
theorem isInteriorLink_of_closed (hF : F.IsClosed) (d : F.Dart) :
    IsInteriorLink (linkGraph F.vertex (dartPoint F.vertex d)) := by
  have hv : dartPoint F.vertex d ∈ points F.vertex := by
    obtain ⟨k, hk⟩ := (dartPoint_mem d).1
    exact Finset.mem_image.2 ⟨(d.1.1, k), Finset.mem_univ _, hk⟩
  refine (F.link _ hv).resolve_right fun ⟨hT, hcard, _, _⟩ => ?_
  have : Finite (neighbours F.vertex (dartPoint F.vertex d)) := by
    refine ((Set.finite_range fun e : F.Dart => dartNode e).subset ?_).to_subtype
    intro z hz
    obtain ⟨e, -, he⟩ := exists_dart_of_neighbour ⟨z, hz⟩
    exact ⟨e, he⟩
  have : Fintype (neighbours F.vertex (dartPoint F.vertex d)) := Fintype.ofFinite _
  have : Nontrivial (neighbours F.vertex (dartPoint F.vertex d)) := by
    rw [Nat.card_eq_fintype_card] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  classical
  obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨e, he, hze⟩ := exists_dart_of_neighbour z
  have h2 : ((linkGraph F.vertex (dartPoint F.vertex d)).neighborSet z).ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      SimpleGraph.card_neighborSet_eq_degree, hz]
  have h3 : ∀ (v : α) (y : neighbours F.vertex v), v = dartPoint F.vertex e →
      (y : α) = dartNode e →
      ((linkGraph F.vertex v).neighborSet y).ncard = (sidesAlong F.vertex e.1).card := by
    rintro v y rfl hy
    exact ncard_neighborSet hF e hy
  rw [h3 _ z he.symm hze.symm] at h2
  exact hF e.1 h2

/-- Along a regular edge the turn passes to the other dart. -/
theorem turnsTo_regular {d e : F.Dart} (hr : Triangulation.IsRegular F.vertex d.1)
    (h : TurnsTo F.vertex F.prev d e) : e ∈ dartsWith d ∧ e ≠ d := by
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨mem_dartsWith_iff.2 ⟨h2, h1⟩, fun he => ?_⟩
  have hnb : ¬ IsBinding F.vertex d.1 := by
    unfold IsBinding Triangulation.IsRegular at *
    omega
  rcases h4 hnb with h' | h'
  · exact h' (by rw [he])
  · unfold IsBoundary Triangulation.IsRegular at *
    omega

open scoped Classical in
/-- Around a binding the turn follows the cyclic order at the end where the thin sides start and
the reverse order at the other. -/
theorem turnsTo_binding {d e : F.Dart} (hb : IsBinding F.vertex d.1)
    (h : TurnsTo F.vertex F.prev d e) :
    e.1 = (if d.2 = true ↔ ¬ IsThick F.vertex F.prev d.1 then F.prev d.1
      else F.prev (F.prev d.1)) := by
  rcases h.2.2.1 hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2]; exact h1
  · rw [if_neg (fun h' => ?_)]
    · exact h1
    · cases hd : d.2 <;> simp_all

/-- Every dart has one turn. -/
theorem turnsTo_total (hF : F.IsClosed) (d : F.Dart) :
    ∃! e, TurnsTo F.vertex F.prev d e := by
  classical
  rcases hF.regular_or_binding d.1 with hr | hb
  · obtain ⟨e, hne, -, heq⟩ := dartsWith_of_regular hr
    have hm : e ∈ dartsWith d := by rw [heq]; simp
    obtain ⟨he, hp⟩ := mem_dartsWith_iff.1 hm
    refine ⟨e, ⟨hp, he, fun hb => ?_, fun _ => Or.inl hne⟩, fun x hx => ?_⟩
    · unfold IsBinding Triangulation.IsRegular at *
      omega
    · obtain ⟨hxm, hxd⟩ := turnsTo_regular hr hx
      rw [heq] at hxm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
      exact hxm.resolve_left hxd
  · have key : ∀ s', edge F.vertex s' = edge F.vertex d.1 →
        ∃ e : F.Dart, e.1 = s' ∧ dartPoint F.vertex e = dartPoint F.vertex d := by
      intro s' hs'
      have hm : dartPoint F.vertex d ∈ edge F.vertex s' := by
        rw [hs', edge_eq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hm with h1 | h1
      · exact ⟨(s', true), rfl, h1.symm⟩
      · exact ⟨(s', false), rfl, h1.symm⟩
    have e1 := edge_prev hb
    have e2 := (edge_prev (isBinding_prev hb)).trans e1
    by_cases hc : d.2 = true ↔ ¬ IsThick F.vertex F.prev d.1
    · obtain ⟨e, he, hp⟩ := key _ e1
      refine ⟨e, ⟨hp, he ▸ e1, fun _ => Or.inl ⟨he, hc⟩, fun h => absurd hb h⟩, fun x hx => ?_⟩
      have := turnsTo_binding hb hx
      rw [if_pos hc, ← he] at this
      exact dart_ext this (hx.1.trans hp.symm)
    · obtain ⟨e, he, hp⟩ := key _ e2
      refine ⟨e, ⟨hp, he ▸ e2, fun _ => Or.inr ⟨he, ?_⟩, fun h => absurd hb h⟩, fun x hx => ?_⟩
      · cases hd : d.2 <;> simp_all
      · have := turnsTo_binding hb hx
        rw [if_neg hc, ← he] at this
        exact dart_ext this (hx.1.trans hp.symm)

/-- Compatibility of the cyclic orders in use: for every unit cycle some function on the darts at
a vertex changes by its weight, modulo two, across a triangle and along a turn. -/
theorem exists_sector (hF : F.IsClosed) {w : Fin F.numTriangles → ℤ} (hw : F.IsCycleWeight w)
    (v : α) :
    ∃ f : F.Dart → ZMod 2, ∀ d : F.Dart, dartPoint F.vertex d = v →
      f (otherCorner d) = f d + (w d.1.1 : ZMod 2) ∧
        ∀ e, TurnsTo F.vertex F.prev d e → f e = f d + (w d.1.1 : ZMod 2) := by
  classical
  let D := {d : F.Dart // dartPoint F.vertex d = v}
  by_cases hD : IsEmpty D
  · exact ⟨0, fun d hd => (hD.false ⟨d, hd⟩).elim⟩
  rw [not_isEmpty_iff] at hD
  obtain ⟨⟨d₀, hd₀⟩⟩ := hD
  have hWfin : Finite (neighbours F.vertex v) := by
    refine ((Set.finite_range fun e : F.Dart => dartNode e).subset ?_).to_subtype
    intro z hz
    obtain ⟨e, -, he⟩ := exists_dart_of_neighbour ⟨z, hz⟩
    exact ⟨e, he⟩
  have : Fintype (neighbours F.vertex v) := Fintype.ofFinite _
  let flip : Equiv.Perm D :=
    { toFun := fun d => ⟨otherCorner d.1, (dartPoint_otherCorner d.1).trans d.2⟩
      invFun := fun d => ⟨otherCorner d.1, (dartPoint_otherCorner d.1).trans d.2⟩
      left_inv := fun d => Subtype.ext (otherCorner_otherCorner d.1)
      right_inv := fun d => Subtype.ext (otherCorner_otherCorner d.1) }
  choose nx hnx hnu using fun d : D => turnsTo_total hF d.1
  let nxD : D → D := fun d => ⟨nx d, (hnx d).1.trans d.2⟩
  let node : D → neighbours F.vertex v :=
    fun d => ⟨dartNode d.1,
      (congrArg (fun u => dartNode d.1 ∈ neighbours F.vertex u) d.2).mp (dartNode_mem_neighbours d.1)⟩
  have hsame : ∀ d : D, nx d ∈ dartsWith d.1 := fun d =>
    mem_dartsWith_iff.2 ⟨(hnx d).2.1, (hnx d).1⟩
  -- the turn goes round the darts at each point of the link
  have horbit : ∀ (d d' : D), d'.1 ∈ dartsWith d.1 →
      d' = d ∨ d' = nxD d ∨ d' = nxD (nxD d) := by
    intro d d' hd'
    rcases hF.regular_or_binding d.1.1 with hr | hb
    · obtain ⟨e, -, -, heq⟩ := dartsWith_of_regular hr
      have h1 := hsame d
      have h2 := (turnsTo_regular hr (hnx d)).2
      rw [heq] at hd' h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd' h1
      rcases hd' with hd' | hd'
      · exact Or.inl (Subtype.ext hd')
      · exact Or.inr (Or.inl (Subtype.ext (hd'.trans (h1.resolve_left h2).symm)))
    · obtain ⟨e1, e2⟩ : edge F.vertex (nxD d).1.1 = edge F.vertex d.1.1 ∧
          edge F.vertex (nxD (nxD d)).1.1 = edge F.vertex d.1.1 :=
        ⟨(hnx d).2.1, (hnx (nxD d)).2.1.trans (hnx d).2.1⟩
      obtain ⟨n1, n2, n3, heq⟩ := sidesAlong_of_binding hb
      have hb1 : IsBinding F.vertex (nxD d).1.1 := by
        unfold IsBinding at *; rwa [sidesAlong_congr e1]
      obtain ⟨s, ⟨hs, hse⟩, huniq⟩ := existsUnique_thick hb
      have hflag : ∀ x : D, edge F.vertex x.1.1 = edge F.vertex d.1.1 →
          ((x.1.2 = true ↔ ¬ IsThick F.vertex F.prev x.1.1) ↔
            v = head F.vertex s) := by
        intro x hx
        have hm : x.1.1 ∈ sidesAlong F.vertex s := mem_sidesAlong.2 (hx.trans hse.symm)
        rw [(sidesAlong_of_binding hs.1).2.2.2] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        obtain ⟨a1, a2, a3, a4⟩ := ends_of_thick hs
        have hp := x.2
        have hd := tail_ne_head s
        have k1 := not_isThick_prev hs
        have k2 := not_isThick_prev_prev hs
        unfold dartPoint at hp
        rcases hm with hm | hm | hm <;> rw [hm] at hp ⊢ <;>
          cases hx2 : x.1.2 <;> simp_all
      have t1 := turnsTo_binding hb (hnx d)
      have t2 := turnsTo_binding hb1 (hnx (nxD d))
      have hmem : d'.1.1 ∈ sidesAlong F.vertex d.1.1 :=
        mem_sidesAlong.2 (mem_dartsWith_iff.1 hd').1
      rw [heq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have ext' : ∀ x : D, d'.1.1 = x.1.1 → d' = x := fun x hx =>
        Subtype.ext (dart_ext hx (d'.2.trans x.2.symm))
      by_cases hc : v = head F.vertex s
      · rw [if_pos ((hflag d rfl).2 hc)] at t1
        rw [if_pos ((hflag (nxD d) e1).2 hc), show (nxD d).1.1 = F.prev d.1.1 from t1] at t2
        rcases hmem with hm | hm | hm
        · exact Or.inl (ext' d hm)
        · exact Or.inr (Or.inl (ext' (nxD d) (hm.trans t1.symm)))
        · exact Or.inr (Or.inr (ext' (nxD (nxD d)) (hm.trans t2.symm)))
      · rw [if_neg (fun h => hc ((hflag d rfl).1 h))] at t1
        rw [if_neg (fun h => hc ((hflag (nxD d) e1).1 h)),
          show (nxD d).1.1 = F.prev (F.prev d.1.1) from t1,
          (F.prev_of_binding _ hb).2.2] at t2
        rcases hmem with hm | hm | hm
        · exact Or.inl (ext' d hm)
        · exact Or.inr (Or.inr (ext' (nxD (nxD d)) (hm.trans t2.symm)))
        · exact Or.inr (Or.inl (ext' (nxD d) (hm.trans t1.symm)))
  have hsurj : Function.Surjective nxD := by
    intro d
    have hd : ∀ x : D, x.1 ∈ dartsWith d.1 → d.1 ∈ dartsWith x.1 := fun x hx => by
      rw [mem_dartsWith] at hx ⊢
      exact ⟨hx.1.symm, hx.2.symm⟩
    rcases horbit (nxD d) d (hd _ (hsame d)) with h | h | h
    · exact ⟨d, h.symm⟩
    · exact ⟨nxD d, h.symm⟩
    · exact ⟨nxD (nxD d), h.symm⟩
  let turn : Equiv.Perm D := Equiv.ofBijective nxD
    ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  have hturn_node : ∀ d, node (turn d) = node d := fun d =>
    Subtype.ext (mem_dartsWith.1 (hsame d)).2
  have hnode : ∀ d d', node d = node d' ↔ turn.SameCycle d d' := by
    intro d d'
    constructor
    · intro h
      have hm : d'.1 ∈ dartsWith d.1 :=
        mem_dartsWith.2 ⟨d'.2.trans d.2.symm, (congrArg Subtype.val h).symm⟩
      rcases horbit d d' hm with rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by rw [zpow_one]; rfl⟩
      · exact ⟨2, by rw [zpow_two]; rfl⟩
    · rintro ⟨i, rfl⟩
      induction i using Int.induction_on with
      | zero => simp
      | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hturn_node, ih]
      | pred i ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        rw [← hturn_node (turn⁻¹ _), Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        exact ih
  have hsurjnode : Function.Surjective node := fun z => by
    obtain ⟨d, hd, hz⟩ := exists_dart_of_neighbour z
    exact ⟨⟨d, hd⟩, Subtype.ext hz⟩
  obtain ⟨hconn, -⟩ := hd₀ ▸ isInteriorLink_of_closed hF d₀
  let r := Equiv.Perm.SameCycle.setoid flip ⊔ Equiv.Perm.SameCycle.setoid turn
  have hr_node : ∀ d d', node d = node d' → r d d' := fun d d' h =>
    (le_sup_right : Equiv.Perm.SameCycle.setoid turn ≤ r) ((hnode d d').1 h)
  have hall : ∀ d d', r d d' := by
    intro d d'
    obtain ⟨p⟩ := hconn.preconnected (node d) (node d')
    have : ∀ {z z'} (_ : (linkGraph F.vertex v).Walk z z'), ∀ a b, node a = z → node b = z' →
        r a b := by
      intro z z' q
      induction q with
      | nil => exact fun a b ha hb => hr_node a b (ha.trans hb.symm)
      | @cons z u w hadj q ih =>
        intro a b ha hb
        obtain ⟨e, he, hez, heu⟩ := exists_dart_of_adj hadj
        refine Setoid.trans (hr_node a ⟨e, he⟩ (ha.trans (Subtype.ext hez.symm))) ?_
        refine Setoid.trans ((le_sup_left : Equiv.Perm.SameCycle.setoid flip ≤ r)
          ⟨1, by rw [zpow_one]⟩) (ih (flip ⟨e, he⟩) b (Subtype.ext heu) hb)
    exact this p d d' rfl rfl
  have hv : v ∈ points F.vertex := by
    obtain ⟨k, hk⟩ := (dartPoint_mem d₀).1
    exact Finset.mem_image.2 ⟨(d₀.1.1, k), Finset.mem_univ _, hk.trans hd₀⟩
  -- twice as many darts as triangles
  have hcard : Fintype.card D =
      2 * (Finset.univ.filter fun t => ∃ k, F.vertex t k = v).card := by
    let T' := {t // t ∈ Finset.univ.filter fun t => ∃ k, F.vertex t k = v}
    let g : D → T' × Bool := fun d => (⟨d.1.1.1, by
      obtain ⟨k, hk⟩ := (dartPoint_mem d.1).1
      simpa using ⟨k, hk.trans d.2⟩⟩, d.1.2)
    have hg : Function.Bijective g := by
      constructor
      · intro a b hab
        obtain ⟨⟨⟨t, k⟩, bo⟩, ha⟩ := a
        obtain ⟨⟨⟨t', k'⟩, bo'⟩, hb⟩ := b
        obtain rfl : t = t' := congrArg (fun x : T' × Bool => x.1.1) hab
        obtain rfl : bo = bo' := congrArg (fun x : T' × Bool => x.2) hab
        have := ha.trans hb.symm
        cases bo <;> simp only [dartPoint, tail, head, if_true, Bool.false_eq_true, if_false] at this
        · obtain rfl : k = k' := add_right_cancel (F.vertex_injective t this)
          rfl
        · obtain rfl : k = k' := F.vertex_injective t this
          rfl
      · rintro ⟨⟨t, ht⟩, bo⟩
        obtain ⟨k, hk⟩ := (Finset.mem_filter.1 ht).2
        cases bo
        · exact ⟨⟨((t, k - 1), false), by simp [dartPoint, head, hk]⟩, rfl⟩
        · exact ⟨⟨((t, k), true), by simp [dartPoint, tail, hk]⟩, rfl⟩
    rw [Fintype.card_of_bijective hg, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
      mul_comm]
  have heuler : Nat.card (Quot fun d d' : D => d' = turn (flip d)) +
      Fintype.card (neighbours F.vertex v) = Fintype.card D / 2 + 2 := by
    have hq : Nat.card (Quot fun d d' : D => d' = turn (flip d)) =
        Nat.card (LinkFace F.vertex F.prev v) := by
      refine Nat.card_congr (Quot.congr (Equiv.refl _) fun d d' => ?_)
      constructor
      · rintro rfl
        exact hnx (flip d)
      · intro h
        exact Subtype.ext (hnu (flip d) _ h)
    have := F.compatible v hv
    unfold IsCompatibleAt at this
    rw [Nat.card_eq_fintype_card (α := neighbours F.vertex v), ← hq] at this
    rw [hcard, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    exact this
  let S : D → ZMod 2 := fun d => (w d.1.1.1 : ZMod 2)
  have heven : ∀ z, ∑ d ∈ Finset.univ.filter (fun d => node d = z), S d = 0 := by
    intro z
    obtain ⟨⟨d, hd⟩, hdz⟩ := hsurjnode z
    have hmap : (Finset.univ.filter (fun d => node d = z)).map
        ⟨Subtype.val, Subtype.val_injective⟩ = dartsWith d := by
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, mem_dartsWith,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2.trans hd.symm, (congrArg Subtype.val (hx.trans hdz.symm))⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨e, h1.trans hd⟩, (Subtype.ext h2).trans hdz, rfl⟩
    have := Finset.sum_map (Finset.univ.filter (fun d => node d = z))
      ⟨Subtype.val, Subtype.val_injective⟩ (fun e : F.Dart => (w e.1.1 : ZMod 2))
    rw [hmap] at this
    refine this.symm.trans ?_
    rcases dartsWith_cases hF d with ⟨e, hr, hne, -, heq⟩ | ⟨s, b, hs, -, heq⟩
    · have he : e ∈ dartsWith d := by rw [heq]; simp
      rw [heq, Finset.sum_pair (fun h => hne (by rw [h])),
        hw.regular d.1 e.1 hr (mem_dartsWith_iff.1 he).1, CharTwo.add_self_eq_zero]
    · obtain ⟨h1, h2, h3, -⟩ := sidesAlong_of_binding hs.1
      rw [heq, Finset.sum_insert (by simp [h1.symm, h2.symm]),
        Finset.sum_pair (by simp [h3.symm]), hw.binding s hs, Int.cast_add,
        CharTwo.add_self_eq_zero]
  obtain ⟨g, hg1, hg2⟩ := LinkPoly.FoamEvaluation.exists_side_function flip turn node
    (fun d => Subtype.ext (otherCorner_otherCorner d.1))
    (fun d h => dartNode_otherCorner_ne d.1 (congrArg (fun x : D => dartNode x.1) h))
    hsurjnode hnode hall heuler S
    (fun d => by show (w (otherCorner d.1).1.1 : ZMod 2) = _; rw [otherCorner_fst]) heven
  refine ⟨fun d => if hd : dartPoint F.vertex d = v then g ⟨d, hd⟩ else 0, fun d hd => ⟨?_, ?_⟩⟩
  · simp only [dif_pos hd, dif_pos ((dartPoint_otherCorner d).trans hd)]
    exact hg1 ⟨d, hd⟩
  · intro e he
    simp only [dif_pos hd, dif_pos (he.1.trans hd)]
    rw [show (⟨e, he.1.trans hd⟩ : D) = turn ⟨d, hd⟩ from Subtype.ext (hnu ⟨d, hd⟩ e he)]
    exact hg2 ⟨d, hd⟩

end Foam

end GlFoam
