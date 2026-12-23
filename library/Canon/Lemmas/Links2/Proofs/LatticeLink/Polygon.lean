/-
Lattice polygons, their grid exterior and its meridians: the notions of the proofs and the official
ones.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.GridCells
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Tube
import Canon.Published2.LatticeLink
import Canon.Published2.LatticeLink.Exterior

/-!
# Lattice polygons and their exteriors

The proofs give a lattice knot by a list of integer triples, a lattice polygon.  They refine the
lattice three times, take the cells of the refined polygon out of a box and triangulate the others.
The official notions are for lattice links, given by cyclic lists of points of `ℤ³`.

## Main results

* `isLatticePolygon_iff`: the lattice polygons are the lattice links with one component.
* `isLatticeLink_refined`: the cells of the refined polygon are the vertices of a lattice link.
* `mem_exterior_iff`, `mem_tets_exterior_iff`: the exterior in the proofs is the official exterior
  of this link in the box.
* `exists_meridian_eq`: the meridians in the proofs consist of the edges of the official ones.
-/

open Canon Canon.GridPoint

namespace Published2.Links.LatticePolygon

/-- A closed walk given by a formula is a chain when all steps are related, the last one back to the
first point included. -/
theorem chain_map_range {α : Type*} (r : α → α → Prop) (f : ℕ → α) (n : ℕ) :
    (((List.range n).map f : List α) : Cycle α).Chain r ↔ ∀ k < n, r (f k) (f ((k + 1) % n)) := by
  rcases n with - | n
  · simp
  rw [← Cycle.map_coe, Cycle.chain_map, Cycle.chain_range_succ]
  constructor
  · rintro ⟨h0, h⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact h k hk
    · rwa [Nat.mod_self]
  · intro h
    refine ⟨by simpa using h n n.lt_succ_self, fun m hm => ?_⟩
    have := h m (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at this

/-- The point of `ℤ³` given by three integers. -/
def toPoint (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

/-- Different triples give different points. -/
theorem toPoint_injective : Function.Injective toPoint := fun _ _ h =>
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

/-- **Lattice polygons are the lattice links with one component.** -/
theorem isLatticePolygon_iff (L : List (ℤ × ℤ × ℤ)) :
    IsLatticePolygon L ↔
      Published2.LatticeLink.IsLatticeLink fun _ : Fin 1 => (L.map toPoint : List _) := by
  have hL : (List.range L.length).map (fun k => toPoint (L.getD k 0)) = L.map toPoint :=
    List.ext_getElem (by simp) fun k h _ => by
      rw [List.getElem_map, List.getElem_range, List.getElem_map,
        List.getD_eq_getElem L 0 (by simpa using h)]
  have hchain : ((L.map toPoint : List _) : Cycle (Fin 3 → ℤ)).Chain
      (fun a b => ∑ k, |b k - a k| = 1) ↔ ∀ k < L.length,
        |(L.getD ((k + 1) % L.length) 0).1 - (L.getD k 0).1| +
          |(L.getD ((k + 1) % L.length) 0).2.1 - (L.getD k 0).2.1| +
          |(L.getD ((k + 1) % L.length) 0).2.2 - (L.getD k 0).2.2| = 1 := by
    rw [← hL, chain_map_range]
    simp [Fin.sum_univ_three, toPoint]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ => by simpa using (by omega : 3 ≤ L.length), fun _ => hchain.2 h3,
      fun _ => by simpa using h1.map toPoint_injective,
      fun hij => absurd (Subsingleton.elim _ _) hij⟩
  · rintro ⟨h1, h2, h3, -⟩
    have h3' : L.Nodup := List.Nodup.of_map toPoint (by simpa using h3 0)
    have hs := hchain.1 (h2 0)
    refine ⟨h3', ?_, hs⟩
    by_contra h4
    have hl : L.length = 3 := le_antisymm (by omega) (by simpa using h1 0)
    have s0 := hs 0 (by omega)
    have s1 := hs 1 (by omega)
    have s2 := hs 2 (by omega)
    simp only [hl, Nat.reduceAdd, Nat.reduceMod, Int.abs_eq_natAbs] at s0 s1 s2
    omega

variable {L : List (ℤ × ℤ × ℤ)}

/-- The closed walk of the refined polygon: the cells of its tube in their order. -/
def refined (L : List (ℤ × ℤ × ℤ)) (_ : Fin 1) : Cycle (Fin 3 → ℤ) :=
  ((List.range (3 * L.length)).map fun k => coord (LatticePolygon.tubeCell L k) : List _)

/-- The points of the refined polygon are the cells of the tube. -/
theorem mem_refined_iff {c : GridPoint} (i : Fin 1) :
    coord c ∈ refined L i ↔ c ∈ LatticePolygon.tubeCells L := by
  simp [refined, LatticePolygon.tubeCells, coord_injective.eq_iff]

/-- **The refined polygon of a lattice polygon is a lattice link** with one component. -/
theorem isLatticeLink_refined (h : IsLatticePolygon L) :
    Published2.LatticeLink.IsLatticeLink (refined L) where
  three_le_length _ := by
    have := h.four_le
    simpa [refined] using (by omega : 3 ≤ 3 * L.length)
  chain _ := (chain_map_range _ _ _).2 fun k _ => by
    obtain ⟨i, s, hs, hd⟩ := h.exists_axis k
    rw [LatticePolygon.tubeCell_congr L (Nat.mod_modEq (k + 1) _)]
    simp only [hd, add_sub_cancel_left, apply_ite abs, abs_zero, hs, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  nodup _ := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    have e' := coord_injective e
    have two : ∀ {a b : ℕ}, LatticePolygon.tubeCell L a = LatticePolygon.tubeCell L b →
        ¬ b ≡ a + 1 [MOD 3 * L.length] := fun {a b} e hab => by
      obtain ⟨i, s, hs, hd⟩ := h.exists_axis a
      have := hd i
      rw [← LatticePolygon.tubeCell_congr L hab, ← e, if_pos rfl] at this
      rw [show s = 0 by omega] at hs
      simp at hs
    rcases h.modEq_of_near (a := a) (b := b) fun i => by simp [e'] with hm | hm | hm | hm | hm
    · exact (hm.eq_of_lt_of_lt hb' ha').symm
    · exact absurd hm (two e')
    · exact absurd hm (two e'.symm)
    · exact absurd ((LatticePolygon.tubeCell_congr L hm).symm.trans e'.symm)
        (h.tubeCell_add_two_ne a)
    · exact absurd ((LatticePolygon.tubeCell_congr L hm).symm.trans e') (h.tubeCell_add_two_ne b)
  disjoint hij := absurd (Subsingleton.elim _ _) hij

/-- The box of the proofs about a polygon. -/
def box (L : List (ℤ × ℤ × ℤ)) : Set (Fin 3 → ℤ) :=
  {c | ∀ i, |c i| ≤ 3 * (LatticePolygon.radius L : ℤ) + 2}

/-- The official exterior of the refined polygon in the box, as a complex of the cells that are left
over in the proofs. -/
theorem exterior_refined (L : List (ℤ × ℤ × ℤ)) :
    Published2.LatticeLink.exterior (refined L) (box L) =
      Published2.Kuhn.complex (coord '' LatticePolygon.exteriorCells L) := by
  refine congrArg Published2.Kuhn.complex (Set.ext fun c => ?_)
  obtain ⟨c, rfl⟩ : ∃ d, coord d = c := ⟨_, coord_ofCoord c⟩
  rw [coord_injective.mem_set_image]
  simp [LatticePolygon.exteriorCells, LatticePolygon.mem_boxCells, mem_refined_iff, box]

/-- **The exterior of a lattice polygon in the proofs is the official exterior of the refined
polygon in the box**: the faces of the official complex are the nonempty sets of vertices of the
tetrahedra of the proofs. -/
theorem mem_exterior_iff (L : List (ℤ × ℤ × ℤ)) (s : Finset (Fin 3 → ℤ)) :
    s ∈ Published2.LatticeLink.exterior (refined L) (box L) ↔
      s.Nonempty ∧ ∃ t ∈ (Canon.LatticePolygon.exterior L).tets, s ⊆ t.image coord := by
  rw [exterior_refined]
  exact Kuhn.mem_complex_coord_iff _ s

/-- The tetrahedra of the exterior in the proofs are the faces of dimension three of the official
exterior. -/
theorem mem_tets_exterior_iff (L : List (ℤ × ℤ × ℤ)) (t : Finset GridPoint) :
    t ∈ (Canon.LatticePolygon.exterior L).tets ↔
      t.card = 4 ∧ t.image coord ∈ Published2.LatticeLink.exterior (refined L) (box L) := by
  rw [exterior_refined]
  exact Kuhn.mem_tets_iff _ t

/-- The sides of the square that is the upper face of a unit cube across an axis, by sets of raised
axes. -/
theorem squareRim_axes : ∀ i : Fin 3, (({i}ᶜ : Finset (Fin 3)).biUnion fun j =>
    (({j}ᶜ : Finset (Fin 3)).powerset.filter (i ∈ ·)).image fun S => {S, insert j S}) =
      ({{{i}, {i, i + 1}}, {{i, i + 1}, {i, i + 1, i + 2}}, {{i, i + 1, i + 2}, {i, i + 2}},
        {{i, i + 2}, {i}}} : Finset (Finset (Finset (Fin 3)))) := by
  decide +kernel

/-- The sides of the upper face of a cell across the axis `i`, by the coordinates of their ends. -/
theorem image_squareRim (c : GridPoint) (i : Fin 3) :
    (squareRim c i).image (Finset.image coord) =
      let m := coord c + Pi.single i 1
      let u : Fin 3 → ℤ := Pi.single (i + 1) 1
      let v : Fin 3 → ℤ := Pi.single (i + 2) 1
      {{m, m + u}, {m + u, m + u + v}, {m + u + v, m + v}, {m + v, m}} := by
  have h : squareRim c i = (({i}ᶜ : Finset (Fin 3)).biUnion fun j =>
      (({j}ᶜ : Finset (Fin 3)).powerset.filter (i ∈ ·)).image fun S => {S, insert j S}).image
        (Finset.image (corner c)) := by
    rw [squareRim, Finset.biUnion_image]
    refine Finset.biUnion_congr rfl fun j _ => ?_
    rw [Finset.image_image]
    exact Finset.image_congr fun S _ => by simp [Finset.image_insert]
  have hc : ∀ (S : Finset (Fin 3)) (w : Fin 3 → ℤ), (∀ l, (if l ∈ S then 1 else 0) = w l) →
      coord (corner c S) = coord c + w := fun S w hw => funext fun l => by
    rw [coord_corner, hw, Pi.add_apply]
  rw [h, squareRim_axes]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [hc {i} (Pi.single i 1) (by clear hc h; revert i; decide),
    hc {i, i + 1} (Pi.single i 1 + Pi.single (i + 1) 1) (by clear hc h; revert i; decide),
    hc {i, i + 1, i + 2} (Pi.single i 1 + Pi.single (i + 1) 1 + Pi.single (i + 2) 1)
      (by clear hc h; revert i; decide),
    hc {i, i + 2} (Pi.single i 1 + Pi.single (i + 2) 1) (by clear hc h; revert i; decide)]
  simp only [add_assoc]

/-- A closed walk with four points and the reversed walk have the same edges. -/
theorem sides_reverse {α : Type*} [DecidableEq α] (p q r s : α) :
    ({{p, q}, {q, r}, {r, s}, {s, p}} : Finset (Finset α)) =
      {{p, s}, {s, r}, {r, q}, {q, p}} := by
  rw [Finset.pair_comm p s, Finset.pair_comm s r, Finset.pair_comm r q, Finset.pair_comm q p]
  ext
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- **The meridians agree.**  At the `k`-th step of a lattice polygon, the official meridian of the
refined polygon, at its edge between the two cells on the step, is a closed walk with four points,
and the meridian in the proofs is the set of the four edges of this walk. -/
theorem exists_meridian_eq (h : IsLatticePolygon L) (k : ℕ) :
    ∃ p q r s : Fin 3 → ℤ,
      Published2.LatticeLink.meridian (coord (LatticePolygon.tubeCell L (3 * k + 1)))
        (coord (LatticePolygon.tubeCell L (3 * k + 2))) = ([p, q, r, s] : List _) ∧
      (LatticePolygon.meridian L k).image (Finset.image coord) =
        {{p, q}, {q, r}, {r, s}, {s, p}} := by
  obtain ⟨i, s, hs, hd⟩ := h.exists_direction k
  have ha : ∀ l, coord (LatticePolygon.tubeCell L (3 * k + 2)) l =
      coord (LatticePolygon.tubeCell L (3 * k + 1)) l + if l = i then s else 0 := fun l => by
    rw [LatticePolygon.tubeCell_succ, show (3 * k + 1) / 3 = k by omega, hd]
  have hf : Finset.univ.filter (fun l => coord (LatticePolygon.point L (k + 1)) l ≠
      coord (LatticePolygon.point L k) l) = {i} := by
    ext l
    have h1 := hd l
    rw [LatticePolygon.direction] at h1
    rw [Finset.mem_filter, Finset.mem_singleton, ← sub_ne_zero, h1]
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;> simp
  rw [LatticePolygon.meridian, hf, Finset.singleton_biUnion, image_squareRim]
  generalize LatticePolygon.tubeCell L (3 * k + 1) = c at ha ⊢
  generalize LatticePolygon.tubeCell L (3 * k + 2) = c' at ha ⊢
  have hu : (fun t => |coord c' (t + 2) - coord c (t + 2)|) = (Pi.single (i + 1) 1 : Fin 3 → ℤ) :=
    funext fun t => by
      rw [ha, add_sub_cancel_left, apply_ite abs, hs, abs_zero]
      clear hd ha hf
      revert i t
      decide
  have hv : (fun t => |coord c' (t + 1) - coord c (t + 1)|) = (Pi.single (i + 2) 1 : Fin 3 → ℤ) :=
    funext fun t => by
      rw [ha, add_sub_cancel_left, apply_ite abs, hs, abs_zero]
      clear hd ha hf hu
      revert i t
      decide
  simp only [Published2.LatticeLink.meridian, hu, hv]
  rcases (abs_eq zero_le_one).1 hs with rfl | rfl
  · have hle : ∀ l, coord c l ≤ coord c' l := fun l => by
      rw [ha]
      split_ifs <;> omega
    have hm : coord c ⊔ coord c' = coord c + Pi.single i 1 := by
      rw [sup_eq_right.2 hle]
      exact funext fun l => (ha l).trans (by rw [Pi.add_apply, Pi.single_apply])
    rw [if_pos hle, hm, min_eq_left (le_of_coord_le hle)]
    exact ⟨_, _, _, _, rfl, rfl⟩
  · have hle : ∀ l, coord c' l ≤ coord c l := fun l => by
      rw [ha]
      split_ifs <;> omega
    have hm : coord c ⊔ coord c' = coord c' + Pi.single i 1 := by
      rw [sup_eq_left.2 hle]
      refine funext fun l => ?_
      rw [Pi.add_apply, Pi.single_apply, ha]
      split_ifs <;> omega
    rw [if_neg fun h' => by simpa using (h' i).trans_eq (ha i), hm,
      min_eq_right (le_of_coord_le hle)]
    exact ⟨_, _, _, _, rfl, sides_reverse _ _ _ _⟩

end Published2.Links.LatticePolygon
