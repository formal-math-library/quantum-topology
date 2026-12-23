/-
Sets of vertices that run together on a line of configurations.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Basic

/-!
# Collapses on a plane of feet

A map `r` sends vertices to representatives, legs to legs on the same line.  The configurations at
which each vertex is at the point of its representative lose one dimension for each coordinate of
a moved vertex.  The outer half-edges of a set of vertices at one point outnumber the coordinates of
a representative by the excess of these dimensions over the slopes of the inner edges.  A set with
an inner edge and no excess is rigid: then every end term vanishes.

## Main definitions

* `Jacobi.Strands.IsRepresentative`, `Jacobi.Strands.movedSlots`, `Jacobi.Strands.offset`
* `Jacobi.Strands.innerSlots`, `Jacobi.Strands.outerSlots`, `Jacobi.Strands.pointCost`
* `Jacobi.Strands.IsRigid`

## Main results

* `Jacobi.Strands.volume_coincident`
* `Jacobi.Strands.planeDiff_eq_zero_of_isRigid`, `Jacobi.Strands.endTerm_eq_zero_of_isRigid`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Module
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ}

/-- The coordinate of a half-edge at its vertex. -/
def slotIndex : HalfEdge (Fin t) (Fin s) → Fin 3 := Sum.elim (fun a => a.2) fun _ => 2

/-- A map of the vertices to representatives, legs to legs on the same line. -/
structure IsRepresentative (col : Fin s → Fin n) (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s) : Prop where
  idem : ∀ a, r (r a) = r a
  leg : ∀ l, ∃ l', r (Sum.inr l) = Sum.inr l' ∧ col l = col l'

/-- The coordinates of the moved vertices. -/
def movedSlots (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => r (vertexOf h) ≠ vertexOf h

theorem mem_movedSlots {r : Fin t ⊕ Fin s → Fin t ⊕ Fin s} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ movedSlots r ↔ r (vertexOf h) ≠ vertexOf h := by
  rw [movedSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

variable (p v w : Feet n) (col : Fin s → Fin n) (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s)

/-- The offsets of the moved vertices from their representatives. -/
def offset : PlaneCoord t s →ᵃ[ℝ] (movedSlots r → ℝ) :=
  AffineMap.pi fun h => planePoint p v w col (vertexOf h.1) (slotIndex h.1) -
    planePoint p v w col (r (vertexOf h.1)) (slotIndex h.1)

theorem offset_apply (x : PlaneCoord t s) (h : movedSlots r) :
    offset p v w col r x h = planePoint p v w col (vertexOf h.1) (slotIndex h.1) x -
      planePoint p v w col (r (vertexOf h.1)) (slotIndex h.1) x := rfl

theorem offset_linear_apply (x : PlaneCoord t s) (h : movedSlots r) :
    (offset p v w col r).linear x h =
      (planePoint p v w col (vertexOf h.1) (slotIndex h.1)).linear x -
        (planePoint p v w col (r (vertexOf h.1)) (slotIndex h.1)).linear x := rfl

/-- The coordinates of the moved vertices as a configuration. -/
def movedPart : (movedSlots r → ℝ) →ₗ[ℝ] PlaneCoord t s where
  toFun y := Sum.elim (fun h => if hh : h ∈ movedSlots r then y ⟨h, hh⟩ else 0) 0
  map_add' y z := by
    funext i
    rcases i with h | i <;> simp
    split_ifs <;> simp
  map_smul' a y := by
    funext i
    rcases i with h | i <;> simp

theorem linear_planePoint_slot (x : PlaneCoord t s) (h : HalfEdge (Fin t) (Fin s)) :
    (planePoint p v w col (vertexOf h) (slotIndex h)).linear x = x (Sum.inl h) := by
  rcases h with ⟨a, i⟩ | l
  · rfl
  · rfl

variable {r} (hr : IsRepresentative col r)
include hr

theorem linear_planePoint_movedPart (a : Fin t ⊕ Fin s) (i : Fin 3) (y : movedSlots r → ℝ) :
    (planePoint p v w col (r a) i).linear (movedPart r y) = 0 := by
  rcases hra : r a with b | l
  · have hb : (Sum.inl (b, i) : HalfEdge (Fin t) (Fin s)) ∉ movedSlots r := fun hm =>
      (Finset.mem_filter.1 hm).2 (show r (Sum.inl b) = Sum.inl b by rw [← hra, hr.idem])
    change movedPart r y (Sum.inl (Sum.inl (b, i))) = 0
    simp [movedPart, hb]
  · have hl : (Sum.inr l : HalfEdge (Fin t) (Fin s)) ∉ movedSlots r := fun hm =>
      (Finset.mem_filter.1 hm).2 (show r (Sum.inr l) = Sum.inr l by rw [← hra, hr.idem])
    fin_cases i <;>
      simp [planePoint, footMap, planeCoordinate, movedPart, hl]

theorem linear_offset_movedPart (y : movedSlots r → ℝ) :
    (offset p v w col r).linear (movedPart r y) = y := by
  funext h
  rw [offset_linear_apply, linear_planePoint_movedPart p v w col hr, sub_zero,
    linear_planePoint_slot]
  simp [movedPart]

/-- Where the offsets vanish every vertex is at the point of its representative. -/
theorem planePoint_eq_of_offset {x : PlaneCoord t s} (h : offset p v w col r x = 0)
    (a : Fin t ⊕ Fin s) (i : Fin 3) :
    planePoint p v w col a i x = planePoint p v w col (r a) i x := by
  by_cases ha : r a = a
  · rw [ha]
  rcases a with b | l
  · have hm : (Sum.inl (b, i) : HalfEdge (Fin t) (Fin s)) ∈ movedSlots r :=
      mem_movedSlots.2 ha
    have := congrFun h ⟨_, hm⟩
    rwa [offset_apply, Pi.zero_apply, sub_eq_zero] at this
  · obtain ⟨l', hl', hc⟩ := hr.leg l
    rw [hl']
    have hm : (Sum.inr l : HalfEdge (Fin t) (Fin s)) ∈ movedSlots r :=
      mem_movedSlots.2 ha
    have e2 := congrFun h ⟨_, hm⟩
    rw [offset_apply, Pi.zero_apply, sub_eq_zero] at e2
    simp only [vertexOf, slotIndex, Sum.elim_inr, hl'] at e2
    fin_cases i
    · simp [planePoint, footMap, hc]
    · simp [planePoint, footMap, hc]
    · exact e2

/-- The same for the linear parts. -/
theorem linear_planePoint_eq_of_offset {x : PlaneCoord t s}
    (h : (offset p v w col r).linear x = 0) (a : Fin t ⊕ Fin s) (i : Fin 3) :
    (planePoint p v w col a i).linear x = (planePoint p v w col (r a) i).linear x := by
  by_cases ha : r a = a
  · rw [ha]
  rcases a with b | l
  · have hm : (Sum.inl (b, i) : HalfEdge (Fin t) (Fin s)) ∈ movedSlots r :=
      mem_movedSlots.2 ha
    have := congrFun h ⟨_, hm⟩
    rwa [offset_linear_apply, Pi.zero_apply, sub_eq_zero] at this
  · obtain ⟨l', hl', hc⟩ := hr.leg l
    rw [hl']
    have hm : (Sum.inr l : HalfEdge (Fin t) (Fin s)) ∈ movedSlots r :=
      mem_movedSlots.2 ha
    have e2 := congrFun h ⟨_, hm⟩
    rw [offset_linear_apply, Pi.zero_apply, sub_eq_zero] at e2
    simp only [vertexOf, slotIndex, Sum.elim_inr, hl'] at e2
    fin_cases i
    · simp [planePoint, footMap, hc]
    · simp [planePoint, footMap, hc]
    · exact e2

/-- The directions of the collapsed configurations lose one dimension for each moved coordinate. -/
theorem finrank_offset_ker :
    finrank ℝ (LinearMap.ker (offset p v w col r).linear) + (movedSlots r).card =
      Fintype.card (LineIndex (HalfEdge (Fin t) (Fin s))) := by
  have := LinearMap.finrank_range_add_finrank_ker (offset p v w col r).linear
  rw [LinearMap.range_eq_top.2 fun y => ⟨_, linear_offset_movedPart p v w col hr y⟩, finrank_top,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  omega

omit hr
variable (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- The inner half-edges of a set of vertices: both ends of their edge in the set. -/
def innerSlots (S : Finset (Fin t ⊕ Fin s)) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => vertexOf h ∈ S ∧ vertexOf (D.pair h) ∈ S

/-- The outer half-edges of a set of vertices: only their own end in the set. -/
def outerSlots (S : Finset (Fin t ⊕ Fin s)) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => vertexOf h ∈ S ∧ vertexOf (D.pair h) ∉ S

/-- The number of free coordinates of the point of a set. -/
def pointCost (S : Finset (Fin t ⊕ Fin s)) : ℕ := if ∃ l, Sum.inr l ∈ S then 1 else 3

/-- A set with an inner edge whose collapse costs no more dimensions than it has slopes. -/
def IsRigid (S : Finset (Fin t ⊕ Fin s)) : Prop :=
  (∀ l l', Sum.inr l ∈ S → Sum.inr l' ∈ S → col l = col l') ∧ (innerSlots D S).Nonempty ∧
    (outerSlots D S).card ≤ pointCost S

/-- The map sending a set to one of its points. -/
def setRepresentative (S : Finset (Fin t ⊕ Fin s)) (a b : Fin t ⊕ Fin s) : Fin t ⊕ Fin s :=
  if b ∈ S then a else b

/-- An anchor of a set, a leg if there is one. -/
theorem exists_anchor {S : Finset (Fin t ⊕ Fin s)} (hS : S.Nonempty)
    (hcol : ∀ l l', Sum.inr l ∈ S → Sum.inr l' ∈ S → col l = col l') :
    ∃ a ∈ S, IsRepresentative col (setRepresentative S a) ∧
      (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h = a).card = pointCost S := by
  obtain ⟨a, ha, hleg⟩ : ∃ a ∈ S, ∀ l, Sum.inr l ∈ S → ∃ l', a = Sum.inr l' := by
    by_cases hl : ∃ l, Sum.inr l ∈ S
    · obtain ⟨l, hl⟩ := hl
      exact ⟨_, hl, fun _ _ => ⟨l, rfl⟩⟩
    · obtain ⟨a, ha⟩ := hS
      exact ⟨a, ha, fun l h => absurd ⟨l, h⟩ hl⟩
  refine ⟨a, ha, ⟨fun b => ?_, fun l => ?_⟩, ?_⟩
  · by_cases hb : b ∈ S <;> simp [setRepresentative, hb, ha]
  · by_cases hl : Sum.inr l ∈ S
    · obtain ⟨l', rfl⟩ := hleg l hl
      exact ⟨l', by simp [setRepresentative, hl], hcol l l' hl ha⟩
    · exact ⟨l, by simp [setRepresentative, hl], rfl⟩
  · rcases a with a | l
    · have : ¬∃ l, Sum.inr l ∈ S := fun ⟨l, hl⟩ => by obtain ⟨l', e⟩ := hleg l hl; simp at e
      have e : (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h = Sum.inl a) =
          Finset.univ.image fun i : Fin 3 => Sum.inl (a, i) := by
        ext h
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_image]
        rcases h with ⟨b, i⟩ | l
        · exact ⟨fun e => ⟨i, Finset.mem_univ _, by rw [Sum.inl_injective e]⟩,
            fun ⟨j, _, e⟩ => congrArg Sum.inl (Prod.ext_iff.1 (Sum.inl_injective e)).1.symm⟩
        · exact ⟨fun e => absurd e Sum.inr_ne_inl, fun ⟨j, _, e⟩ => absurd e Sum.inl_ne_inr⟩
      rw [pointCost, if_neg this, e, Finset.card_image_of_injective _ fun i j h => by simpa using h,
        Finset.card_fin]
    · have e : (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h = Sum.inr l) =
          {Sum.inr l} := by
        ext h
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), Finset.mem_singleton]
        rcases h with ⟨b, i⟩ | l'
        · exact ⟨fun e => absurd e Sum.inl_ne_inr, fun e => absurd e Sum.inl_ne_inr⟩
        · exact ⟨fun e => congrArg Sum.inr (Sum.inr_injective e),
            fun e => congrArg Sum.inr (Sum.inr_injective e)⟩
      rw [pointCost, if_pos ⟨l, ha⟩, e, Finset.card_singleton]

/-- The moved coordinates of the collapse of a set. -/
theorem card_movedSlots_setRepresentative {S : Finset (Fin t ⊕ Fin s)} {a : Fin t ⊕ Fin s}
    (ha : a ∈ S) :
    (movedSlots (setRepresentative S a)).card +
        (Finset.univ.filter fun h : HalfEdge (Fin t) (Fin s) => vertexOf h = a).card =
      (innerSlots D S).card + (outerSlots D S).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext h
    simp only [movedSlots, innerSlots, outerSlots, setRepresentative, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hh : vertexOf h ∈ S
    · by_cases e : vertexOf h = a <;> simp [hh, e, Ne.symm] <;> tauto
    · simp [hh]
      rintro rfl
      exact hh ha
  · simp only [innerSlots, outerSlots, Finset.disjoint_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro h h1 h2
    exact mem_movedSlots.1 h1 (by
      rw [(Finset.mem_filter.1 h2).2, setRepresentative, if_pos ha])

/-- An edge between vertices with one representative is collapsed with them. -/
theorem planeDiff_eq_zero_of_offset (hr : IsRepresentative col r)
    {h : HalfEdge (Fin t) (Fin s)} (hh : r (vertexOf h) = r (vertexOf (D.pair h))) (i : Fin 3) :
    (∀ x, offset p v w col r x = 0 → planeDiff p v w col D h i x = 0) ∧
      ∀ x, (offset p v w col r).linear x = 0 → (planeDiff p v w col D h i).linear x = 0 :=
  ⟨fun x hx => by
    simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply]
    rw [planePoint_eq_of_offset p v w col hr hx, planePoint_eq_of_offset p v w col hr hx (vertexOf h),
      hh, sub_self],
  fun x hx => by
    simp only [planeDiff, AffineMap.sub_linear, LinearMap.sub_apply]
    rw [linear_planePoint_eq_of_offset p v w col hr hx,
      linear_planePoint_eq_of_offset p v w col hr hx (vertexOf h), hh, sub_self]⟩

/-- The equations of edges between vertices with one representative vanish on the collapse. -/
theorem planeSystem_eq_zero_of_offset (hr : IsRepresentative col r) (T : Finset (HalfEdge (Fin t) (Fin s)))
    {h : HalfEdge (Fin t) (Fin s)} (hh : r (vertexOf h) = r (vertexOf (D.pair h))) :
    (∀ x, offset p v w col r x = 0 →
      (planeSystem p v w col D T).num h x = 0 ∧ (planeSystem p v w col D T).den h x = 0) ∧
    ∀ x, (offset p v w col r).linear x = 0 →
      ((planeSystem p v w col D T).num h).linear x = 0 ∧
        ((planeSystem p v w col D T).den h).linear x = 0 := by
  have ht : r (vertexOf (tailIn D T h)) = r (vertexOf (D.pair (tailIn D T h))) := by
    rw [tailIn]
    split_ifs
    · exact hh
    · rw [D.pair_pair]; exact hh.symm
  simp only [planeSystem_num, planeSystem_den]
  exact ⟨fun x hx => ⟨(planeDiff_eq_zero_of_offset p v w col D hr ht _).1 x hx,
      (planeDiff_eq_zero_of_offset p v w col D hr ht _).1 x hx⟩,
    fun x hx => ⟨(planeDiff_eq_zero_of_offset p v w col D hr ht _).2 x hx,
      (planeDiff_eq_zero_of_offset p v w col D hr ht _).2 x hx⟩⟩

/-- The collapsed configurations of height zero. -/
def collapsedSpace (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s) (T : Finset (HalfEdge (Fin t) (Fin s))) :
    AffineSubspace ℝ (PlaneCoord t s) :=
  (AffineSubspace.mk' (0 : (movedSlots r → ℝ) × ℝ) ⊥).comap
    ((offset p v w col r).prod (planeSystem p v w col D T).norm)

/-- **Configurations with too many coincidences have slopes in a null set.** -/
theorem volume_coincident (hs : 0 < s) (hr : IsRepresentative col r)
    (Z : Finset (HalfEdge (Fin t) (Fin s))) (hcard : Z.card + 2 ≤ (movedSlots r).card) :
    volume {u : HalfEdge (Fin t) (Fin s) → ℝ | ∃ x, (planeSystem p v w col D T).OnLine u x ∧
      offset p v w col r x = 0 ∧ ∀ h ∉ Z, (planeSystem p v w col D T).den h x ≠ 0} = 0 := by
  set f := (offset p v w col r).prod (planeSystem p v w col D T).norm with hf
  set τ : PlaneCoord t s := Sum.elim (fun h => if slotIndex h = 2 then 1 else 0) 0 with hτ
  have hτp : ∀ a (i : Fin 3), (planePoint p v w col a i).linear τ = if i = 2 then 1 else 0 := by
    rintro (a | l) i <;> fin_cases i <;>
      simp [planePoint, footMap, planeCoordinate, hτ, slotIndex]
  have hτn : (planeSystem p v w col D T).norm.linear τ = 1 := by
    simp [planeSystem, hτ, slotIndex, show (s : ℝ) ≠ 0 by positivity]
  have hτo : (offset p v w col r).linear τ = 0 := by
    funext h
    rw [offset_linear_apply, hτp, hτp, sub_self]
    rfl
  have hsurj : Function.Surjective f.linear := fun y => by
    refine ⟨movedPart r y.1 + (y.2 - (planeSystem p v w col D T).norm.linear (movedPart r y.1)) • τ,
      ?_⟩
    simp [hf, AffineMap.prod_linear, hτo, hτn, linear_offset_movedPart p v w col hr]
  have hdim := LinearMap.finrank_range_add_finrank_ker f.linear
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_prod, finrank_fintype_fun_eq_card,
    finrank_self, finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin]
    at hdim
  have hdir : (collapsedSpace p v w col D r T).direction ≤ LinearMap.ker f.linear := by
    rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [collapsedSpace, AffineSubspace.coe_comap, mem_preimage, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot] at hx hy ⊢
    rw [LinearMap.mem_ker, ← vsub_eq_sub, AffineMap.linearMap_vsub, hf, hx, hy, vsub_self]
  refine measure_mono_null (fun u hu => ?_)
    ((planeSystem p v w col D T).volume_collapsed Z (collapsedSpace p v w col D r T)
      (lt_of_le_of_lt (Nat.add_le_add_right (Submodule.finrank_mono hdir) _) (by omega)))
  obtain ⟨x, hx, ho, hden⟩ := hu
  refine ⟨x, ?_, fun h hh => ⟨hden h hh, hx.1 h⟩⟩
  simp [collapsedSpace, AffineSubspace.mem_mk', ho, hx.2]

variable (Φ : (LegPair col → SignType) → ℝ) (ψ : PlaneCoord t s → ℝ)

/-- **The edges in a rigid set are level along a line.** -/
theorem planeDiff_eq_zero_of_isRigid {S : Finset (Fin t ⊕ Fin s)} (hS : IsRigid col D S)
    {h₀ : HalfEdge (Fin t) (Fin s)} (hh₀ : h₀ ∈ innerSlots D S)
    {cc : PlaneCoord t s →ᵃ[ℝ] ℝ} {u : HalfEdge (Fin t) (Fin s) → ℝ}
    (hdet : ((planeSystem p v w col D T).borderedMatrix cc u).det ≠ 0) {x : PlaneCoord t s}
    (hx : (planeSystem p v w col D T).OnLine u x) : planeDiff p v w col D h₀ 2 x = 0 := by
  obtain ⟨hcol, -, hle⟩ := hS
  have hh₀' := (Finset.mem_filter.1 hh₀).2
  obtain ⟨a, ha, hr, hcost⟩ := exists_anchor col ⟨_, hh₀'.1⟩ hcol
  set r := setRepresentative S a
  set Z := innerSlots D S
  set L := planeSystem p v w col D T with hL
  have hcard := card_movedSlots_setRepresentative D ha
  have hV : ∀ h ∈ Z, r (vertexOf h) = r (vertexOf (D.pair h)) := fun h hh => by
    have := (Finset.mem_filter.1 hh).2
    simp [r, setRepresentative, this.1, this.2]
  set Z' : Finset (LineIndex (HalfEdge (Fin t) (Fin s))) := Z.map ⟨Sum.inl, Sum.inl_injective⟩
  set V := LinearMap.ker (offset p v w col r).linear
  have hV' : ∀ y ∈ V, ∀ h ∈ Z',
      ((L.bordered cc).num h).linear y = 0 ∧ ((L.bordered cc).den h).linear y = 0 := by
    intro y hy h hh
    obtain ⟨h, hhZ, rfl⟩ := Finset.mem_map.1 hh
    exact (planeSystem_eq_zero_of_offset p v w col D hr T (hV h hhZ)).2 y hy
  have hb := (L.bordered cc).finrank_add_card_le Z' hdet V hV'
  have hk := finrank_offset_ker p v w col hr
  rw [Finset.card_map] at hb
  have hdim : finrank ℝ V + Z'.card = Fintype.card (LineIndex (HalfEdge (Fin t) (Fin s))) := by
    rw [Finset.card_map]
    have e1 : r = setRepresentative S a := rfl
    have e2 : finrank ℝ V = finrank ℝ (LinearMap.ker (offset p v w col r).linear) := rfl
    have e3 : Z.card = (innerSlots D S).card := rfl
    rw [← e1] at hcard
    change finrank ℝ V + Z.card = _
    omega
  have hrows : ∀ y : PlaneCoord t s, (∀ h ∈ Z, (L.num h).linear y = u h * (L.den h).linear y) →
      (offset p v w col r).linear y = 0 := fun y hy =>
    (L.bordered cc).mem_of_collapsed_rows Z' (u := LineSystem.extendSlopes u) hdet V hV' hdim
      fun h hh => by
        obtain ⟨h, hhZ, rfl⟩ := Finset.mem_map.1 hh
        exact hy h hhZ
  set y := movedPart r (offset p v w col r x)
  have hx0 : offset p v w col r (x - y) = 0 := by
    have := (offset p v w col r).linearMap_vsub (x - y) x
    rw [vsub_eq_sub, vsub_eq_sub, sub_sub_cancel_left, map_neg,
      linear_offset_movedPart p v w col hr] at this
    exact sub_eq_neg_self.1 this.symm
  have hy : y = 0 := by
    have : offset p v w col r x = 0 := by
      rw [← linear_offset_movedPart p v w col hr (offset p v w col r x)]
      refine hrows y fun h hh => ?_
      obtain ⟨e1, e2⟩ := (planeSystem_eq_zero_of_offset p v w col D hr T (hV h hh)).1 _ hx0
      have f1 := (L.num h).linearMap_vsub x (x - y)
      have f2 := (L.den h).linearMap_vsub x (x - y)
      rw [vsub_eq_sub, sub_sub_cancel, vsub_eq_sub, hL, e1, sub_zero] at f1
      rw [vsub_eq_sub, sub_sub_cancel, vsub_eq_sub, hL, e2, sub_zero] at f2
      rw [f1, f2]
      exact hx.1 h
    rw [show y = movedPart r (offset p v w col r x) from rfl, this, map_zero]
  rw [hy, sub_zero] at hx0
  exact (planeDiff_eq_zero_of_offset p v w col D hr (hV _ hh₀) 2).1 x hx0

/-- **A rigid set kills all end terms.** -/
theorem endTerm_eq_zero_of_isRigid {S : Finset (Fin t ⊕ Fin s)}
    (hS : IsRigid col D S) (c : Constraint t col) (u : HalfEdge (Fin t) (Fin s) → ℝ) :
    endTerm p v w col D T Φ ψ c u = 0 := by
  obtain ⟨h₀, hh₀⟩ := hS.2.1
  rw [endTerm]
  split_ifs with hc
  · rfl
  set L := planeSystem p v w col D T
  have hdet : (L.borderedMatrix (planeConstraint p v w col D c) u).det ≠ 0 := by
    rwa [← L.linear_direction]
  have hline := (LineSystem.onLine_crossing hdet).1
  have hzero : ∀ sg, orientedWeight col T Φ (sideSigns (crossingValue p v w col D T c u)
      (constraintRate p v w col D T u) sg) = 0 := fun sg => by
    refine if_pos ⟨Sum.inl h₀, ?_⟩
    have ev : crossingValue p v w col D T c u (Sum.inl h₀) = 0 :=
      planeDiff_eq_zero_of_isRigid p v w col D hS hh₀ hdet hline
    have er : constraintRate p v w col D T u (Sum.inl h₀) = 0 := by
      have := planeDiff_eq_zero_of_isRigid p v w col D hS hh₀ hdet (hline.add_smul 1)
      rw [SlopeSystem.affine_add_smul, one_mul] at this
      exact (add_eq_left (a := crossingValue p v w col D T c u (Sum.inl h₀))).1 (this.trans ev.symm)
    simp [sideSigns, ev, er]
  simp [jump, hzero]

end Jacobi.Strands

end
