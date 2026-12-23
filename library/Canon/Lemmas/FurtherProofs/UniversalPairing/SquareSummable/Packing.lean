/-
The order of the triangles of a circle pattern.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Walls
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Cycle
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Planes

/-!
# The order of the triangles of a circle pattern

In a circle pattern the three vertices of a triangle have mutually tangent discs, orthogonal to that
of the triangle.  Their planes order the three vertices, and triangles on the two sides of an edge
have opposite orders there.  So the triangles make an oriented surface, on which the group acts.

## Main definitions

* `UniversalPairing.CirclePattern.IsPositive κ a b c`: three vertices are a triangle in this order.

## Main results

* `UniversalPairing.CirclePattern.isOrientedSurface`, `UniversalPairing.CirclePattern.isFreeSurface`
* `UniversalPairing.CirclePattern.exists_move`: the pattern moved by an isometry.
-/

noncomputable section

namespace UniversalPairing

open Hyperbolic UpperHalfSpace

namespace CirclePattern

variable {X : Type} [Group X] {F : Type} [MulAction X F] {D : SimpleGraph F} {κ : F → Bool}
  {u v w a b c d : F}

variable (κ) in
/-- Three vertices are those of a triangle, in positive order. -/
def IsPositive (C : CirclePattern X D) (a b c : F) : Prop :=
  ∃ v, κ v = true ∧ D.Adj v a ∧ D.Adj v b ∧ D.Adj v c ∧
    0 < spanDet (C.wall v) (C.wall a) (C.wall b) (C.wall c)

/-- The vertices of a triangle are different. -/
theorem IsPositive.ne {C : CirclePattern X D} (h : C.IsPositive κ a b c) :
    a ≠ b ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨v, -, -, -, -, h⟩ := h
  have h0 : ∀ x y, spanDet (C.wall v) x x y = 0 := fun x y => by
    linarith [spanDet_swap (C.wall v) x x y]
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact h.ne' (h0 _ _)
  · rw [spanDet_rotate, h0] at h
    exact h.false
  · rw [spanDet_rotate, spanDet_rotate, h0] at h
    exact h.false

variable (C : CirclePattern X D)

/-- **The moved pattern.** -/
theorem exists_move {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ orientationPreserving) :
    ∃ C' : CirclePattern X D, (∀ u p, (C'.wall u).value (g p) = (C.wall u).value p) ∧
      ∀ {a b c}, C'.IsPositive κ a b c ↔ C.IsPositive κ a b c := by
  choose wall hwall using fun u => Wall.exists_value_apply_eq g (C.wall u)
  refine ⟨{
    φ := (MulAut.conj g).toMonoidHom.comp C.φ
    orientation := fun x => mul_mem (mul_mem hg (C.orientation x)) (inv_mem hg)
    wall := wall
    value_smul := fun x u p => ?_
    inner_eq_zero := fun h =>
      (Wall.inner_eq_of_value_apply_eq (hwall _) (hwall _)).trans (C.inner_eq_zero h)
    inner_le := fun h h' =>
      (Wall.inner_eq_of_value_apply_eq (hwall _) (hwall _)).trans_le (C.inner_le h h')
    base := g C.base
    value_base_pos := fun u => (hwall u _).symm ▸ C.value_base_pos u }, hwall, fun {a b c} =>
      exists_congr fun v => and_congr_right' <| and_congr_right' <| and_congr_right' <|
        and_congr_right' <| spanDet_pos_iff hg (hwall v) (hwall a) (hwall b) (hwall c)⟩
  have h : (wall (x • u)).value (g (C.φ x (g⁻¹ p))) = (wall u).value p := by
    rw [hwall, C.value_smul, ← hwall]
    exact congrArg _ (g.apply_symm_apply p)
  exact h

/-- The sum of the functions of two planes is positive at the base point. -/
theorem add_pos (u v : F) : 0 < (C.wall u).value C.base + (C.wall v).value C.base :=
  _root_.add_pos (C.value_base_pos u) (C.value_base_pos v)

variable (hT : IsTriangulation X D κ)
include hT

/-- Different vertices of one colour have disjoint planes. -/
theorem inner_le_of_colour (huv : u ≠ v) (h : κ u = κ v) : (C.wall u).inner (C.wall v) ≤ -1 :=
  C.inner_le huv fun hadj => hT.colour_ne _ _ hadj h

omit C in
/-- Neighbours of a vertex have one colour. -/
theorem colour_eq (ha : D.Adj v a) (hb : D.Adj v b) : κ a = κ b := by
  have h1 := hT.colour_ne _ _ ha
  have h2 := hT.colour_ne _ _ hb
  revert h1 h2
  cases κ v <;> cases κ a <;> cases κ b <;> simp

/-- **The discs of a triangle are tangent.** -/
theorem inner_eq (hv : κ v = true) (ha : D.Adj v a) (hb : D.Adj v b) (hab : a ≠ b) :
    (C.wall a).inner (C.wall b) = -1 := by
  obtain ⟨w, ⟨hwv, hwa, hwb⟩, -⟩ := hT.existsUnique_opposite hv ha hb hab
  exact inner_eq_neg_one (C.inner_le_of_colour hT hab (colour_eq hT ha hb))
    (C.inner_le_of_colour hT hwv.symm (colour_eq hT ha.symm hwa.symm)) (C.add_pos v w)
    (C.inner_eq_zero ha) (C.inner_eq_zero hb) (C.inner_eq_zero hwa) (C.inner_eq_zero hwb)

omit C in
/-- A triangle has three vertices. -/
theorem exists_neighbours (hv : κ v = true) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ w, D.Adj v w ↔ w = x ∨ w = y ∨ w = z := by
  obtain ⟨x, y, z, hxy, hxz, hyz, h3⟩ := Set.ncard_eq_three.1 (hT.ncard_neighbours v hv)
  exact ⟨x, y, z, hxy, hxz, hyz, fun w => Set.ext_iff.1 h3 w⟩

omit C in
/-- It has no fourth vertex. -/
theorem eq_of_adj (hv : κ v = true) (ha : D.Adj v a) (hb : D.Adj v b) (hc : D.Adj v c)
    (hd : D.Adj v d) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    d = c := by
  obtain ⟨x, y, z, -, -, -, h3⟩ := exists_neighbours hT hv
  grind

omit C in
/-- The vertices of a triangle. -/
theorem setOf_adj_eq (hv : κ v = true) (ha : D.Adj v a) (hb : D.Adj v b) (hc : D.Adj v c)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : {x | D.Adj v x} = {a, b, c} := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact hne.2.2 (eq_of_adj hT hv ha hb hc hx hab hca hcb hne.1 hne.2.1)
  · rintro (rfl | rfl | rfl) <;> assumption

omit C in
/-- It has a third vertex. -/
theorem exists_adj (hv : κ v = true) (a b : F) : ∃ d, D.Adj v d ∧ d ≠ a ∧ d ≠ b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, h3⟩ := exists_neighbours hT hv
  by_contra! hne
  have hx := hne x ((h3 x).2 (by simp))
  have hy := hne y ((h3 y).2 (by simp))
  have hz := hne z ((h3 z).2 (by simp))
  grind (splitImp := true)

/-- Every triangle has a positive order. -/
theorem exists_isPositive (hv : κ v = true) (ha : D.Adj v a) :
    ∃ b c, D.Adj v b ∧ D.Adj v c ∧ C.IsPositive κ a b c := by
  obtain ⟨b, hb, hba, -⟩ := exists_adj hT hv a a
  obtain ⟨c, hc, hca, hcb⟩ := exists_adj hT hv a b
  rcases (spanDet_ne_zero (C.inner_eq hT hv ha hb hba.symm) (C.inner_eq hT hv hb hc hcb.symm)
    (C.inner_eq hT hv hc ha hca) (C.inner_eq_zero ha) (C.inner_eq_zero hb)
    (C.inner_eq_zero hc)).lt_or_gt with h0 | h0
  · refine ⟨c, b, hc, hb, v, hv, ha, hc, hb, ?_⟩
    rw [spanDet_rotate, spanDet_swap]
    exact neg_pos.2 h0
  · exact ⟨b, c, hb, hc, v, hv, ha, hb, hc, h0⟩

/-- **The triangles make an oriented surface.** -/
theorem isOrientedSurface : IsOrientedSurface (C.IsPositive κ) where
  rotate := fun ⟨v, hv, ha, hb, hc, hpos⟩ => ⟨v, hv, hb, hc, ha, by rwa [spanDet_rotate]⟩
  existsUnique := fun {a b c} hp => by
    obtain ⟨hab, hca, hcb⟩ := hp.ne
    obtain ⟨v, hv, ha, hb, hc, hpos⟩ := hp
    obtain ⟨w, ⟨hwv, hwa, hwb⟩, hw'⟩ := hT.existsUnique_opposite hv ha hb hab
    have hw : κ w = true := (colour_eq hT hwa.symm ha.symm).trans hv
    obtain ⟨d, hd, hda, hdb⟩ := exists_adj hT hw a b
    have hneg : ∀ {x y v}, κ v = true → D.Adj v x → D.Adj v y → x ≠ y →
        (C.wall x).inner (C.wall y) < 0 := fun hv hx hy hxy => by
      rw [C.inner_eq hT hv hx hy hxy]
      norm_num
    refine ⟨d, ⟨w, hw, hwb, hwa, hd, (pos_iff_pos_of_mul_pos ?_).1 hpos⟩, fun d' hp' => ?_⟩
    · exact spanDet_mul_pos (C.inner_eq hT hv ha hb hab) (hneg hv ha hc hca.symm)
        (hneg hv hb hc hcb.symm) (hneg hw hwa hd hda.symm) (hneg hw hwb hd hdb.symm)
        (C.inner_eq_zero ha) (C.inner_eq_zero hb) (C.inner_eq_zero hwa) (C.inner_eq_zero hwb)
        ((C.inner_le_of_colour hT hwv.symm (hv.trans hw.symm)).trans_lt (by norm_num))
    · obtain ⟨-, hdb', hda'⟩ := hp'.ne
      obtain ⟨v', hv', hb', ha', hd', hpos'⟩ := hp'
      obtain rfl | hne := eq_or_ne v' v
      · obtain rfl := eq_of_adj hT hv' ha hb hc hd' hab hca hcb hda' hdb'
        rw [spanDet_swap] at hpos'
        linarith
      · obtain rfl := hw' v' ⟨hne, ha', hb'⟩
        exact eq_of_adj hT hw hwa hwb hd hd' hab hda hdb hda' hdb'

/-- **The triangles of a union of components make a free surface.** -/
theorem isFreeSurface {S : Set F} {L : Subgroup X}
    (hS : ∀ {v a b}, κ v = true → D.Adj v a → D.Adj v b → a ∈ S → b ∈ S)
    (hL : ∀ (g : X) {s}, s ∈ S → (g • s ∈ S ↔ g ∈ L)) :
    IsFreeSurface (C.IsPositive κ) S L where
  toIsOrientedSurface := C.isOrientedSurface hT
  smul := fun g a b c ⟨v, hv, ha, hb, hc, hpos⟩ =>
    ⟨g • v, (hT.colour_smul g v).trans hv, hT.invariant g ha, hT.invariant g hb,
      hT.invariant g hc, (spanDet_pos_iff (C.orientation g) (C.value_smul g v) (C.value_smul g a)
        (C.value_smul g b) (C.value_smul g c)).2 hpos⟩
  free := hT.eq_one_of_smul_eq
  finite := by
    obtain ⟨E, hE, hE'⟩ := hT.finite
    refine ⟨⋃ v ∈ E ∩ {v | κ v = true}, {a | D.Adj v a} ×ˢ {a | D.Adj v a} ×ˢ {a | D.Adj v a},
      (hE.inter_of_left _).biUnion fun v hv => ?_, fun a b c ⟨v, hv, ha, hb, hc, _⟩ => ?_⟩
    · have : {a | D.Adj v a}.Finite :=
        Set.finite_of_ncard_ne_zero (by rw [hT.ncard_neighbours v hv.2]; norm_num)
      exact this.prod (this.prod this)
    · obtain ⟨g, hg⟩ := hE' v
      exact ⟨g, Set.mem_biUnion ⟨hg, (hT.colour_smul g v).trans hv⟩
        ⟨hT.invariant g ha, hT.invariant g hb, hT.invariant g hc⟩⟩
  mem_of_mem := fun ⟨_, hv, ha, hb, _, _⟩ haS => hS hv ha hb haS
  smul_mem_iff := fun g _ hs => hL g hs

end CirclePattern

end UniversalPairing
