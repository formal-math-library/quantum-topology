/-
The edge maps of the odd cube: independence of the preimage and composites of two edges.
-/
import Canon.Khovanov.Odd.EdgeMap
import Canon.Lemmas.ExteriorAlgebra.MapCongr
import Canon.Lemmas.Khovanov.LadybugPlanar
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-!
# Composites of the edge maps of odd Khovanov homology

Every edge map is the map induced by sending each circle to the circle through one of its darts,
preceded, when the edge splits, by the product with the difference of the two new circles.  Behind
such a product it does not matter to which of the two new circles the split one is sent.  Hence
the composite of two edges is the map induced from the first state to the last, multiplied by
the differences that belong to the edges that split.

* `OddKhovanov.edgeMap_collapseHom`: the value of a split map does not depend on the preimage.
* `OddKhovanov.edgeMap_comp_merge_merge`, `edgeMap_comp_merge_split`, `edgeMap_comp_split_merge`,
  `edgeMap_comp_split_split`: the four kinds of composites.
-/

namespace OddKhovanov

open Diagram Function KhovanovB.CubeCommutes

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- A circle through a dart is carried to the circle through that dart, if circles of the first
state lie inside circles of the second. -/
theorem circleTransfer_dartCircle {s t : D.State}
    (h : ∀ x y, D.dartCircle s x = D.dartCircle s y → D.dartCircle t x = D.dartCircle t y)
    (d : D.Dart) : circleTransfer D s t (D.dartCircle s d) = D.dartCircle t d :=
  h _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).2
    (Setoid.symm' _ (D.circleSetoid_circleRoot s d)))

/-- The recorded dart of a circle lies on it. -/
theorem dartCircle_val {s : D.State} (d : {d : D.Dart // D.IsFirstOnCircle s d}) :
    D.dartCircle s d.1 = Sum.inl d := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s (Sum.inl d) with ⟨d', e⟩ | ⟨l, e⟩
  · obtain rfl : d = ⟨D.circleRoot s d', D.isFirstOnCircle_circleRoot s d'⟩ := Sum.inl.inj e
    exact congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s _).2
      (D.isFirstOnCircle_circleRoot s d')))
  · exact absurd e Sum.inl_ne_inr

/-- The difference of the two circles at the turned arrow of `c` in the state `t`. -/
noncomputable def arrowDiff (R : Type u) [CommRing R] (a : Arrows D) (t : D.State)
    (c : D.Crossing) : D.Circle t →₀ R :=
  Finsupp.single (D.dartCircle t (a.turnedTail c)) 1 -
    Finsupp.single (D.dartCircle t (a.turnedHead c)) 1

/-- The difference of a split, as the vector of the difference of its two circles. -/
theorem splitDifference_eq (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false) :
    splitDifference R a ⟨(s, c), hc⟩ =
      ExteriorAlgebra.ι R (arrowDiff R a (Function.update s c true) c) := by
  rw [arrowDiff, map_sub]
  rfl

section Strands

variable (a : Arrows D) {c : D.Crossing}

/-- The two strands at the turned arrow are strands at opposite darts. -/
theorem turned_pair (c : D.Crossing) :
    ∃ i : ZMod 4, (a.turnedTail c = (c, i) ∧ a.turnedHead c = (c, i + 2)) := by
  unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot
  cases a c
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨3, rfl, rfl⟩

/-- The circles of the turned arrow differ exactly when the circles through `0` and `2` do. -/
theorem turnedTail_eq_turnedHead_iff (t : D.State) :
    D.dartCircle t (a.turnedTail c) = D.dartCircle t (a.turnedHead c) ↔
      D.dartCircle t (c, 0) = D.dartCircle t (c, 2) := by
  obtain ⟨i, e, e'⟩ := turned_pair a c
  rw [e, e', D.dartCircle_opp_iff_zero]

/-- Circles before and after a merge. -/
theorem dartCircle_of_merge {s : D.State} (hc : s c = false)
    (h : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) {x y : D.Dart}
    (hxy : D.dartCircle s x = D.dartCircle s y) :
    D.dartCircle (update s c true) x = D.dartCircle (update s c true) y :=
  Refines.of_fine_eq ((D.isPlanar.mergeOrSplit_dart s c hc 0).merge h)
    (u := D.edgeOf x) (v := D.edgeOf y) hxy

/-- Circles after and before a split. -/
theorem dartCircle_of_split {s : D.State} (hc : s c = false)
    (h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) {x y : D.Dart}
    (hxy : D.dartCircle (update s c true) x = D.dartCircle (update s c true) y) :
    D.dartCircle s x = D.dartCircle s y :=
  Refines.of_fine_eq ((D.isPlanar.mergeOrSplit_dart s c hc 0).split h)
    (u := D.edgeOf x) (v := D.edgeOf y) hxy

/-- Behind the difference of the two circles of a split, two darts of one circle before the
split may be exchanged. -/
theorem arrowDiff_mul_single_sub {s : D.State} (hc : s c = false)
    (h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) {x y : D.Dart}
    (hxy : D.dartCircle s x = D.dartCircle s y) :
    ExteriorAlgebra.ι R (arrowDiff R a (update s c true) c) *
      ExteriorAlgebra.ι R (Finsupp.single (D.dartCircle (update s c true) x) (1 : R) -
        Finsupp.single (D.dartCircle (update s c true) y) 1) = 0 := by
  obtain ⟨i, e, e'⟩ := turned_pair a c
  set t := update s c true with ht
  have R0 : Refines (D.circleOf t) (D.circleOf s) (D.edgeOf (c, i)) (D.edgeOf (c, i + 2)) :=
    (D.isPlanar.mergeOrSplit_dart s c hc i).split ((D.dartCircle_opp_iff_zero s c i).2 h)
  have hd : arrowDiff R a t c = Finsupp.single (D.dartCircle t (c, i)) 1 -
      Finsupp.single (D.dartCircle t (c, i + 2)) 1 := by
    rw [arrowDiff, e, e']
  rcases (R0.2.2 (D.edgeOf x) (D.edgeOf y)).1 hxy with hh | ⟨hx, hy⟩
  · simp only [D.circleOf_edgeOf] at hh
    rw [hh, sub_self, map_zero, mul_zero]
  · simp only [D.circleOf_edgeOf] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
    · rw [sub_self, map_zero, mul_zero]
    · rw [← hd, ExteriorAlgebra.ι_sq_zero]
    · rw [← neg_sub, ← hd, map_neg, mul_neg, ExteriorAlgebra.ι_sq_zero, neg_zero]
    · rw [sub_self, map_zero, mul_zero]

end Strands

/-- The generator of a circle, carried to another state. -/
theorem transferHom_ι_single (s t : D.State) (C : D.Circle s) (r : R) :
    transferHom R D s t (ExteriorAlgebra.ι R (Finsupp.single C r)) =
      ExteriorAlgebra.ι R (Finsupp.single (circleTransfer D s t C) r) := by
  rw [transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The transfer of a state to itself is the identity. -/
theorem transferHom_self (s : D.State) : transferHom R D s s = AlgHom.id R _ := by
  have e : (circleTransfer D s s : D.Circle s → D.Circle s) = id := by
    funext C
    rcases C with d | l
    · exact dartCircle_val d
    · rfl
  rw [transferHom, e, show Finsupp.lmapDomain R R (id : D.Circle s → D.Circle s) = LinearMap.id
    from Finsupp.lmapDomain_id R R, ExteriorAlgebra.map_id]

/-- Two transfers in a row are one, if circles of the middle state lie inside circles of the
last. -/
theorem transferHom_transferHom {s u t : D.State}
    (h : ∀ x y, D.dartCircle u x = D.dartCircle u y → D.dartCircle t x = D.dartCircle t y)
    (ω : CircleExterior R D s) :
    transferHom R D u t (transferHom R D s u ω) = transferHom R D s t ω := by
  have e : (circleTransfer D u t ∘ circleTransfer D s u : D.Circle s → D.Circle t) =
      circleTransfer D s t := by
    funext C
    rcases C with d | l
    · exact circleTransfer_dartCircle h d.1
    · rfl
  unfold transferHom
  rw [← e, Finsupp.lmapDomain_comp, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

section Split

variable {a : Arrows D} {c : D.Crossing} {s : D.State} (hc : s c = false)
  (hs : D.dartCircle s (c, 0) = D.dartCircle s (c, 2))

include hc hs in
/-- The back and forth transfer along a split does nothing behind a multiple of the difference. -/
theorem mul_transfer_eq_of_split {P : CircleExterior R D (update s c true)} {σ : R}
    (hσ : ∀ w, P * ExteriorAlgebra.ι R w = σ • (ExteriorAlgebra.ι R w * P))
    (hP : ∃ Q, P = Q * ExteriorAlgebra.ι R (arrowDiff R a (update s c true) c))
    {t₀ : D.State} (ω : CircleExterior R D t₀) :
    P * transferHom R D s (update s c true) (transferHom R D t₀ s ω) =
      P * transferHom R D t₀ (update s c true) ω := by
  obtain ⟨Q, rfl⟩ := hP
  unfold transferHom
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine ExteriorAlgebra.mul_map_eq_mul_map hσ (fun v => ?_) ω
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, sub_zero, map_zero, mul_zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm, map_add, mul_add, hf, hg, add_zero]
  | single C r =>
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have key : ExteriorAlgebra.ι R (arrowDiff R a (update s c true) c) *
        ExteriorAlgebra.ι R
          (Finsupp.single (circleTransfer D s (update s c true) (circleTransfer D t₀ s C)) (1 : R) -
            Finsupp.single (circleTransfer D t₀ (update s c true) C) 1) = 0 := by
      rcases C with d | l
      · exact arrowDiff_mul_single_sub a hc hs (dartCircle_val (s := s)
          ⟨D.circleRoot s d.1, D.isFirstOnCircle_circleRoot s d.1⟩)
      · show _ * ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle _ l) (1 : R) -
          Finsupp.single (D.loopCircle _ l) 1) = 0
        rw [sub_self, map_zero, mul_zero]
    rw [← Finsupp.smul_single_one _ r,
      ← Finsupp.smul_single_one (circleTransfer D t₀ (update s c true) C) r, ← smul_sub,
      map_smul, mul_smul_comm, mul_assoc, key, mul_zero, smul_zero]

include hc hs in
/-- **The split map does not depend on the preimage.** -/
theorem edgeMap_collapseHom (ω' : CircleExterior R D (update s c true)) :
    edgeMap R a ⟨(s, c), hc⟩ (collapseHom R ⟨(s, c), hc⟩ hs ω') =
      ExteriorAlgebra.ι R (arrowDiff R a (update s c true) c) * ω' := by
  rw [edgeMap, if_pos (show Edge.IsSplit ⟨(s, c), hc⟩ from hs), LinearMap.comp_apply,
    LinearMap.mulLeft_apply, splitDifference_eq]
  show _ * transferHom R D s (update s c true) (transferHom R D (update s c true) s ω') = _
  rw [mul_transfer_eq_of_split hc hs (fun w => ExteriorAlgebra.ι_mul_ι_eq_neg _ w)
    ⟨1, (one_mul _).symm⟩ ω', transferHom_self]
  rfl

end Split

/-- **The value of a split does not depend on the preimage**, stated on the edge. -/
theorem edgeMap_collapseHom_of_isSplit (a : Arrows D) (e : Edge D) (h : e.IsSplit)
    (ω' : CircleExterior R D e.target) :
    edgeMap R a e (collapseHom R e h ω') = splitDifference R a e * ω' := by
  obtain ⟨⟨s, c⟩, hc⟩ := e
  rw [splitDifference_eq]
  exact edgeMap_collapseHom (a := a) hc h ω'

/-- The value of a merge map. -/
theorem edgeMap_of_ne (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false)
    (h : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) (ω : CircleExterior R D s) :
    edgeMap R a ⟨(s, c), hc⟩ ω = transferHom R D s (update s c true) ω := by
  rw [edgeMap, if_neg (show ¬ Edge.IsSplit ⟨(s, c), hc⟩ from h)]
  rfl

/-- The value of a split map. -/
theorem edgeMap_of_eq (a : Arrows D) {s : D.State} {c : D.Crossing} (hc : s c = false)
    (h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) (ω : CircleExterior R D s) :
    edgeMap R a ⟨(s, c), hc⟩ ω = ExteriorAlgebra.ι R (arrowDiff R a (update s c true) c) *
      transferHom R D s (update s c true) ω := by
  rw [edgeMap, if_pos (show Edge.IsSplit ⟨(s, c), hc⟩ from h), LinearMap.comp_apply,
    LinearMap.mulLeft_apply, splitDifference_eq]
  rfl

section Composite

variable (a : Arrows D) {s : D.State} {x y : D.Crossing} (hxy : x ≠ y) (hx : s x = false)
  (hy : update s x true y = false)

/-- Two merges in a row. -/
theorem edgeMap_comp_merge_merge (h1 : D.dartCircle s (x, 0) ≠ D.dartCircle s (x, 2))
    (h2 : D.dartCircle (update s x true) (y, 0) ≠ D.dartCircle (update s x true) (y, 2))
    (ω : CircleExterior R D s) :
    edgeMap R a ⟨(update s x true, y), hy⟩ (edgeMap R a ⟨(s, x), hx⟩ ω) =
      transferHom R D s (update (update s x true) y true) ω := by
  rw [edgeMap_of_ne a hx h1, edgeMap_of_ne a hy h2,
    transferHom_transferHom fun _ _ => dartCircle_of_merge hy h2]

/-- A merge followed by a split. -/
theorem edgeMap_comp_merge_split (h1 : D.dartCircle s (x, 0) ≠ D.dartCircle s (x, 2))
    (h2 : D.dartCircle (update s x true) (y, 0) = D.dartCircle (update s x true) (y, 2))
    (ω : CircleExterior R D s) :
    edgeMap R a ⟨(update s x true, y), hy⟩ (edgeMap R a ⟨(s, x), hx⟩ ω) =
      ExteriorAlgebra.ι R (arrowDiff R a (update (update s x true) y true) y) *
        transferHom R D s (update (update s x true) y true) ω := by
  rw [edgeMap_of_ne a hx h1, edgeMap_of_eq a hy h2, mul_transfer_eq_of_split hy h2
    (fun w => ExteriorAlgebra.ι_mul_ι_eq_neg _ w) ⟨1, (one_mul _).symm⟩ ω]

/-- A split followed by a merge. -/
theorem edgeMap_comp_split_merge (h1 : D.dartCircle s (x, 0) = D.dartCircle s (x, 2))
    (h2 : D.dartCircle (update s x true) (y, 0) ≠ D.dartCircle (update s x true) (y, 2))
    (ω : CircleExterior R D s) :
    edgeMap R a ⟨(update s x true, y), hy⟩ (edgeMap R a ⟨(s, x), hx⟩ ω) =
      ExteriorAlgebra.ι R (arrowDiff R a (update (update s x true) y true) x) *
        transferHom R D s (update (update s x true) y true) ω := by
  rw [edgeMap_of_eq a hx h1, edgeMap_of_ne a hy h2, map_mul,
    transferHom_transferHom fun _ _ => dartCircle_of_merge hy h2]
  congr 1
  rw [arrowDiff, arrowDiff, map_sub, map_sub, map_sub, transferHom_ι_single, transferHom_ι_single,
    circleTransfer_dartCircle fun _ _ => dartCircle_of_merge hy h2,
    circleTransfer_dartCircle fun _ _ => dartCircle_of_merge hy h2]

/-- Two splits in a row. -/
theorem edgeMap_comp_split_split (h1 : D.dartCircle s (x, 0) = D.dartCircle s (x, 2))
    (h2 : D.dartCircle (update s x true) (y, 0) = D.dartCircle (update s x true) (y, 2))
    (ω : CircleExterior R D s) :
    edgeMap R a ⟨(update s x true, y), hy⟩ (edgeMap R a ⟨(s, x), hx⟩ ω) =
      ExteriorAlgebra.ι R (arrowDiff R a (update (update s x true) y true) y) *
        ExteriorAlgebra.ι R (arrowDiff R a (update (update s x true) y true) x) *
        transferHom R D s (update (update s x true) y true) ω := by
  set t := update (update s x true) y true with ht
  set Y := ExteriorAlgebra.ι R (arrowDiff R a t y) with hY
  have hlin : Y * transferHom R D (update s x true) t
      (ExteriorAlgebra.ι R (arrowDiff R a (update s x true) x)) =
      Y * ExteriorAlgebra.ι R (arrowDiff R a t x) := by
    have ex : ∀ u, arrowDiff R a u x = Finsupp.single (D.dartCircle u (a.turnedTail x)) 1 -
        Finsupp.single (D.dartCircle u (a.turnedHead x)) 1 := fun u => rfl
    rw [hY, ex, ex, map_sub, map_sub, map_sub,
      transferHom_ι_single, transferHom_ι_single, mul_sub, mul_sub]
    have e : ∀ d : D.Dart, ExteriorAlgebra.ι R (arrowDiff R a t y) *
        ExteriorAlgebra.ι R (Finsupp.single
          (circleTransfer D (update s x true) t (D.dartCircle (update s x true) d)) (1 : R)) =
        ExteriorAlgebra.ι R (arrowDiff R a t y) *
          ExteriorAlgebra.ι R (Finsupp.single (D.dartCircle t d) 1) := by
      intro d
      rw [← sub_eq_zero, ← mul_sub, ← map_sub]
      exact arrowDiff_mul_single_sub a hy h2 (dartCircle_val (s := update s x true)
        ⟨D.circleRoot (update s x true) d, D.isFirstOnCircle_circleRoot _ d⟩)
    exact congrArg₂ (· - ·) (e _) (e _)
  rw [edgeMap_of_eq a hx h1, edgeMap_of_eq a hy h2, map_mul, ← mul_assoc, ← hY, hlin, mul_assoc]
  rw [← mul_assoc, mul_transfer_eq_of_split (a := a) hy h2
    (fun w => ExteriorAlgebra.ι_mul_ι_mul_eq _ _ w) ⟨-ExteriorAlgebra.ι R (arrowDiff R a t x), ?_⟩ ω]
  rw [neg_mul, ExteriorAlgebra.ι_mul_ι_eq_neg, neg_smul, one_smul]

end Composite

end OddKhovanov
