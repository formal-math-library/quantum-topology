/-
The Kauffman and Jones state sums of a diagram, written out: sums over sets of crossings,
relabellings and the first Reidemeister move.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.CurlCircles
import Canon.Lemmas.LinkPoly.LocalStateSum
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.StateSum.Extreme

/-!
# State sums written out: sets of crossings, relabellings, curls

The Kauffman state sum of a diagram in the ring of Laurent polynomials is the sum
`StateSum.stateSum` over the sets of crossings that get the `B`-smoothing, for the count of the
circles of the states of the diagram.  Hence every identity between such sums, with a Laurent
polynomial as a factor, holds for the Kauffman state sums at every unit of every commutative ring.
This is applied to the first Reidemeister move: adding a positive curl to a diagram multiplies its
Kauffman state sum by `-A ^ 3`, adding a negative curl multiplies it by `-A ^ (-3)`.  The Jones
state sum of an oriented diagram is unchanged by a relabelling that carries the orientation along.

The state sums are written out: this file imports neither of the files that name them, so that
the tests of the Kauffman bracket and of the Jones polynomial can use these lemmas.

## Main results

* `LinkPoly.bracketSum_eq_stateSum`: the Kauffman state sum in Laurent polynomials is
  `StateSum.stateSum fun S => D.numCircles fun c => decide (c ∈ S)`.
* `LinkPoly.bracketSum_eq_mul_of_stateSum_eq`: an identity `stateSum c' = p * stateSum c` between
  the sums of two diagrams gives the identity of their Kauffman state sums at every unit `A` of
  a commutative ring, with `p` evaluated at `A`.
* `LinkPoly.jonesSum_mapOrientation`, `LinkPoly.exists_jonesSum_eq_of_iso`: the Jones state sum
  of a relabelled diagram.
* `LinkPoly.stateSum_of_addsCurl_true`, `LinkPoly.stateSum_of_addsCurl_false`,
  `LinkPoly.bracketSum_of_addsCurl_true`, `LinkPoly.bracketSum_of_addsCurl_false`: the Kauffman
  state sum of a diagram with a positive, or a negative, curl added.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The Kauffman state sum of a diagram in the ring of Laurent polynomials, written out, is the
sum over the sets `S` of crossings of `T ^ (n - 2 |S|) * δ ^ c`, where `c` is the number of
circles of the state that gives the `B`-smoothing exactly to the crossings of `S`. -/
theorem bracketSum_eq_stateSum (D : PD) :
    ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = false).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => s c = true).card *
        (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
          ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ D.numCircles s =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  let e : D.State ≃ Finset D.Crossing :=
    { toFun := fun s => Finset.univ.filter fun c => s c = true
      invFun := fun S c => decide (c ∈ S)
      left_inv := fun s => by
        funext c
        simp
      right_inv := fun S => by
        ext c
        simp }
  rw [StateSum.stateSum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (fun c => decide (c ∈ e s)) = s := e.left_inv s
  rw [hs, unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow, ← T_add,
    StateSum.loopValue]
  have hcard : (Finset.univ.filter fun c => s c = false).card +
      (Finset.univ.filter fun c => s c = true).card = Fintype.card D.Crossing := by
    rw [card_false_add_card_true, Fintype.card_fin]
  have he : (e s).card = (Finset.univ.filter fun c => s c = true).card := rfl
  congr 2
  · rw [he]
    push_cast [← hcard]
    ring

/-- **Transfer to any ring.**  If the sums over the sets of crossings of two diagrams satisfy
`stateSum c' = p * stateSum c` for a Laurent polynomial `p`, the Kauffman state sums of the two
diagrams at a unit `A` of a commutative ring, written out, satisfy the same identity with `p`
evaluated at `A`. -/
theorem bracketSum_eq_mul_of_stateSum_eq {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    {p : ℤ[T;T⁻¹]}
    (h : (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      p * StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S)) :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      eval₂ (Int.castRingHom R) A p *
        ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  rw [← eval₂_bracketSum A D', ← eval₂_bracketSum A D, bracketSum_eq_stateSum,
    bracketSum_eq_stateSum, h, map_mul]

/-! ### Relabellings -/

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The Jones state sum at a unit of a commutative ring is unchanged by a relabelling that
carries the orientation along; the sum is written out. -/
theorem jonesSum_mapOrientation {R : Type*} [CommRing R] (x : Rˣ) (h : D.IsIsoVia D' e r)
    (o : D.Orientation) :
    (-1) ^ D'.numCrossings *
        (x : R) ^ (Finset.univ.filter fun c => D'.sign (h.mapOrientation o) c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^
          (2 * (Finset.univ.filter fun c => D'.sign (h.mapOrientation o) c = -1).card) *
        ∑ s : D'.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D'.numCircles s - 1) =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
  have hn : (-1 : R) ^ D'.numCrossings = (-1) ^ D.numCrossings := by rw [h.numCrossings_eq]
  rw [h.card_filter_sign o 1, h.card_filter_sign o (-1), hn]
  congr 1
  exact (h.sum_state_eq fun _ b c => (x : R) ^ b * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (c - 1)).symm

/-- If two codes differ by a relabelling, every orientation of the first corresponds to an
orientation of the second with the same writhe and the same Jones state sum at every unit of a
commutative ring; the sum is written out. -/
theorem exists_jonesSum_eq_of_iso {R : Type*} [CommRing R] (x : Rˣ) (h : D.Iso D')
    (o : D.Orientation) :
    ∃ o' : D'.Orientation, D'.writhe o' = D.writhe o ∧
      (-1) ^ D'.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D'.sign o' c = 1).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card) *
          ∑ s : D'.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D'.numCircles s - 1) =
        (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff D D').1 h
  exact ⟨h.mapOrientation o, h.writhe_mapOrientation o, jonesSum_mapOrientation x h o⟩

/-! ### The first Reidemeister move -/

/-- The state of the larger diagram that gives the `B`-smoothing to the crossings matched with a
set `S` of crossings of the smaller diagram restricts to the state of `S`. -/
theorem decide_mem_map_comp {C C' : Type*} [DecidableEq C] [DecidableEq C'] (f : C → C')
    (hf : Function.Injective f) (S : Finset C) :
    (fun u => decide (f u ∈ S.map ⟨f, hf⟩)) = fun u => decide (u ∈ S) := by
  funext u
  simp

/-- Adding a crossing outside the range of the matching to a set of crossings of the larger
diagram does not change the state that the set gives on the smaller diagram. -/
theorem decide_mem_insert_map_comp {C C' : Type*} [DecidableEq C] [DecidableEq C'] (f : C → C')
    (hf : Function.Injective f) {x : C'} (hx : ∀ u, f u ≠ x) (S : Finset C) :
    (fun u => decide (f u ∈ insert x (S.map ⟨f, hf⟩))) = fun u => decide (u ∈ S) := by
  funext u
  simp [hx u]

/-- **A positive curl.**  Adding a positive curl to a diagram multiplies the sum over the sets of
crossings by `-T ^ 3`. -/
theorem stateSum_of_addsCurl_true {D D' : PD} (h : PD.AddsCurl true D D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      -T 3 *
        StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  obtain ⟨f, x, hf, hx, hcov, hnum⟩ := h.exists_numCircles_eq
  refine StateSum.stateSum_kink ⟨f, hf⟩ x hx hcov _ _ (fun S => ?_) (fun S => ?_)
  · have hs : decide (x ∈ S.map ⟨f, hf⟩) = false := by
      simp [hx]
    rw [hnum, decide_mem_map_comp f hf S, hs]
    rfl
  · have hs : decide (x ∈ insert x (S.map ⟨f, hf⟩)) = true := by
      simp
    rw [hnum, decide_mem_insert_map_comp f hf hx S, hs]
    rfl

/-- **A negative curl.**  Adding a negative curl to a diagram multiplies the sum over the sets of
crossings by `-T ^ (-3)`. -/
theorem stateSum_of_addsCurl_false {D D' : PD} (h : PD.AddsCurl false D D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      -T (-3) *
        StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  obtain ⟨f, x, hf, hx, hcov, hnum⟩ := h.exists_numCircles_eq
  refine StateSum.stateSum_kink' ⟨f, hf⟩ x hx hcov _ _ (fun S => ?_) (fun S => ?_)
  · have hs : decide (x ∈ S.map ⟨f, hf⟩) = false := by
      simp [hx]
    rw [hnum, decide_mem_map_comp f hf S, hs]
    rfl
  · have hs : decide (x ∈ insert x (S.map ⟨f, hf⟩)) = true := by
      simp
    rw [hnum, decide_mem_insert_map_comp f hf hx S, hs]
    rfl

/-- Adding a positive curl to a diagram multiplies its Kauffman state sum at a unit `A` of a
commutative ring by `-A ^ 3`; the sums are written out. -/
theorem bracketSum_of_addsCurl_true {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : PD.AddsCurl true D D') :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      -(A : R) ^ 3 *
        ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  rw [bracketSum_eq_mul_of_stateSum_eq A (stateSum_of_addsCurl_true h), map_neg, eval₂_T]
  rfl

/-- Adding a negative curl to a diagram multiplies its Kauffman state sum at a unit `A` of a
commutative ring by `-A⁻¹ ^ 3`; the sums are written out. -/
theorem bracketSum_of_addsCurl_false {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : PD.AddsCurl false D D') :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      -((A⁻¹ : Rˣ) : R) ^ 3 *
        ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
          ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  rw [bracketSum_eq_mul_of_stateSum_eq A (stateSum_of_addsCurl_false h), map_neg, eval₂_T]
  rfl

end LinkPoly
