/-
The shading of the annular diagram of an annular Temperley–Lieb tangle.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Tangle
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure

/-!
# The shading of the diagram of an annular tangle

The strings on the left of the hole of an annular tangle are the crossings of its diagram with the
cut, so that the diagram matches the shadings at both boundaries.

## Main results

* `FurtherNotions.AnnularLink.isShaded_of_crossingParity`: the crossing parity decides the shading.
* `FurtherNotions.AnnularLink.isShaded_diagram`: the diagram of an annular tangle is shaded.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB Drawing

variable {a b : ShadedObj} {n m i : ℕ}

/-- Diagrams without curves across the cut have even crossing parity. -/
theorem crossingParity_eq_zero {D : Diagram n m} (hl : D.loops = 0)
    (hw : ∀ x, (Winding.wind D x).2 = 0) : D.crossingParity = 0 := by
  have h : Winding.crossParity (Winding.wind D) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hw]; rfl
  rw [Diagram.crossingParity, h, hl, Nat.cast_zero, add_zero]

/-- A new pair does not cross the cut. -/
theorem crossingParity_newPair (h : i ≤ m) : (newPair m i h).crossingParity = 0 := by
  refine crossingParity_eq_zero rfl ?_
  rintro (k | k)
  · rw [Winding.wind, Winding.lift, Sum.map_inl, newPair_inl]
    rfl
  · rw [Winding.wind, Winding.lift, Sum.map_inr]
    rcases skip_cases h (0, k) with ⟨x, hx⟩ | hx | hx
    · have := congrArg Prod.fst hx
      rw [hx, newPair_skip]
      exact this.symm
    · rw [hx, newPair_fst]
      rfl
    · rw [hx, newPair_snd]
      rfl

/-- A turned circle crosses the cut once for each point. -/
theorem crossingParity_rotation (hm : m ≠ 0) (c : ℤ) :
    (Diagram.rotation m c).crossingParity = c := by
  have h := Diagram.crossParity_of_uncut (Diagram.rotation m c) 0 c fun v hv => by
    rcases v with x | x
    · show c ≤ (x.shift c).pos
      rw [Point.pos_shift]
      have : 0 ≤ x.pos := hv
      omega
    · show 0 ≤ (x.shift (-c)).pos
      rw [Point.pos_shift]
      have : c ≤ x.pos := hv
      omega
  rw [Diagram.crossingParity, h, if_neg hm, if_neg hm]
  simp [Diagram.rotation, Diagram.shiftInner, Diagram.id]

/-- The crossing parity of a drawing. -/
def parity (X : Drawing n) : ZMod 2 :=
  X.2.1.crossingParity

/-- A new curve does not cross the cut. -/
theorem parity_add (i : ℕ) (X : Drawing n) : parity (add i X) = parity X := by
  by_cases h : i ≤ X.1
  · obtain ⟨m, X⟩ := X
    have h' : i ≤ m := h
    rw [add_mk h']
    exact (Diagram.crossingParity_comp _ _).trans (by rw [crossingParity_newPair, add_zero]; rfl)
  · rw [add, dif_neg h]

/-- Joining neighbouring points does not cross the cut. -/
theorem parity_join (i : ℕ) (X : Drawing n) : parity (join i X) = parity X := by
  obtain ⟨_ | _ | m, X⟩ := X
  · rfl
  · rfl
  · by_cases h : i ≤ m
    · rw [join_mk h]
      exact (Diagram.crossingParity_comp _ _).trans
        (by rw [Diagram.crossingParity_adjoint, crossingParity_newPair, add_zero]; rfl)
    · rw [join, dif_neg h]

/-- Turning the outer circle changes the crossing parity. -/
theorem parity_turn {X : Drawing n} (h : X.1 ≠ 0) (c : ℤ) :
    parity (turn c X) = parity X + c :=
  (Diagram.crossingParity_comp _ _).trans (congrArg _ (crossingParity_rotation h c))

/-- The curve across the cut crosses it once. -/
theorem parity_wrap (X : Drawing n) : parity (wrap X) = parity X + 1 := by
  rw [wrap, parity_turn (by rw [size_add (Nat.zero_le _)]; omega), parity_add]
  exact congrArg _ (by decide)

/-- The slices below the hole do not cross the cut. -/
theorem parity_below (w : List HSlice) (X : Drawing n) : parity (below w X) = parity X := by
  induction w generalizing X with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨q, (_ | _) | x⟩
    · exact (ih _).trans (parity_join _ _)
    · exact (ih _).trans (parity_add _ _)
    · exact ih _

/-- The curves on the right of the hole do not cross the cut. -/
theorem parity_beside (k r : ℕ) (X : Drawing n) : parity (beside k r X) = parity X := by
  induction r with
  | zero => rfl
  | succ r ih => exact (parity_add _ _).trans ih

/-- The curves across the cut cross it once each. -/
theorem parity_wrap_iterate (q : ℕ) (X : Drawing n) : parity (wrap^[q] X) = parity X + q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', parity_wrap, ih]; push_cast; ring

/-- The crossing parity counts the strings on the left of the hole. -/
theorem parity_around (X : Drawing n) (N : ℕ) (p : List (ℕ × Bool))
    (x : Sigma (Holed fun _ => Empty)) (z : List HSlice) :
    parity (around X N (plainWord p ++ (i, Sum.inr x) :: z)) = parity X + i := by
  induction p generalizing N with
  | nil =>
    exact (parity_below _ _).trans ((parity_wrap_iterate _ _).trans (by rw [parity_beside]))
  | cons g p ih =>
    rcases g with ⟨q, _ | _⟩
    · exact (parity_add _ _).trans (ih _)
    · exact (parity_join _ _).trans (ih _)

/-- Radial curves do not cross the cut. -/
theorem crossingParity_id (n : ℕ) : (Diagram.id n).crossingParity = 0 :=
  crossingParity_eq_zero rfl (by rintro (k | k) <;> rfl)

/-- The crossing parity of a tangle is that of the strings on the left of its hole. -/
theorem crossingParity_diagram (T : AnnularTLTangle a b) :
    (diagram T).crossingParity = T.left := by
  have h : parity (drawing T) = _ := parity_around _ _ _ _ _
  rw [drawing_eq] at h
  exact h.trans (by rw [parity, crossingParity_id, zero_add])

/-- **A diagram between shaded boundaries is shaded if its crossing parity is right.** -/
theorem isShaded_of_crossingParity {D : Diagram a.size b.size}
    (h : D.crossingParity = shadeBit (a.gapShade 0) + shadeBit (b.gapShade 0)) :
    D.IsShaded a b := by
  refine (Diagram.isShaded_iff D).2 ⟨fun x y hxy => ?_, h⟩
  have h₁ := Diagram.crossParity_of_uncut D x.pos y.pos fun v hv =>
    Diagram.rightOfCut_arc_of_through D hxy hv
  have hl : D.loops = 0 := D.loops_eq_zero x (by rw [hxy]; rfl)
  rw [Diagram.crossingParity, hl, h₁, if_neg (Fin.pos x.2).ne', if_neg (Fin.pos y.2).ne'] at h
  rcases a with s | j
  · exact (x.2 : Fin 0).elim0
  rcases b with s | k
  · exact (y.2 : Fin 0).elim0
  have h₂ : ((x.pos + y.pos : ℤ) : ZMod 2) = 0 := by
    push_cast
    simpa [ShadedObj.gapShade, shadeBit] using h
  have h₃ := Int.even_iff.1 ((ZMod.intCast_eq_zero_iff_even).1 h₂)
  simp only [ShadedObj.gapShade, decide_eq_decide]
  omega

/-- Each string changes the shading. -/
theorem shadeBit_shade (s : Bool) (k : ℕ) : shadeBit (shade s k) = shadeBit s + k := by
  induction k with
  | zero => simp [shade]
  | succ k ih =>
    have : shadeBit (!shade s k) = shadeBit (shade s k) + 1 := by
      cases shade s k <;> decide
    rw [shade, this, ih]
    push_cast
    ring

/-- The shading at the distinguished interval is that of the first gap. -/
theorem markShade_eq (a : ShadedObj) : markShade a = a.gapShade 0 := by
  rcases a with s | k <;> rfl

/-- **The diagram of an annular tangle is shaded.** -/
theorem isShaded_diagram (T : AnnularTLTangle a b) : (diagram T).IsShaded a b := by
  refine isShaded_of_crossingParity ?_
  rw [crossingParity_diagram, ← markShade_eq, ← markShade_eq, ← T.shade_left, shadeBit_shade,
    add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end FurtherNotions.AnnularLink
