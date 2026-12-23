/-
The order round a hexagon seen in a mirror.
-/
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.FusionTheory.WalkerWang.FusionMirror

/-!
# The hexagon of a vertex in a mirror

In a mirror the boundary of a hexagon is run through the other way. The corner after a dart then
comes after the next dart, and the points of a side are in the reversed order.

## Main definitions

* `FurtherTheorems.WalkerWang.mirrorDart`: the dart of a point in the mirror.
* `FurtherTheorems.WalkerWang.mirrorArc`: the position of a point in the mirror, from another one.

## Main results

* `FurtherTheorems.WalkerWang.mirrorArc_lt_iff`: the order is reversed.
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory.FusionVertex

variable {D : Type*} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The dart of a point in the mirror: a corner comes after the next dart. -/
def mirrorDart (x : Γ.SidePoint mid corner) : D := bif x.2.1 then Γ.rot x.1 else x.1

/-- The position of the point `z` on the boundary of a hexagon in the mirror, counted
counterclockwise there from the point `x`. -/
def mirrorArc (x z : Γ.SidePoint mid corner) : ℕ ×ₗ (Bool ×ₗ ℤ) :=
  toLex (if mirrorDart x = mirrorDart z then
      if toLex (z.2.1, -(z.2.2.2 : ℤ)) < toLex (x.2.1, -(x.2.2.2 : ℤ)) then 3 else 0
    else if Γ.rot.symm (mirrorDart x) = mirrorDart z then 1 else 2, toLex (z.2.1, -(z.2.2.2 : ℤ)))

set_option maxHeartbeats 4000000 in
-- the darts and the sides of three points make 72 cases
/-- The point `z` is on the way from `x` to `w` in the mirror exactly when it is on the way from `w`
to `x` in the hexagon itself. -/
theorem mirrorArc_lt_iff (hΓ : Γ.IsTrivalent) {x z w : Γ.SidePoint mid corner}
    (hz : Γ.vert z.1 = Γ.vert x.1) (hw : Γ.vert w.1 = Γ.vert x.1)
    (sz : z.2.2.1 = x.2.2.1) (sw : w.2.2.1 = x.2.2.1) (h₁ : z ≠ x) (h₂ : z ≠ w) (h₃ : w ≠ x) :
    mirrorArc x z < mirrorArc x w ↔ arcPosition w z < arcPosition w x := by
  have n1 := hΓ.rot_ne
  have n2 := hΓ.rot_rot_ne
  have n3 := hΓ.rot_rot_rot
  have n4 : ∀ d, Γ.rot.symm d = Γ.rot (Γ.rot d) := fun d => by
    rw [Equiv.symm_apply_eq, n3]
  have tf : ¬ true < false := by decide
  have n1' := fun d => (n1 d).symm
  have n2' := fun d => (n2 d).symm
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dz, cz, tz, iz⟩ := z
  obtain ⟨dw, cw, tw, iw⟩ := w
  dsimp only at hz hw sz sw
  subst sz sw
  have a₁ : dz = dx → cz = cx → (iz : ℕ) ≠ ix := by
    rintro rfl rfl h
    exact h₁ (sidePoint_ext rfl rfl rfl h)
  have a₂ : dz = dw → cz = cw → (iz : ℕ) ≠ iw := by
    rintro rfl rfl h
    exact h₂ (sidePoint_ext rfl rfl rfl h)
  have a₃ : dw = dx → cw = cx → (iw : ℕ) ≠ ix := by
    rintro rfl rfl h
    exact h₃ (sidePoint_ext rfl rfl rfl h)
  clear h₁ h₂ h₃
  have tri := fun {d} (h : Γ.vert d = Γ.vert dx) => hΓ.eq_or_eq_or_eq_of_vert_eq h
  have hz' := tri hz
  have hw' := tri hw
  clear hz hw tri
  simp only [mirrorArc, mirrorDart, arcPosition, legsPassed, n4]
  generalize (ix : ℕ) = jx at *
  generalize (iz : ℕ) = jz at *
  generalize (iw : ℕ) = jw at *
  rcases hz' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
    cases cx <;> cases cz <;> cases cw <;>
    simp [n1, n2, n3, n1', n2', tf, Prod.Lex.toLex_lt_toLex] at a₁ a₂ a₃ ⊢ <;>
    (try split_ifs) <;> (try simp) <;> omega

end FurtherTheorems.WalkerWang
