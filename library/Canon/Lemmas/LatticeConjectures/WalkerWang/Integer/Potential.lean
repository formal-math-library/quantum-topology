import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
# Potentials of a flow round the vertices and the ribbon form

Let `Γ` be a trivalent map with a chosen dart `r v` at each vertex and an orientation `dir` of
the edges. A function `z` on the darts is read as the flow out of the vertex at each dart. Its
potential on the boundary of the hexagon of a vertex is the sum of the flows passed on the way
counterclockwise from the chosen dart; at the left side of the edge of a dart it is taken after
the dart if the edge leaves and before it if the edge enters.

Pairing a flow with the potentials of another one gives the ribbon form, additive in both
arguments.

## Main definitions

* `LatticeConjectures.sumBefore`, `LatticeConjectures.sumAfter`: the potentials at a dart.
* `LatticeConjectures.leftPotential`: the potential at the left side of the edge of a dart.
* `LatticeConjectures.ribbonForm`: the ribbon form for a pairing of the values.

## Main results

* `LatticeConjectures.sumBefore_rot`: the potential is well defined round a balanced vertex.
-/

namespace LatticeConjectures

open CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
  (r : V → D) (dir : E → D) {A B L : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup L]

/-- The flow passed counterclockwise from the chosen dart of the vertex up to the dart `d`,
without `d`. -/
def sumBefore (z : D → A) (d : D) : A :=
  if d = r (Γ.vert d) then 0
  else if d = Γ.rot (r (Γ.vert d)) then z (r (Γ.vert d))
  else z (r (Γ.vert d)) + z (Γ.rot (r (Γ.vert d)))

/-- The flow passed counterclockwise from the chosen dart of the vertex up to and with `d`. -/
def sumAfter (z : D → A) (d : D) : A :=
  sumBefore Γ r z d + z d

/-- The potential of a flow at the left side of the edge of `d`: after `d` if the edge leaves
and before it if it enters. -/
def leftPotential : (D → A) →+ (D → A) :=
  AddMonoidHom.mk'
    (fun z d => if dir (Γ.edge d) = d then sumAfter Γ r z d else sumBefore Γ r z d)
    fun z w => by
      funext d
      simp only [Pi.add_apply, sumAfter, sumBefore]
      split_ifs <;> abel

/-- The potential at a dart by its definition. -/
theorem leftPotential_apply (z : D → A) (d : D) : leftPotential Γ r dir z d =
    if dir (Γ.edge d) = d then sumAfter Γ r z d else sumBefore Γ r z d :=
  rfl

/-- Potentials commute with homomorphisms of the values. -/
theorem map_sumBefore (f : A →+ B) (z : D → A) (d : D) :
    f (sumBefore Γ r z d) = sumBefore Γ r (fun x => f (z x)) d := by
  simp only [sumBefore]
  split_ifs <;> simp

/-- The left potential commutes with homomorphisms of the values. -/
theorem map_leftPotential (f : A →+ B) (z : D → A) (d : D) :
    f (leftPotential Γ r dir z d) = leftPotential Γ r dir (fun x => f (z x)) d := by
  simp only [leftPotential_apply, sumAfter]
  split_ifs <;> simp [map_sumBefore]

/-- At a balanced vertex the potential before the next dart is the one after this dart, also
where the chosen dart is passed. -/
theorem sumBefore_rot (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) {z : D → A} {d : D}
    (hz : z d + z (Γ.rot d) + z (Γ.rot (Γ.rot d)) = 0) :
    sumBefore Γ r z (Γ.rot d) = sumAfter Γ r z d := by
  have hv : Γ.vert d = Γ.vert (r (Γ.vert d)) := (hr _).symm
  simp only [sumAfter, sumBefore, Γ.vert_rot_apply]
  generalize r (Γ.vert d) = a at hv ⊢
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
  · simp [hΓ.rot_ne]
  · simp [hΓ.rot_ne, hΓ.rot_rot_ne]
  · rw [hΓ.rot_rot_rot] at hz ⊢
    simp only [↓reduceIte, hΓ.rot_rot_ne, hΓ.rot_rot_ne_rot]
    rw [← hz]
    abel

/-- The ribbon form: a flow paired with the left potentials of another one. -/
def ribbonForm (m : A →+ B →+ L) : (D → A) →+ (D → B) →+ L :=
  AddMonoidHom.mk'
    (fun w => AddMonoidHom.mk' (fun z => ∑ d, m (w d) (leftPotential Γ r dir z d))
      fun z z' => by simp [Finset.sum_add_distrib])
    fun w w' => by ext z; simp [Finset.sum_add_distrib]

/-- The ribbon form by its definition. -/
theorem ribbonForm_apply (m : A →+ B →+ L) (w : D → A) (z : D → B) :
    ribbonForm Γ r dir m w z = ∑ d, m (w d) (leftPotential Γ r dir z d) :=
  rfl

end LatticeConjectures
