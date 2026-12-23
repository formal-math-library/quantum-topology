import Canon.FusionTheory.WalkerWang
import Mathlib.Analysis.Complex.Circle

/-!
# Lifted data of a pointed braided fusion theory

A pointed braided fusion theory with group of labels `G`, associator `ω` and exchange `R` can be
pulled back along a surjection `A → G` from a free abelian group, where `ω` becomes the coboundary
of a cochain `μ` and `R`, corrected by `μ`, a bicharacter `c`. `LatticeConjectures.PointedLift`
records these data in the terms of the fusion theory, and this file gives the states with lifted
labels and their weights.

## Main definitions

* `LatticeConjectures.PointedLift`: lift, cochain and bicharacter.
* `LatticeConjectures.PointedLift.state`: the state with two given lifted labels fused.
* `LatticeConjectures.PointedLift.vertexState`, `LatticeConjectures.PointedLift.junctionState`:
  the state of a vertex and of the junction of a moving string end, from lifted labels.
* `LatticeConjectures.PointedLift.vertexWeight`, `LatticeConjectures.PointedLift.junctionWeight`:
  their gauge weights.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The lift of a pointed braided fusion theory to an abelian group `A`: a surjection onto the
labels that turns fusion into addition, a cochain `μ` whose coboundary is the associator, and a
bicharacter `c` that is the exchange corrected by `μ`. -/
structure PointedLift (B : T.Braiding) (A : Type*) [AddCommGroup A] where
  /-- The label of an element. -/
  proj : A → M
  /-- The trivialisation of the associator. -/
  μ : A → A → Circle
  /-- The bicharacter of the exchange. -/
  c : A → A → Circle
  proj_surjective : Function.Surjective proj
  proj_zero : proj 0 = T.one
  proj_neg : ∀ x, proj (-x) = T.dual (proj x)
  nonempty_V : ∀ x y, Nonempty (T.V (proj x) (proj y) (proj (x + y)))
  eq_proj_add : ∀ x y w, Nonempty (T.V (proj x) (proj y) w) → w = proj (x + y)
  subsingleton_V : ∀ a b w, Subsingleton (T.V a b w)
  qdim_eq_one : ∀ a, T.qdim a = 1
  c_add_left : ∀ x y z, c (x + y) z = c x z * c y z
  c_add_right : ∀ x y z, c x (y + z) = c x y * c x z
  F_eq : ∀ x y z w l r, T.F (proj x) (proj y) (proj z) w l r =
    ((μ y z * μ x (y + z) / (μ (x + y) z * μ x y) : Circle) : ℂ)
  R_eq : ∀ x y w i j, B.R (proj x) (proj y) w i j = ((c x y * μ y x / μ x y : Circle) : ℂ)

namespace PointedLift

variable {B : T.Braiding} {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The state in which `proj (x + y)` splits into `proj x` and `proj y`. -/
noncomputable def state (x y : A) : Σ a b c, T.V a b c :=
  ⟨K.proj x, K.proj y, K.proj (x + y), (K.nonempty_V x y).some⟩

/-- States are determined by their three labels. -/
theorem state_ext {X Y : Σ a b c, T.V a b c} (K : PointedLift B A) (h₁ : X.1 = Y.1)
    (h₂ : X.2.1 = Y.2.1) (h₃ : X.2.2.1 = Y.2.2.1) : X = Y := by
  obtain ⟨a, b, c, ψ⟩ := X
  obtain ⟨a', b', c', ψ'⟩ := Y
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rw [(K.subsingleton_V a b c).elim ψ ψ']

/-- The two labels of a state determine the third. -/
theorem eq_state_of_labels {X : Σ a b c, T.V a b c} {x y : A} (h₁ : X.1 = K.proj x)
    (h₂ : X.2.1 = K.proj y) : X = K.state x y := by
  obtain ⟨a, b, c, ψ⟩ := X
  dsimp only at h₁ h₂
  subst h₁ h₂
  exact K.state_ext rfl rfl (K.eq_proj_add x y c ⟨ψ⟩)

/-- The conjugate of a phase is its inverse. -/
theorem star_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) :=
  (Circle.coe_inv_eq_conj z).symm

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- A flow `s` out of a vertex at the dart `d`, as a change of the label along the orientation. -/
def flow (d : D) (s : A) : A :=
  if dir (Γ.edge d) = d then s else -s

/-- No label, no flow. -/
theorem flow_zero (d : D) : flow Γ dir d (0 : A) = 0 := by
  simp [flow]

/-- The flow of a sum is the sum of the flows. -/
theorem flow_add (d : D) (x y : A) :
    flow Γ dir d (x + y) = flow Γ dir d x + flow Γ dir d y := by
  unfold flow
  split_ifs <;> abel

/-- Turning a label into a flow commutes with negation. -/
theorem flow_neg (d : D) (x : A) : flow Γ dir d (-x) = -flow Γ dir d x := by
  unfold flow
  split_ifs <;> simp

/-- The flow of a difference is the difference of the flows. -/
theorem flow_sub (d : D) (x y : A) :
    flow Γ dir d (x - y) = flow Γ dir d x - flow Γ dir d y := by
  rw [sub_eq_add_neg, flow_add, flow_neg, ← sub_eq_add_neg]

/-- Turning a label into a flow is an involution. -/
theorem flow_flow (d : D) (x : A) : flow Γ dir d (flow Γ dir d x) = x := by
  unfold flow
  split_ifs <;> simp

/-- The labels, near their vertices, after the end of a string with label `s` slides from the
dart `d` to the next one: the flow out at `d` drops by `s` and that at `rot d` grows by `s`. -/
def slideLabels (s : A) (d : D) (ℓ : D → A) : D → A := fun d' =>
  ℓ d' - (if d' = d then flow Γ dir d s else 0) +
    (if d' = Γ.rot d then flow Γ dir (Γ.rot d) s else 0)

/-- Lifted labels balance at the vertex with root `r`: the label of the root is the sum of the
labels of its legs. -/
def IsBalancedAt (ℓ : D → A) (r : D) : Prop :=
  ℓ r = ℓ (Γ.firstLeg dir r) + ℓ (Γ.secondLeg dir r)

/-- The state of the vertex with root `r` for the lifted labels `ℓ`. -/
noncomputable def vertexState (ℓ : D → A) (r : D) : Σ a b c, T.V a b c :=
  K.state (ℓ (Γ.firstLeg dir r)) (ℓ (Γ.secondLeg dir r))

/-- The weight of the vertex with root `r`: the cochain at its legs at a splitting vertex, and
its inverse at a fusion vertex. -/
noncomputable def vertexWeight (ℓ : D → A) (r : D) : Circle :=
  if dir (Γ.edge r) = r then (K.μ (ℓ (Γ.firstLeg dir r)) (ℓ (Γ.secondLeg dir r)))⁻¹
  else K.μ (ℓ (Γ.firstLeg dir r)) (ℓ (Γ.secondLeg dir r))

/-- The two arms of the junction of a string end with label `s` on the dart `d`, on its
counterclockwise side seen from the vertex if `ccw`, where `n` is the label of the dart near its
vertex. -/
def junctionArms (d : D) (ccw : Bool) (s n : A) : A × A :=
  if dir (Γ.edge d) = d then (bif ccw then (s, n - s) else (n - s, s))
  else (bif ccw then (n, s) else (s, n))

/-- The junction of a string end with label `s` on the dart `d`. -/
noncomputable def junctionState (d : D) (ccw : Bool) (s n : A) : Σ a b c, T.V a b c :=
  K.state (junctionArms Γ dir d ccw s n).1 (junctionArms Γ dir d ccw s n).2

/-- The weight of the junction of a string end. -/
noncomputable def junctionWeight (d : D) (ccw : Bool) (s n : A) : Circle :=
  K.μ (junctionArms Γ dir d ccw s n).1 (junctionArms Γ dir d ccw s n).2

/-- The phase of a swing of the end with label `s` from the clockwise to the counterclockwise
side of the dart `d`, over (`top`) or under it, with the twist where it turns back. -/
noncomputable def swingPhase (d : D) (top back : Bool) (s n : A) : Circle :=
  if dir (Γ.edge d) = d then (bif top then (K.c s (n - s))⁻¹ else K.c (n - s) s)
  else (bif top then K.c s n else (K.c n s)⁻¹) *
    (bif back then (bif top then K.c s s else (K.c s s)⁻¹) else 1)

/-- The left side of an edge, seen from the vertex of its dart `d`, is the counterclockwise side
exactly when the edge leaves. -/
def leftSide (d : D) : Bool :=
  decide (dir (Γ.edge d) = d)

end PointedLift

end LatticeConjectures
