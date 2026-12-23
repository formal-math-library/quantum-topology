/-
Commutativity of fundamental groups: loops, Mal'cev operations, change of base point, retracts.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible

/-!
# Commutativity of fundamental groups

Tools for proving that the fundamental group of a space is commutative at a base point, without
computing the group.

## Main results

* `FundamentalGroup.mul_comm_iff_homotopic`: the fundamental group at `x` is commutative exactly
  when any two loops `a`, `b` at `x` satisfy `a · b ≃ b · a`.
* `Path.Homotopic.trans_comm_of_malcev`: if a space carries a continuous ternary operation `m`
  with `m x y y = x` and `m y y z = z` (a Mal'cev operation, such as `x y⁻¹ z` in a topological
  group), then any two loops at a common base point commute up to homotopy.  This is the
  Eckmann-Hilton argument.
* `FundamentalGroup.mul_comm_of_isTopologicalGroup`: the fundamental group of a topological group
  is commutative at every base point.
* `FundamentalGroup.mul_comm_of_path`: commutativity passes along a path to another base point.
* `FundamentalGroup.mul_comm_of_leftInverse`: commutativity passes to a retract, in particular
  along a homeomorphism.
* `FundamentalGroup.homotopic_trans_comm_of_forall_mem`: two loops inside a subset whose
  fundamental group is commutative commute up to homotopy in the ambient space.
-/

open unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- The unit square is simply connected. -/
theorem simplyConnectedSpace_unitSquare : SimplyConnectedSpace (I × I) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- The identity path of the unit interval, from `0` to `1`. -/
def unitPath : Path (0 : I) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

/-- **Eckmann-Hilton argument.**  If a space carries a continuous ternary operation `m` with
`m x y y = x` and `m y y z = z`, then any two loops `a`, `b` at a common base point commute up to
homotopy: both `a · b` and `b · a` are the images of the two ways around the boundary of the
unit square under `(s, t) ↦ m (a s) x (b t)`. -/
theorem Homotopic.trans_comm_of_malcev (m : X → X → X → X)
    (hm : Continuous fun t : X × X × X => m t.1 t.2.1 t.2.2)
    (h1 : ∀ x y, m x y y = x) (h2 : ∀ y z, m y y z = z) {x : X} (a b : Path x x) :
    (a.trans b).Homotopic (b.trans a) := by
  have := simplyConnectedSpace_unitSquare
  let F : C(I × I, X) := ⟨fun st => m (a st.1) x (b st.2), by
    have : Continuous fun st : I × I => ((a st.1, x, b st.2) : X × X × X) := by fun_prop
    exact hm.comp this⟩
  let p1 : Path ((0 : I), (0 : I)) (1, 1) :=
    (unitPath.prod (Path.refl 0)).trans ((Path.refl 1).prod unitPath)
  let p2 : Path ((0 : I), (0 : I)) (1, 1) :=
    ((Path.refl 0).prod unitPath).trans (unitPath.prod (Path.refl 1))
  have h : p1.Homotopic p2 := SimplyConnectedSpace.paths_homotopic p1 p2
  have e0 : x = F (0, 0) := by simp [F, h1]
  have e1 : x = F (1, 1) := by simp [F, h1]
  have h' := (h.map F).pathCast e0 e1
  have ha : a.trans b = (p1.map F.continuous).cast e0 e1 := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p1, Path.trans_apply]
    split_ifs with ht
    · simp [F, unitPath, h1]
    · simp [F, unitPath, h2]
  have hb : b.trans a = (p2.map F.continuous).cast e0 e1 := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, p2, Path.trans_apply]
    split_ifs with ht
    · simp [F, unitPath, h2]
    · simp [F, unitPath, h1]
  rw [ha, hb]
  exact h'

end Path

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The fundamental group at `x` is commutative if and only if any two loops at `x` commute up
to homotopy. -/
theorem mul_comm_iff_homotopic {x : X} :
    (∀ p q : FundamentalGroup X x, p * q = q * p) ↔
      ∀ a b : Path x x, (a.trans b).Homotopic (b.trans a) := by
  constructor
  · intro h a b
    have := h (Path.Homotopic.Quotient.mk b) (Path.Homotopic.Quotient.mk a)
    rw [mul_def, mul_def, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq] at this
    exact this
  · intro h p q
    induction p using Path.Homotopic.Quotient.ind with | _ a
    induction q using Path.Homotopic.Quotient.ind with | _ b
    rw [mul_def, mul_def, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    exact h b a

/-- The fundamental group of a space with a continuous Mal'cev operation is commutative at every
base point. -/
theorem mul_comm_of_malcev (m : X → X → X → X)
    (hm : Continuous fun t : X × X × X => m t.1 t.2.1 t.2.2)
    (h1 : ∀ x y, m x y y = x) (h2 : ∀ y z, m y y z = z) (x : X) (p q : FundamentalGroup X x) :
    p * q = q * p :=
  mul_comm_iff_homotopic.2 (fun a b => Path.Homotopic.trans_comm_of_malcev m hm h1 h2 a b) p q

/-- The fundamental group of a topological group is commutative at every base point. -/
theorem mul_comm_of_isTopologicalGroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (x : G) (p q : FundamentalGroup G x) : p * q = q * p :=
  mul_comm_of_malcev (fun a b c => a * b⁻¹ * c) (by fun_prop) (fun a b => by simp)
    (fun a b => by simp) x p q

/-- If the fundamental group at `x` is commutative and a path joins `x` to `y`, then the
fundamental group at `y` is commutative. -/
theorem mul_comm_of_path {x y : X} (γ : Path x y)
    (h : ∀ p q : FundamentalGroup X x, p * q = q * p) (p q : FundamentalGroup X y) :
    p * q = q * p := by
  let e := fundamentalGroupMulEquivOfPath γ
  have h2 := congrArg e (h (e.symm p) (e.symm q))
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h2
  exact h2

/-- Commutativity of the fundamental group passes to retracts: if `g ∘ f` is the identity of `X`
and the fundamental group of `Y` at `f x` is commutative, then so is that of `X` at `x`. -/
theorem mul_comm_of_leftInverse (f : C(X, Y)) (g : C(Y, X)) (hgf : ∀ x, g (f x) = x) {x : X}
    (h : ∀ p q : FundamentalGroup Y (f x), p * q = q * p) (p q : FundamentalGroup X x) :
    p * q = q * p := by
  rw [mul_comm_iff_homotopic] at h
  revert p q
  rw [mul_comm_iff_homotopic]
  intro a b
  have h1 := h (a.map f.continuous) (b.map f.continuous)
  rw [← Path.map_trans, ← Path.map_trans] at h1
  have h2 := (h1.map g).pathCast (hgf x).symm (hgf x).symm
  have ea : ∀ c : Path x x,
      c = ((c.map f.continuous).map g.continuous).cast (hgf x).symm (hgf x).symm := by
    intro c
    ext t
    simp [hgf]
  rw [ea (a.trans b), ea (b.trans a)]
  exact h2

/-- Commutativity of all fundamental groups is invariant under homeomorphism. -/
theorem mul_comm_of_homeomorph (e : X ≃ₜ Y)
    (h : ∀ (y : Y) (p q : FundamentalGroup Y y), p * q = q * p) (x : X)
    (p q : FundamentalGroup X x) : p * q = q * p :=
  mul_comm_of_leftInverse (e : C(X, Y)) (e.symm : C(Y, X)) (fun x => e.symm_apply_apply x)
    (h (e x)) p q

/-- Two loops of `X` that stay inside a subset `U` commute up to homotopy in `X` as soon as
the fundamental group of `U` at their base point is commutative. -/
theorem homotopic_trans_comm_of_forall_mem {U : Set X} {w : X} (hw : w ∈ U)
    (h : ∀ p q : FundamentalGroup U ⟨w, hw⟩, p * q = q * p) (a b : Path w w)
    (ha : ∀ t, a t ∈ U) (hb : ∀ t, b t ∈ U) : (a.trans b).Homotopic (b.trans a) := by
  let a' : Path (⟨w, hw⟩ : U) ⟨w, hw⟩ :=
    { toFun := fun t => ⟨a t, ha t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let b' : Path (⟨w, hw⟩ : U) ⟨w, hw⟩ :=
    { toFun := fun t => ⟨b t, hb t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h1 := (mul_comm_iff_homotopic.1 h a' b').map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  have ea : a'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).continuous = a := by
    ext t; rfl
  have eb : b'.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)).continuous = b := by
    ext t; rfl
  rw [Path.map_trans, Path.map_trans] at h1
  rw [ea, eb] at h1
  exact h1

end FundamentalGroup
