/-
The even part of a Lie superalgebra as a Lie algebra acting on the whole.
-/
import Canon.Lemmas.LieSuper.Kac.Defs
import Canon.Lemmas.LieSuper.Supertrace
import Mathlib.Algebra.Lie.TraceForm

/-!
# The even part of a Lie superalgebra as a Lie algebra

Over a field of characteristic zero the even part `g.part 0` of a Lie superalgebra `g` on `L` is
a Lie algebra under the bracket, and the bracket makes `L` a module over it, of which the even
and the odd part are submodules.  This puts the theory of Lie algebras and their modules
(weights, trace forms, Cartan subalgebras) at the disposal of Lie superalgebras.

## Main definitions

* `LieSuperalgebraB.evenLieRing`, `LieSuperalgebraB.evenLieAlgebra`: the Lie algebra structure
  on `g.part 0`, with `⁅a, b⁆ = g.bracket a b`.
* `LieSuperalgebraB.evenLieRingModule`, `LieSuperalgebraB.evenLieModule`: the action of
  `g.part 0` on `L`, with `⁅a, x⁆ = g.bracket a x`.
* `LieSuperalgebraB.partLieSubmodule g i`: the part `g.part i` as a Lie submodule of `L`.

## Main results

* `LieSuperalgebraB.supertrace_bracket_comp_bracket_even`: on two even elements the Killing form
  `str (ad a ad b)` is the trace form of the even part minus the trace form of the odd part.
* `LieSuperalgebraB.supertrace_bracket_comp_bracket_comm`: the Killing form is supersymmetric.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  (g : LieSuperalgebraB K L)

/-- The bracket of an even element with itself vanishes. -/
theorem bracket_self_of_mem_part_zero {x : L} (hx : x ∈ g.part 0) : g.bracket x x = 0 := by
  have h := g.bracket_skew 0 0 x x hx hx
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul] at h
  have h2 : (2 : K) • g.bracket x x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The even part of a Lie superalgebra is a Lie ring under the bracket. -/
instance evenLieRing : LieRing (g.part 0) where
  bracket a b := ⟨g.bracket a b, by simpa using g.bracket_mem 0 0 a b a.2 b.2⟩
  add_lie a b c := Subtype.ext (by simp)
  lie_add a b c := Subtype.ext (by simp)
  lie_self a := Subtype.ext (g.bracket_self_of_mem_part_zero a.2)
  leibniz_lie a b c := Subtype.ext (g.bracket_bracket_of_mem_part_zero a.2 b c)

/-- The bracket of the Lie ring of the even part is the bracket of the Lie superalgebra. -/
@[simp]
theorem coe_lie_even (a b : g.part 0) : ((⁅a, b⁆ : g.part 0) : L) = g.bracket a b :=
  rfl

/-- The even part of a Lie superalgebra is a Lie algebra. -/
instance evenLieAlgebra : LieAlgebra K (g.part 0) where
  lie_smul c a b := Subtype.ext (by simp)

/-- The even part of a Lie superalgebra acts on the whole of it by the bracket. -/
instance evenLieRingModule : LieRingModule (g.part 0) L where
  bracket a x := g.bracket a x
  add_lie a b x := by simp
  lie_add a x y := by simp
  leibniz_lie a b x := g.bracket_bracket_of_mem_part_zero a.2 b x

/-- The Lie module bracket of an even element with an element of the Lie superalgebra is their
bracket. -/
@[simp]
theorem lie_even_apply (a : g.part 0) (x : L) : ⁅a, x⁆ = g.bracket a x :=
  rfl

/-- A Lie superalgebra is a module over the Lie algebra of its even part. -/
instance evenLieModule : LieModule K (g.part 0) L where
  smul_lie c a x := by simp
  lie_smul c a x := by simp

/-- The action of an even element on the Lie superalgebra is the bracket with it. -/
theorem toEnd_even (a : g.part 0) : LieModule.toEnd K (g.part 0) L a = g.bracket a :=
  rfl

/-- The homogeneous parts of a Lie superalgebra, as submodules for the action of the even
part. -/
def partLieSubmodule (i : ZMod 2) : LieSubmodule K (g.part 0) L :=
  { g.part i with
    lie_mem := fun {a x} hx => by simpa using g.bracket_mem 0 i a x a.2 hx }

/-- The submodule underlying a homogeneous part, seen as a submodule for the action of the even
part, is that homogeneous part. -/
@[simp]
theorem toSubmodule_partLieSubmodule (i : ZMod 2) :
    (g.partLieSubmodule i : Submodule K L) = g.part i :=
  rfl

/-- Membership in a homogeneous part, seen as a submodule for the action of the even part. -/
theorem mem_partLieSubmodule {i : ZMod 2} {x : L} : x ∈ g.partLieSubmodule i ↔ x ∈ g.part i :=
  Iff.rfl

omit [CharZero K] in
/-- The Killing form `str (ad x ad y)` is supersymmetric. -/
theorem supertrace_bracket_comp_bracket_comm {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    g.supertrace (g.bracket x ∘ₗ g.bracket y) =
      (-1 : K) ^ (i.val * j.val) * g.supertrace (g.bracket y ∘ₗ g.bracket x) :=
  LieSuper.supertrace_mul_comm g.part g.isCompl
    (fun a z hz => by rw [add_comm]; exact g.bracket_mem i a x z hx hz)
    (fun a z hz => by rw [add_comm]; exact g.bracket_mem j a y z hy hz)

variable [FiniteDimensional K L]

/-- The Killing form `str (ad a ad b)` of a Lie superalgebra on two even elements is the trace
form of the even part, as a module over itself, minus the trace form of the odd part. -/
theorem supertrace_bracket_comp_bracket_even (a b : g.part 0) :
    g.supertrace (g.bracket a ∘ₗ g.bracket b) =
      LieModule.traceForm K (g.part 0) (g.partLieSubmodule 0) a b -
        LieModule.traceForm K (g.part 0) (g.partLieSubmodule 1) a b := by
  rw [supertrace, LieSuper.supertrace_eq_trace_sub_trace, LieModule.traceForm_apply_apply,
    LieModule.traceForm_apply_apply]
  have key : ∀ (i : ZMod 2) (hc : IsCompl (g.part i) (g.part (i + 1))),
      (g.part i).projectionOnto (g.part (i + 1)) hc ∘ₗ (g.bracket a ∘ₗ g.bracket b) ∘ₗ
          (g.part i).subtype =
        LieModule.toEnd K (g.part 0) (g.partLieSubmodule i) a ∘ₗ
          LieModule.toEnd K (g.part 0) (g.partLieSubmodule i) b := by
    intro i hc
    refine LinearMap.ext fun x => ?_
    have hx : g.bracket a (g.bracket b x) ∈ g.part i := by
      have h1 : g.bracket b x ∈ g.part i := by simpa using g.bracket_mem 0 i b x b.2 x.2
      simpa using g.bracket_mem 0 i a _ a.2 h1
    exact Submodule.projectionOnto_apply_of_mem_left hc hx
  congr 1
  · exact congrArg (LinearMap.trace K (g.part 0)) (key 0 g.isCompl)
  · exact congrArg (LinearMap.trace K (g.part 1)) (key 1 g.isCompl.symm)

end LieSuperalgebraB
