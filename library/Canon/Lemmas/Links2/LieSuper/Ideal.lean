/-
Graded ideals of a Lie superalgebra as Lie superalgebras.
-/
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The Lie superalgebra structure of a graded ideal

A graded ideal `I` of a Lie superalgebra `g` is closed under the bracket and is the direct sum of
its even and odd elements, so it is a Lie superalgebra itself.

## Main definitions

* `Published2.LieSuper.ofIdeal`: this Lie superalgebra structure on `I`.
-/

namespace Published2.LieSuper

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The Lie superalgebra structure of a graded ideal `I` of `g`: an element of `I` is homogeneous of
degree `i` when it is so in `g`, and the bracket is the one of `g`. -/
def ofIdeal (g : LieSuperalgebraB R L) {I : Submodule R L} (h : g.IsIdeal I) :
    LieSuperalgebraB R I where
  part i := (g.part i).comap I.subtype
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      exact fun x h0 h1 => Subtype.ext (Submodule.disjoint_def.1 g.isCompl.disjoint x h0 h1)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (h.1 x.2)
      rw [show x = (⟨u, hu.1⟩ : I) + ⟨v, hv.1⟩ from Subtype.ext huv.symm]
      exact Submodule.add_mem_sup (T := (g.part 1).comap I.subtype)
        (show (⟨u, hu.1⟩ : I) ∈ (g.part 0).comap I.subtype from hu.2) hv.2
  bracket := LinearMap.mk₂ R (fun x y => ⟨g.bracket x y, h.2 x y y.2⟩)
    (fun x x' y => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
  bracket_mem i j x y hx hy := g.bracket_mem i j x y hx hy
  bracket_skew i j x y hx hy := Subtype.ext (g.bracket_skew i j x y hx hy)
  jacobi i j k x y z hx hy hz := Subtype.ext (g.jacobi i j k x y z hx hy hz)

@[simp]
theorem coe_ofIdeal_bracket (g : LieSuperalgebraB R L) {I : Submodule R L} (h : g.IsIdeal I)
    (x y : I) : ((ofIdeal g h).bracket x y : L) = g.bracket x y :=
  rfl

@[simp]
theorem mem_ofIdeal_part (g : LieSuperalgebraB R L) {I : Submodule R L} (h : g.IsIdeal I)
    (i : ZMod 2) (x : I) : x ∈ (ofIdeal g h).part i ↔ (x : L) ∈ g.part i :=
  Iff.rfl

end Published2.LieSuper
