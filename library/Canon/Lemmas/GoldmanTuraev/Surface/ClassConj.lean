/-
Free classes of based loops of a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Free classes of based loops

Based loops of a planar surface have the same free class exactly when they are conjugate.

## Main results

* `GoldmanTuraev.classOf_mul_comm`, `GoldmanTuraev.classOf_conj`
* `GoldmanTuraev.exists_eq_conj_of_classOf_eq`
-/

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- Two loops have the same free class in either order. -/
theorem classOf_mul_comm (a b : P.Pi) : P.classOf (a * b) = P.classOf (b * a) :=
  Goldman.freeClassOf_trans_comm _ _

/-- Conjugate based loops have one free class. -/
theorem classOf_conj (c a : P.Pi) : P.classOf (c * a * c⁻¹) = P.classOf a :=
  Goldman.freeClassOf_conj (FundamentalGroup.toPath c.unop) (FundamentalGroup.toPath a.unop)

/-- Based loops of the same free class are conjugate. -/
theorem exists_eq_conj_of_classOf_eq {a b : P.Pi} (h : P.classOf a = P.classOf b) :
    ∃ c, b = c * a * c⁻¹ := by
  obtain ⟨e, he⟩ := Goldman.exists_conj_of_freeClassOf_eq h
  exact ⟨MulOpposite.op (FundamentalGroup.fromPath e), MulOpposite.unop_injective he⟩

end GoldmanTuraev

end
