/-
Braidings of pointed fusion theories from bimultiplicative phases.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Pointed

/-!
# Braidings of the pointed theory of a commutative group

A function `r` on pairs of elements of a finite commutative group with values of modulus one that
is multiplicative in both arguments gives a braiding of the pointed theory with trivial
associativity relations: `a` and `b` are exchanged with the phase `r a b`.

* `FusionTheory.pointedBraiding`: this braiding.
* `FusionTheory.monodromy_pointedBraiding_ne_one`: its monodromy on `a` and `b` is not trivial
  when `r a b * r b a ≠ 1`.
-/

namespace FusionTheory

open Matrix

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- A sum over a splitting space of the pointed theory of a commutative group has one term. -/
theorem sum_V_pointed {a b c : G} (h : a * b = c) (f : (pointed G).V a b c → ℂ) :
    ∑ i, f i = f ⟨h⟩ :=
  Fintype.sum_eq_single _ fun i hi => absurd (Subsingleton.elim (α := PLift _) i _) hi

/-- The braiding of the pointed theory of a commutative group from a bimultiplicative phase:
`a` and `b` are exchanged with the phase `r a b`. -/
noncomputable def pointedBraiding (r : G → G → ℂ) (hunit : ∀ a b, r a b * star (r a b) = 1)
    (hright : ∀ x y z, r x y * r x z = r x (y * z))
    (hleft : ∀ x y z, r y x * r z x = r (y * z) x) : (pointed G).Braiding where
  R a b _ := Matrix.of fun _ _ => r a b
  R_mul_conjTranspose a b c := Matrix.ext fun i j => by
    obtain ⟨h⟩ := i
    obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
    refine Matrix.mul_apply.trans ?_
    rw [sum_V_pointed ((mul_comm b a).trans h)]
    exact (hunit a b).trans (Matrix.one_apply_eq _).symm
  conjTranspose_mul_R a b c := Matrix.ext fun i j => by
    obtain ⟨h⟩ := i
    obtain rfl : PLift.up h = j := Subsingleton.elim (α := PLift _) _ _
    refine Matrix.mul_apply.trans ?_
    rw [sum_V_pointed ((mul_comm a b).trans h)]
    exact ((mul_comm _ _).trans (hunit a b)).trans (Matrix.one_apply_eq _).symm
  hexagon := by
    rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
    rw [sum_V_pointed ((mul_comm y x).trans h1), sum_V_pointed ((mul_comm x z).trans h4),
      Fintype.sum_eq_single (y * z) fun w hw => ?_]
    · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
      rw [sum_V_pointed hx, sum_V_pointed rfl, sum_V_pointed ((mul_comm _ x).trans hx)]
      change r x y * 1 * r x z = 1 * r x (y * z) * 1
      simp only [mul_one, one_mul, hright]
    · exact Finset.sum_eq_zero fun _ _ => by
        have : IsEmpty ((pointed G).V y z w) := ⟨fun g => hw g.down.symm⟩
        exact Fintype.sum_empty _
  hexagon_clockwise := by
    rintro x y z u p q ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩
    rw [sum_V_pointed ((mul_comm y x).trans h1), sum_V_pointed ((mul_comm x z).trans h4),
      Fintype.sum_eq_single (y * z) fun w hw => ?_]
    · have hx : x * (y * z) = u := by rw [← mul_assoc, h1, h2]
      rw [sum_V_pointed hx, sum_V_pointed rfl, sum_V_pointed ((mul_comm _ x).trans hx)]
      change star (r y x) * 1 * star (r z x) = 1 * star (r (y * z) x) * 1
      simp only [mul_one, one_mul, ← hleft, star_mul']
    · exact Finset.sum_eq_zero fun _ _ => by
        have : IsEmpty ((pointed G).V y z w) := ⟨fun g => hw g.down.symm⟩
        exact Fintype.sum_empty _

/-- The monodromy of two labels whose phases multiply to something other than `1` is not
trivial. -/
theorem monodromy_pointedBraiding_ne_one {r : G → G → ℂ} {hunit hright hleft} {x a : G}
    (h : r x a * r a x ≠ 1) :
    (pointedBraiding r hunit hright hleft).R x a (x * a) *
      (pointedBraiding r hunit hright hleft).R a x (x * a) ≠ 1 := fun e => h (by
  have e' := congrFun (congrFun e ⟨rfl⟩) ⟨rfl⟩
  exact ((sum_V_pointed (mul_comm a x) _).symm.trans (Matrix.mul_apply.symm.trans e')).trans
    (Matrix.one_apply_eq _))

end FusionTheory
