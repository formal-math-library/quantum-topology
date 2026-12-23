/-
The fusion theories of the cyclic groups of order two and three.
-/
import Canon.Lemmas.FusionTheory.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Fusion theories of cyclic groups

Two fusion theories without fusion multiplicities whose labels are the elements of a cyclic
group, a label `c` splitting into `a b` exactly when `a + b = c`.

* `FusionTheory.zmodTwo`: the group of order two with trivial associativity relations.
* `FusionTheory.zmodThree`: the group of order three with the associativity relations of the
  3-cocycle `ω(a, b, c) = ζ ^ (c · [a + b ≥ 3])`, where `ζ` is a primitive cube root of unity
  and `a`, `b` are taken in `{0, 1, 2}`. Its F-symbols are not all real.
-/

namespace FusionTheory

/-- The fusion theory of the group of order two with trivial associativity relations (the
category of `ℤ/2`-graded vector spaces): the labels are `0` and `1`, a label `c` splits into
`a b` exactly when `a + b = c`, and every F-symbol is `1`. -/
noncomputable def zmodTwo : FusionTheory (ZMod 2) :=
  ofMultiplicityFree (fun a b c => a + b = c) (fun _ _ _ _ _ _ => 1) 0 id
    (fun a => add_zero a) (fun a => zero_add a) (fun a => CharTwo.add_self_eq_zero a)
    (fun a => CharTwo.add_self_eq_zero a) (fun a b h => (add_zero a).symm.trans h)
    (fun a b h => (zero_add a).symm.trans h)
    (fun a b c u e e' h1 h2 h3 _ => by
      subst h1 h2 h3
      rw [Finset.sum_eq_single (b + c) (fun g _ hg => if_neg fun h => hg h.2.symm)
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨(add_assoc a b c).symm, rfl⟩, if_pos rfl]
      simp)
    (fun a b c u f f' _ h2 h3 h4 => by
      subst h2 h3
      rw [Finset.sum_eq_single (a + b) (fun e _ he => if_neg fun h => he h.1.symm)
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, by rw [add_assoc, h4]⟩, if_pos h4]
      simp)
    (fun _ _ _ _ => rfl)
    (fun x y z w u p q s t h1 h2 h3 h4 h5 h6 => by
      subst h1 h2 h3 h6 h5
      simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one, add_assoc])
    (fun _ => one_ne_zero)

/-- Both labels of the theory `zmodTwo` have quantum dimension one. -/
theorem qdim_zmodTwo (a : ZMod 2) : zmodTwo.qdim a = 1 := by
  change ‖(1 : ℂ)‖⁻¹ = 1
  rw [norm_one, inv_one]

/-- The exponent of the 3-cocycle of the group of order three: `c` when the sum of the
representatives of `a` and `b` in `{0, 1, 2}` is at least `3`, and `0` otherwise. -/
def zmodThreeExp (a b c : ZMod 3) : ZMod 3 :=
  if 3 ≤ a.val + b.val then c else 0

/-- The exponent is a 3-cocycle with values in `ℤ/3`. -/
theorem zmodThreeExp_cocycle : ∀ x y z w : ZMod 3,
    zmodThreeExp (x + y) z w + zmodThreeExp x y (z + w) =
      zmodThreeExp x y z + zmodThreeExp x (y + z) w + zmodThreeExp y z w := by
  decide

/-- The exponent vanishes when the middle label is the vacuum. -/
theorem zmodThreeExp_zero_middle : ∀ x w : ZMod 3, zmodThreeExp x 0 w = 0 := by
  decide

/-- The 3-cocycle `ω(a, b, c) = ζ ^ (c · [a + b ≥ 3])` of the group of order three, where
`ζ = exp (2 π i / 3)`; it is not a coboundary. -/
noncomputable def zmodThreeCocycle (a b c : ZMod 3) : ℂ :=
  ZMod.stdAddChar (zmodThreeExp a b c)

theorem norm_zmodThreeCocycle (a b c : ZMod 3) : ‖zmodThreeCocycle a b c‖ = 1 :=
  AddChar.norm_apply _ _

theorem zmodThreeCocycle_mul_star (a b c : ZMod 3) :
    zmodThreeCocycle a b c * star (zmodThreeCocycle a b c) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodThreeCocycle]
  norm_num

theorem star_zmodThreeCocycle_mul (a b c : ZMod 3) :
    star (zmodThreeCocycle a b c) * zmodThreeCocycle a b c = 1 := by
  rw [mul_comm, zmodThreeCocycle_mul_star]

/-- The fusion theory of the group of order three with the associativity relations given by the
3-cocycle `zmodThreeCocycle`: a label `c` splits into `a b` exactly when `a + b = c`, and the
F-symbol of `a b c` is `ω(a, b, c)`. Its F-symbols are not all real. -/
noncomputable def zmodThree : FusionTheory (ZMod 3) :=
  ofMultiplicityFree (fun a b c => a + b = c) (fun a b c _ _ _ => zmodThreeCocycle a b c) 0
    (fun a => -a) (fun a => add_zero a) (fun a => zero_add a) (fun a => add_neg_cancel a)
    (fun a => neg_add_cancel a) (fun a b h => (add_zero a).symm.trans h)
    (fun a b h => (zero_add a).symm.trans h)
    (fun a b c u e e' h1 h2 h3 _ => by
      subst h1 h2 h3
      rw [Finset.sum_eq_single (b + c) (fun g _ hg => if_neg fun h => hg h.2.symm)
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨(add_assoc a b c).symm, rfl⟩, if_pos rfl,
        zmodThreeCocycle_mul_star])
    (fun a b c u f f' _ h2 h3 h4 => by
      subst h2 h3
      rw [Finset.sum_eq_single (a + b) (fun e _ he => if_neg fun h => he h.1.symm)
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, by rw [add_assoc, h4]⟩, if_pos h4,
        star_zmodThreeCocycle_mul])
    (fun x w u _ => by
      unfold zmodThreeCocycle
      rw [zmodThreeExp_zero_middle, AddChar.map_zero_eq_one])
    (fun x y z w u p q s t h1 h2 h3 h4 h5 h6 => by
      subst h1 h2 h3 h6 h5
      simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_assoc]
      unfold zmodThreeCocycle
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      have := zmodThreeExp_cocycle x y z w
      rw [add_comm (zmodThreeExp x y (z + w)), this]
      abel)
    (fun a => by
      intro h
      have := norm_zmodThreeCocycle a (-a) a
      rw [h, norm_zero] at this
      exact zero_ne_one this)


/-- The labels of the theory `zmodThree` have quantum dimension one. -/
theorem qdim_zmodThree (a : ZMod 3) : zmodThree.qdim a = 1 := by
  change ‖zmodThreeCocycle a (-a) a‖⁻¹ = 1
  rw [norm_zmodThreeCocycle, inv_one]

end FusionTheory
