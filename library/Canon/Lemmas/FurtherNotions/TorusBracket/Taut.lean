/-
The classes of the taut loops of the torus.
-/
import Canon.Lemmas.MarkedSurface.TorusLoop.Bound
import Canon.Lemmas.FurtherNotions.TorusBracket.Class
import Canon.Lemmas.FurtherNotions.TorusBracket.LoopDiagram

/-!
# The brackets of the loop classes of the torus

A taut loop of the class `(a, b) ≠ 0` has `gcd (a, b) - 1` crossings, since a loop with so many
exists and no loop of the class has fewer.  So its sign is `1`.

* `FurtherNotions.TorusBracket.mk_eq_of_isTorusLoopClass`: the number of crossings and the class of a
  diagram `C_{a,b}`.
* `FurtherNotions.TorusBracket.eq_of_isTorusLoopBracket`: the bracket `⟨C_{a,b}⟩` is `t_(a, b)`.
-/

open Set MarkedSurface FurtherNotions.LoopClass Skein.TorusProductToSum
open scoped Real

namespace FurtherNotions.TorusBracket

/-- A map of the circle to the torus is a closed curve of the same class. -/
theorem hasClass_of_loopClass {c : C(Circle, Circle × Circle)} {a b : ℤ}
    (h : Torus.loopClass c = ![a, b]) : HasClass (fun u => c (Circle.exp u)) (2 * π) (a, b) := by
  have key : ∀ f : C(Circle, Circle),
      HasWinding (fun u => (f (Circle.exp u) : ℂ)) (2 * π) (Circle.degree f) := fun f => by
    obtain ⟨F, hF⟩ := Circle.exists_lift f
    refine ⟨fun u => F u * Complex.I, by fun_prop,
      fun u => (Circle.coe_exp (F u)).symm.trans (congrArg Subtype.val (hF u)), fun u => ?_⟩
    dsimp only
    rw [Circle.lift_add_two_pi F.continuous hF]
    push_cast
    ring
  have h1 := key (ContinuousMap.fst.comp c)
  have h2 := key (ContinuousMap.snd.comp c)
  rw [← Torus.loopClass_zero, h] at h1
  rw [← Torus.loopClass_one, h] at h2
  exact ⟨h1, h2⟩

/-- **The taut loops of the torus.** A diagram `C_{a,b}` has `gcd (a, b) - 1` crossings, and its
class in the skein algebra is `t_(a, b)`. -/
theorem mk_eq_of_isTorusLoopClass {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : {p | IsCrossing ∅ C p}.ncard + 1 = Int.gcd a b ∧
      SkeinAlgebra.mk ∅ C = thr ℤ straight (a, b) := by
  obtain ⟨hab, c, hL, hc, hmin⟩ := h
  obtain ⟨C₁, c₁, hc₁, hn₁, hC₁, hr₁, hinj₁, hst₁⟩ := exists_loop_of_class_ncard_le hab
  have h1 : {p | IsCrossing ∅ C p}.ncard ≤ Int.gcd a b - 1 :=
    (hmin C₁ c₁ ⟨hC₁, hr₁, hinj₁, hst₁⟩ (Torus.homotopic_powerLoop_iff.2 hc₁)).trans hn₁
  have hr : (range fun u : ℝ => c (Circle.exp u)) = C := by
    rw [← hL.2.1]
    exact Circle.exp_surjective.range_comp c
  obtain ⟨h2, h3⟩ := mk_range (isGenericLoop_of_isLoopDiagram hL)
    (hasClass_of_loopClass (Torus.homotopic_powerLoop_iff.1 hc))
  rw [hr] at h2 h3
  have h4 : 0 < Int.gcd a b := Int.gcd_pos_iff.2 hab
  dsimp only at h3
  have h5 : {p | IsCrossing ∅ C p}.ncard + 1 = Int.gcd a b := by omega
  refine ⟨h5, ?_⟩
  have h6 : Even ({p | IsCrossing ∅ C p}.ncard + (a + 1) * (b + 1) : ℤ) := by
    have h7 : Even (Int.gcd a b : ℤ) ↔ Even a ∧ Even b := by
      simp only [even_iff_two_dvd, Int.dvd_coe_gcd_iff]
    rw [← h5, Nat.cast_add, Nat.cast_one, Int.even_add_one] at h7
    rw [Int.even_add, Int.even_mul, Int.even_add_one, Int.even_add_one]
    tauto
  rw [h2, Int.negOnePow_even _ h6, Units.val_one, one_smul]

/-- The bracket `⟨C_{a,b}⟩` is the element `t_(a, b)`. -/
theorem eq_of_isTorusLoopBracket {a b : ℤ} {x : SkeinAlgebra (∅ : Set (Circle × Circle))}
    (h : IsTorusLoopBracket a b x) : x = thr ℤ straight (a, b) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨C, hC, rfl⟩
  · exact (thr_zero _).symm
  · exact (mk_eq_of_isTorusLoopClass hC).2

end FurtherNotions.TorusBracket
