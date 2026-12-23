/-
The complex of a crossing read in the other direction.
-/
import Canon.Khovanov.ColouredTangle

/-!
# The complex of a crossing in either direction

A complex with two terms, in the degrees `0` and `1`, has them in the degree `0` and the one next
to it when it is read along a shape whose differentials rise or fall.

## Main results

* `FurtherTheory.ColouredLink.readAlong_crossingBracket`: the complex of a crossing.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan CategoryTheory Limits ZeroObject

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}

/-- **A complex with two terms** read along a shape. -/
theorem readAlong_double {V : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    (hc : StepsByOne sh) {X₀ X₁ : V} (f : X₀ ⟶ X₁) (h : (ComplexShape.up ℤ).Rel 0 1) {d : ℤ}
    (hd : sh.Rel 0 d) :
    readAlong hc (HomologicalComplex.double f h) = HomologicalComplex.double f hd := by
  obtain rfl : sh.next 0 = d := sh.next_eq' hd
  have h₀ : ∀ p, sh.next 0 * p = 0 ↔ p = 0 := fun p => by rcases hc with rfl | rfl <;> simp
  have h₁ : ∀ p, sh.next 0 * p = 1 ↔ p = sh.next 0 := fun p => by
    rcases hc with rfl | rfl
    · simp
    · simp
      omega
  have hX : ∀ p, (readAlong hc (HomologicalComplex.double f h)).X p =
      (HomologicalComplex.double f hd).X p := fun p => by
    simp only [readAlong, HomologicalComplex.double, h₀, h₁]
    split_ifs <;> rfl
  have key : ∀ {A A' B B' : V} (a : A = X₀) (b : X₁ = B) (c : B = B') (d : A = A') (e : A' = X₀)
      (g : X₁ = B'), (eqToHom a ≫ f ≫ eqToHom b) ≫ eqToHom c =
        eqToHom d ≫ eqToHom e ≫ f ≫ eqToHom g := by
    rintro _ _ _ _ rfl rfl rfl rfl _ _
    simp
  have hne : (0 : ℤ) ≠ sh.next 0 := by rcases hc with rfl | rfl <;> simp
  refine HomologicalComplex.ext (funext hX) fun p q hpq => ?_
  by_cases hp : p = 0
  · subst hp
    obtain rfl : sh.next 0 = q := sh.next_eq' hpq
    refine (congrArg (· ≫ _) (dif_pos ⟨(h₀ _).2 rfl, (h₁ _).2 rfl, zero_ne_one⟩)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (dif_pos ⟨rfl, rfl, hne⟩)).symm)
    exact key _ _ _ _ _ _
  · refine (congrArg (· ≫ _) (dif_neg fun h => hp ((h₀ _).1 h.1))).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (dif_neg fun h => hp h.1)).symm)
    exact zero_comp.trans comp_zero.symm

/-- **The complex of a crossing** has its two smoothings in the degrees `0` and next to it, however
the differentials run. -/
theorem readAlong_crossingBracket (hc : StepsByOne sh) {d : ℤ} (hd : sh.Rel 0 d) (ov : Bool) :
    readAlong hc (crossingBracket R ov) = crossingHole R hd ov :=
  readAlong_double hc _ _ hd

end ColouredLink

end FurtherTheory
