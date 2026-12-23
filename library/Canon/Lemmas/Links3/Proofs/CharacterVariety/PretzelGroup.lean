import Canon.Lemmas.Links3.Proofs.CharacterVariety.CharacterRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.CharacterRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Components
import Canon.Published3.CharacterVariety.PretzelGroup

/-!
# The characters of the pretzel knots of type `(-2, 3, 2n + 1)`

The proofs present the character ring of the group of the pretzel knot of type `(-2, 3, 2n + 1)` by
two equations between the traces at `a`, `w` and `a w`, and describe the characters of the abelian
representations by a parametrized curve.

## Main results

* `Published3.Links.PretzelGroup.quotientEquivCharacterRing_eq`: the two equations generate all
  relations between the three traces, and the presentation is given by the official trace map.
* `Published3.Links.PretzelGroup.abelianIdeal_eq`: the ideal of the curve is the official ideal of
  the characters of abelian representations.
-/

open CharacterVariety MvPolynomial
open scoped MatrixGroups

namespace Published3.Links.PretzelGroup

open Published3.PretzelTwoThree (KnotGroup traceMap)

/-- **The presentation of the character ring.**  The ideal of the two equations is the kernel of the
official map to the universal character ring.  The isomorphism of the proofs comes from this map and
the isomorphism of the two universal character rings that matches the traces. -/
theorem quotientEquivCharacterRing_eq (n : ℤ) :
    Canon.PretzelTwoThree.relationIdeal n = RingHom.ker (traceMap n) ∧
      ∃ e : CharRing ℂ (KnotGroup n) ≃ₐ[ℂ]
          Canon.CharacterVariety.characterRing (Canon.PretzelTwoThree.Group n),
        (∀ g, e (CharRing.tr ℂ _ g) = Canon.CharacterVariety.traceElement _ g) ∧
        ∀ p, Canon.PretzelTwoThree.quotientEquivCharacterRing n (Ideal.Quotient.mk _ p) =
          e (traceMap n p) := by
  obtain ⟨e, he⟩ : ∃ e : CharRing ℂ (KnotGroup n) ≃ₐ[ℂ]
      Canon.CharacterVariety.characterRing (Canon.PretzelTwoThree.Group n),
      ∀ g, e (CharRing.tr ℂ (KnotGroup n) g) = Canon.CharacterVariety.traceElement _ g :=
    (CharacterRing.existsUnique_charRing_equiv (Canon.PretzelTwoThree.Group n)).exists
  have h : (Canon.PretzelTwoThree.quotientEquivCharacterRing n).toAlgHom.comp
      (Ideal.Quotient.mkₐ ℂ _) = e.toAlgHom.comp (traceMap n) := algHom_ext fun i => by
    refine (Canon.PretzelTwoThree.quotientEquivCharacterRing_X n i).trans ?_
    rw [AlgHom.comp_apply, traceMap, aeval_X]
    fin_cases i <;> exact (he _).symm
  refine ⟨?_, e, he, DFunLike.congr_fun h⟩
  ext p
  have h1 : Canon.PretzelTwoThree.quotientEquivCharacterRing n (Ideal.Quotient.mk _ p) =
    e (traceMap n p) := DFunLike.congr_fun h p
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← map_eq_zero_iff e e.injective, ← h1,
    map_eq_zero_iff _ (Canon.PretzelTwoThree.quotientEquivCharacterRing n).injective]

/-- An element and its square satisfy the relation of the group. -/
theorem relation_mul_self {G : Type*} [Group G] (n : ℤ) (x : G) :
    Canon.PretzelTwoThree.Relation n x (x * x) := by
  rw [Canon.PretzelTwoThree.Relation, Canon.PretzelTwoThree.wordE, Canon.PretzelTwoThree.wordF]
  group
  exact (((Commute.refl x).mul_left (.refl x)).zpow_zpow n (-1)).eq

/-- If two commuting elements satisfy the relation of the group, the second is the square of the
first. -/
theorem eq_mul_self_of_relation {G : Type*} [Group G] {n : ℤ} {x y : G}
    (h : Canon.PretzelTwoThree.Relation n x y) (hxy : Commute x y) : y = x * x := by
  have hE : Canon.PretzelTwoThree.wordE x y = x⁻¹ := by
    rw [Canon.PretzelTwoThree.wordE, hxy.eq]
    group
  have hF : Canon.PretzelTwoThree.wordF x y = x * y⁻¹ :=
    calc _ = x⁻¹ * y⁻¹ * (x * y) * x * y⁻¹ := by rw [Canon.PretzelTwoThree.wordF]; group
      _ = _ := by rw [hxy.eq]; group
  rw [Canon.PretzelTwoThree.Relation, hE, hF, ((hxy.symm.zpow_left n).inv_right).eq] at h
  exact inv_mul_eq_iff_eq_mul.1 (eq_mul_inv_iff_mul_eq.1 (mul_right_cancel h))

/-- **The characters of abelian representations.**  The ideal of the curve of the points
`(t, t² - 2, t³ - 3t)` is the official ideal of the characters of abelian representations. -/
theorem abelianIdeal_eq (n : ℤ) :
    Canon.PretzelTwoThree.abelianIdeal = Published3.PretzelTwoThree.abelianIdeal n := by
  have heval (p : MvPolynomial (Fin 3) ℂ) (A : SL(2, ℂ)) :
      (aeval (R := ℂ) ![(.X : Polynomial ℂ), .X ^ 2 - 2, .X ^ 3 - 3 * .X] p).eval A.1.trace =
        aeval ![A.1.trace, (A * A).1.trace, (A * (A * A)).1.trace] p := by
    have h1 : (A * A).1.trace = A.1.trace ^ 2 - 2 := by
      have h := Canon.PretzelTwoThree.trace_mul_self_mul A 1
      rw [mul_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin] at h
      rw [h, pow_two, Nat.cast_ofNat]
    rw [Canon.PretzelTwoThree.trace_mul_self_mul, h1]
    refine DFunLike.congr_fun (f := (Polynomial.aeval A.1.trace).comp (aeval (R := ℂ) _))
      (algHom_ext fun i => ?_) p
    fin_cases i <;> simp
    ring
  ext p
  have hab : p ∈ Published3.PretzelTwoThree.abelianIdeal n ↔
      ∀ ρ : KnotGroup n →* SL(2, ℂ), (∀ g h, ρ g * ρ h = ρ h * ρ g) →
        aeval ![(ρ (Published3.PretzelTwoThree.a n)).1.trace,
          (ρ (Published3.PretzelTwoThree.w n)).1.trace,
          (ρ (Published3.PretzelTwoThree.a n * Published3.PretzelTwoThree.w n)).1.trace] p = 0 := by
    rw [Published3.PretzelTwoThree.abelianIdeal, mem_vanishingIdeal_iff, Set.forall_mem_image]
    refine ⟨fun h ρ hρ => h (x := characterMapB ρ) ⟨ρ, hρ, rfl⟩, ?_⟩
    rintro h ⟨_, _⟩ ⟨ρ, hρ, rfl⟩
    exact h ρ hρ
  rw [Canon.PretzelTwoThree.abelianIdeal, RingHom.mem_ker, hab]
  constructor
  · intro hp ρ hρ
    have h : ρ (Published3.PretzelTwoThree.w n) = ρ (Published3.PretzelTwoThree.a n) *
        ρ (Published3.PretzelTwoThree.a n) :=
      eq_mul_self_of_relation ((Canon.PretzelTwoThree.Group.relation n).map ρ) (hρ _ _)
    rw [map_mul, h, ← heval, hp, Polynomial.eval_zero]
  · intro hp
    refine Polynomial.funext fun t => ?_
    let A : SL(2, ℂ) := ⟨!![t, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    have hA : A.1.trace = t := by simp [A, Matrix.trace_fin_two]
    rw [← hA, heval, Polynomial.eval_zero]
    let f : KnotGroup n →* Multiplicative ℤ :=
      Canon.PretzelTwoThree.Group.lift (relation_mul_self n (.ofAdd 1))
    have hp := hp ((zpowersHom _ A).comp f) fun g h =>
      (Commute.all (f g) (f h)).map (zpowersHom _ A)
    have ha : f (Published3.PretzelTwoThree.a n) = .ofAdd 1 := Canon.PretzelTwoThree.Group.lift_a _
    have hw : f (Published3.PretzelTwoThree.w n) = .ofAdd 1 * .ofAdd 1 :=
      Canon.PretzelTwoThree.Group.lift_w _
    have h1 : zpowersHom _ A (.ofAdd 1) = A := zpow_one A
    rwa [map_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, ha, hw, map_mul, h1] at hp

end Published3.Links.PretzelGroup
