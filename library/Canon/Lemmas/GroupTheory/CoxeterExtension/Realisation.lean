/-
Realisations of extensions of right-angled Coxeter groups by reflections in half-spaces.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Basic
import Canon.Lemmas.GroupTheory.RightAngledChamber

/-!
# Realisations by half-spaces

A homomorphism out of the extension of a right-angled Coxeter group is injective as soon as the
reflections move their half-spaces as in Tits' chamber lemma, the acting group acts faithfully and
keeps the chamber. More precisely, an element which maps a point of the chamber into the chamber
lies in the acting group.

## Main results

* `CoxeterExtension.coxeter_eq_one_of_smul_mem`: the statement for the Coxeter group alone.
* `CoxeterExtension.left_eq_one_of_smul_mem`: only the acting group returns to the chamber.
* `CoxeterExtension.lift_injective_of_chamber`: injectivity.
-/

open RightAngledChamber

namespace CoxeterExtension

variable {G F H X : Type*} [Group G] [MulAction G F] [Group H] [MulAction H X]
  {D : SimpleGraph F} {f : F → H} (h₂ : ∀ x, f x * f x = 1)
  (hc : ∀ x y, D.Adj x y → Commute (f x) (f y)) {A : F → Set X}

include h₂ hc in
/-- **Tits' lemma for the abstract group.** An element of the right-angled Coxeter group whose
image moves the chamber to a set meeting it is trivial. -/
theorem coxeter_eq_one_of_smul_mem
    (hpair : ∀ x y, x ≠ y → (D.Adj x y ∧ ∀ p ∈ A x, f y • p ∈ A x) ∨
      ((∀ p ∈ A y, f y • p ∈ A x) ∧ ∀ p ∈ A x, f x • p ∈ A y))
    (hdisj : ∀ x, ∀ p ∈ A x, f x • p ∉ A x) {w : D.coxeterMatrix.Group} {p : X}
    (hp : p ∈ chamber A) (hwp : D.coxeterLift f h₂ hc w • p ∈ chamber A) : w = 1 := by
  let : MulAction D.coxeterMatrix.Group X := MulAction.compHom X (D.coxeterLift f h₂ hc)
  have hF : IsFamily (fun x => D.coxeterMatrix.toCoxeterSystem.simple x) A :=
    { mul_self := fun x => CoxeterSystem.simple_mul_simple_self _ x
      pair := fun x y hxy => by
        have hs : ∀ (z : F) (q : X), D.coxeterMatrix.toCoxeterSystem.simple z • q = f z • q :=
          fun z q => by
            change D.coxeterLift f h₂ hc (D.coxeterMatrix.toCoxeterSystem.simple z) • q = f z • q
            rw [SimpleGraph.coxeterLift_simple]
        simp only [hs]
        exact (hpair x y hxy).imp_left fun h => ⟨D.commute_simple h.1, h.2⟩ }
  refine (hF.eq_or_exists ?_).resolve_right ?_
  · exact D.coxeterMatrix.toCoxeterSystem.subgroup_closure_range_simple.symm ▸ Subgroup.mem_top w
  · rintro ⟨x, hx⟩
    refine hdisj x _ (hwp x) ?_
    have := hx p hp
    change D.coxeterLift f h₂ hc (D.coxeterMatrix.toCoxeterSystem.simple x) •
      D.coxeterLift f h₂ hc w • p ∈ A x at this
    rwa [SimpleGraph.coxeterLift_simple] at this

variable (hD : IsInvariant G D) (φ : G →* H) (hφ : ∀ g x, φ g * f x * (φ g)⁻¹ = f (g • x))
  (hpair : ∀ x y, x ≠ y → (D.Adj x y ∧ ∀ p ∈ A x, f y • p ∈ A x) ∨
    ((∀ p ∈ A y, f y • p ∈ A x) ∧ ∀ p ∈ A x, f x • p ∈ A y))
  (hdisj : ∀ x, ∀ p ∈ A x, f x • p ∉ A x) (hmaps : ∀ g, ∀ p ∈ chamber A, φ g • p ∈ chamber A)

include hpair hdisj hmaps in
/-- An element of the extension which maps a point of the chamber into the chamber lies in the
acting group. -/
theorem left_eq_one_of_smul_mem {z : Ext hD} {p : X} (hp : p ∈ chamber A)
    (hzp : lift hD φ f h₂ hc hφ z • p ∈ chamber A) : z.left = 1 := by
  rw [← SemidirectProduct.inl_left_mul_inr_right z, map_mul, mul_smul] at hzp
  refine coxeter_eq_one_of_smul_mem h₂ hc hpair hdisj (hmaps z.right p hp) ?_
  simpa [lift] using hzp

include hpair hdisj hmaps in
/-- **Injectivity of a realisation.** If the acting group acts faithfully and keeps a non-empty
chamber, the extension embeds. -/
theorem lift_injective_of_chamber (hinj : Function.Injective φ) (hne : (chamber A).Nonempty) :
    Function.Injective (lift hD φ f h₂ hc hφ) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨p, hp⟩ := hne
  have hl : z.left = 1 :=
    left_eq_one_of_smul_mem h₂ hc hD φ hφ hpair hdisj hmaps hp (by rwa [hz, one_smul])
  have hz' : z = incl hD z.right := SemidirectProduct.ext hl rfl
  rw [hz', lift_incl, map_eq_one_iff φ hinj] at hz
  rw [hz', hz, map_one]

end CoxeterExtension
