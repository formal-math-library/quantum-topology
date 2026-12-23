/-
Algebras that are locally étale over a line.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ClassCount
import Mathlib.RingTheory.Etale.Basic

/-!
# Algebras that are locally étale over a line

A smooth curve over a ring `V` is locally étale over the line `V[X]`. A property of `V`-algebras
holds for such a curve if it holds for étale algebras over the line and satisfies Mayer–Vietoris.

## Main definitions

* `IsEtaleOverLine V E`: the `V`-algebra `E` is étale over a line.
* `IsLocallyEtaleOverLine V E`: this holds locally.

## Main results

* `IsLocallyEtaleOverLine.induction`: the induction principle.
-/

universe u

open Polynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (V E : Type u) [CommRing V] [CommRing E] [Algebra V E]

/-- The `V`-algebra `E` is étale over the line `V[X]` with respect to some coordinate. -/
def IsEtaleOverLine : Prop :=
  ∃ _ : Algebra V[X] E, IsScalarTower V V[X] E ∧ Algebra.Etale V[X] E

/-- The `V`-algebra `E` is étale over a line near every point. -/
def IsLocallyEtaleOverLine : Prop :=
  ∀ P : Ideal E, P.IsPrime → ∃ g ∉ P, IsEtaleOverLine V (Localization.Away g)

variable {V E}

/-- An étale algebra over an algebra étale over the line is étale over the line. -/
theorem IsEtaleOverLine.of_etale (h : IsEtaleOverLine V E) (E' : Type u) [CommRing E']
    [Algebra V E'] [Algebra E E'] [IsScalarTower V E E'] [Algebra.Etale E E'] :
    IsEtaleOverLine V E' := by
  obtain ⟨_, _, _⟩ := h
  let : Algebra V[X] E' := Algebra.compHom E' (algebraMap V[X] E)
  have : IsScalarTower V[X] E E' := .of_algebraMap_eq' rfl
  refine ⟨inferInstance, .of_algebraMap_eq fun v ↦ ?_, .comp V[X] E E'⟩
  rw [IsScalarTower.algebraMap_apply V E E', IsScalarTower.algebraMap_apply V V[X] E]
  rfl

/-- The zero ring is étale over a line. -/
theorem isEtaleOverLine_of_subsingleton [Subsingleton E] : IsEtaleOverLine V E := by
  let : Algebra V[X] E := (aeval (0 : E)).toAlgebra
  have : IsLocalization.Away (0 : V[X]) E :=
    ⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ ⟨(0, 1), Subsingleton.elim _ _⟩,
      fun _ ↦ ⟨⟨0, 1, by simp⟩, by simp⟩⟩
  exact ⟨inferInstance, .of_algebraMap_eq fun v ↦ Subsingleton.elim _ _, .of_isLocalizationAway 0⟩

private theorem induction_aux {Q : ∀ (E : Type u) [CommRing E] [Algebra V E], Prop}
    (h₁ : ∀ (E : Type u) [CommRing E] [Algebra V E], IsEtaleOverLine V E → Q E)
    (h₂ : ∀ (E : Type u) [CommRing E] [Algebra V E] (a b : E), IsCoprime a b →
      Q (Localization.Away b) → Q (Localization.Away a) →
      Q (Localization.Away (algebraMap E (Localization.Away b) a)) → Q E)
    (n : ℕ) (E : Type u) [CommRing E] [Algebra V E] (c g : Fin n → E) (hg : IsUnit (∑ i, c i * g i))
    (h : ∀ i (E' : Type u) [CommRing E'] [Algebra V E'] [Algebra E E'] [IsScalarTower V E E']
      [Algebra.Etale E E'], IsUnit (algebraMap E E' (g i)) → IsEtaleOverLine V E') : Q E := by
  induction n generalizing E with
  | zero =>
    rw [Fin.sum_univ_zero, isUnit_zero_iff, eq_comm] at hg
    have := subsingleton_of_zero_eq_one hg.symm
    exact h₁ E isEtaleOverLine_of_subsingleton
  | succ n ih =>
    obtain ⟨v, hv⟩ := hg.exists_left_inv
    rw [Fin.sum_univ_succ, mul_add] at hv
    let a := v * (c 0 * g 0)
    let b := v * ∑ i : Fin n, c i.succ * g i.succ
    let B := Localization.Away b
    have hB : Algebra.Etale E B := .of_isLocalizationAway b
    have key (E' : Type u) [CommRing E'] [Algebra V E'] [Algebra E E'] [IsScalarTower V E E']
        [Algebra.Etale E E'] (ha : IsUnit (algebraMap E E' a)) : Q E' :=
      h₁ E' (h 0 E' (isUnit_of_dvd_unit (map_dvd _ ⟨v * c 0, by ring⟩) ha))
    refine h₂ E a b ⟨1, 1, by rw [one_mul, one_mul, hv]⟩ ?_ ?_ ?_
    · refine ih B (fun i ↦ algebraMap E B (c i.succ)) (fun i ↦ algebraMap E B (g i.succ)) ?_ ?_
      · simp only [← map_mul, ← map_sum]
        exact isUnit_of_dvd_unit (map_dvd _ (Dvd.intro_left v rfl))
          (IsLocalization.Away.algebraMap_isUnit b)
      · intro i E' _ _ _ _ _ hi
        let : Algebra E E' := Algebra.compHom E' (algebraMap E B)
        have : IsScalarTower E B E' := .of_algebraMap_eq' rfl
        have : IsScalarTower V E E' := .of_algebraMap_eq fun x ↦ by
          rw [IsScalarTower.algebraMap_apply V B E', IsScalarTower.algebraMap_apply V E B]
          rfl
        have : Algebra.Etale E E' := .comp E B E'
        exact h i.succ E' hi
    · have : Algebra.Etale E (Localization.Away a) := .of_isLocalizationAway a
      exact key _ (IsLocalization.Away.algebraMap_isUnit a)
    · let D := Localization.Away (algebraMap E B a)
      have : Algebra.Etale B D := .of_isLocalizationAway (algebraMap E B a)
      have : Algebra.Etale E D := .comp E B D
      refine key D ?_
      rw [IsScalarTower.algebraMap_apply E B D]
      exact IsLocalization.Away.algebraMap_isUnit _

/-- A property of algebras over `V` holds for all algebras that are locally étale over a line if it
holds for those that are étale over a line and passes from two open subsets and their intersection
to the union. -/
theorem IsLocallyEtaleOverLine.induction {Q : ∀ (E : Type u) [CommRing E] [Algebra V E], Prop}
    (h₁ : ∀ (E : Type u) [CommRing E] [Algebra V E], IsEtaleOverLine V E → Q E)
    (h₂ : ∀ (E : Type u) [CommRing E] [Algebra V E] (a b : E), IsCoprime a b →
      Q (Localization.Away b) → Q (Localization.Away a) →
      Q (Localization.Away (algebraMap E (Localization.Away b) a)) → Q E)
    (h : IsLocallyEtaleOverLine V E) : Q E := by
  let s := {g : E | IsEtaleOverLine V (Localization.Away g)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hs
    obtain ⟨P, hP, hsP⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨g, hg, hgV⟩ := h P hP.isPrime
    exact hg (hsP (Ideal.subset_span hgV))
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 hs)
  refine induction_aux h₁ h₂ n E c (fun i ↦ g i) ?_ fun i E' _ _ _ _ _ hi ↦ ?_
  · exact isUnit_iff_exists_inv.2 ⟨1, by rw [mul_one]; exact hcg⟩
  · let A := Localization.Away (g i : E)
    have : Algebra.Etale E A := .of_isLocalizationAway (g i : E)
    let : Algebra A E' := (IsLocalization.Away.lift (g i : E) hi).toAlgebra
    have : IsScalarTower E A E' := .of_algebraMap_eq fun x ↦
      (IsLocalization.Away.lift_eq (g i : E) hi x).symm
    have : IsScalarTower V A E' := .to₁₃₄ V E A E'
    have : Algebra.Etale A E' := .of_restrictScalars E A E'
    exact IsEtaleOverLine.of_etale (g i).2 E'

end ComparisonTheorems.GeometricCanonicalBasis
