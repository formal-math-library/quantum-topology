/-
Graded bases of a product.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.HalfDensity

/-!
# Graded bases of a product

## Main definitions and results

* `FurtherNotions.GluedState.IsProductBasis`: a basis of a product made of bases of the factors.
* `FurtherNotions.GluedState.exists_notMem_axes`: not every basis is one.
* `FurtherNotions.GluedState.exists_isHalfDensity_ne`: a half-density that is not constant.
-/

open Module Set
open BVBFV FurtherNotions.OddSymplectic

noncomputable section

namespace FurtherNotions.GluedState

/-- The basis `e` of the product consists of the members of the bases `e₁` and `e₂`. -/
def IsProductBasis {V₁ V₂ : ℤ → Type} [∀ g, AddCommGroup (V₁ g)] [∀ g, Module ℝ (V₁ g)]
    [∀ g, AddCommGroup (V₂ g)] [∀ g, Module ℝ (V₂ g)] (e₁ : GradedBasis V₁) (e₂ : GradedBasis V₂)
    (e : GradedBasis fun g => V₁ g × V₂ g) : Prop :=
  ∀ g, range (e g) = range (fun i => ((e₁ g i, 0) : V₁ g × V₂ g)) ∪
    range (fun i => ((0, e₂ g i) : V₁ g × V₂ g))

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- Some half-density takes the value one and another value. -/
theorem exists_isHalfDensity_ne [∀ g, FiniteDimensional ℝ (V g)]
    (hfin : {g | Nontrivial (V g)}.Finite) (h : Nontrivial (V 1)) :
    ∃ (T : GradedBasis V → ℂ) (e e' : GradedBasis V), IsHalfDensity T ∧ T e = 1 ∧ T e' ≠ 1 := by
  set u : GradedBasis V := fun g => finBasis ℝ _
  set c : ℤ → ℝˣ := fun g => if g = 1 then Units.mk0 2 two_ne_zero else 1
  have hb : berezinian u (rescale u c) =
      ((2 : ℝ) ^ finrank ℝ (V 1)) ^ (((1 : ℤ).negOnePow : ℤˣ) : ℤ) := by
    have h := berezinian_rescale u 1 c
    rw [rescale_one, finprod_eq_single _ 1 fun g hg => by simp [c, hg]] at h
    simpa [c] using h
  have ht := pow_finrank_zpow_ne_one (V := V) (g := 1) (a := 2) (by norm_num)
  have ht₀ : 0 < ((2 : ℝ) ^ finrank ℝ (V 1)) ^ (((1 : ℤ).negOnePow : ℤˣ) : ℤ) := by positivity
  refine ⟨_, u, rescale u c, isHalfDensity_extend hfin u 1, ?_, fun h1 => ht ?_⟩
  · rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul]
  · rw [hb, abs_of_pos ht₀, Complex.real_smul, mul_one, Complex.ofReal_eq_one] at h1
    have h2 := Real.rpow_mul ht₀.le (1 / 2) 2
    rwa [h1, one_div_mul_cancel two_ne_zero, Real.rpow_one, Real.one_rpow] at h2

/-- A product of two non-zero spaces has a basis with a vector on neither axis. -/
theorem exists_notMem_axes {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] [Nontrivial V₁] [Nontrivial V₂] :
    ∃ (b : Basis (Fin (finrank ℝ (V₁ × V₂))) ℝ (V₁ × V₂)) (i : Fin (finrank ℝ (V₁ × V₂))),
      (b i).1 ≠ 0 ∧ (b i).2 ≠ 0 := by
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  have hv : LinearIndepOn ℝ id {(v₁, v₂)} :=
    (linearIndepOn_singleton_iff ℝ).2 fun h => hv₁ (congrArg Prod.fst h)
  set b := Basis.extend hv
  have : Finite (hv.extend (subset_univ _)) := Module.Finite.finite_basis b
  have : Fintype (hv.extend (subset_univ _)) := Fintype.ofFinite _
  have hc : Fintype.card (hv.extend (subset_univ _)) = finrank ℝ (V₁ × V₂) :=
    (finrank_eq_card_basis b).symm
  refine ⟨b.reindex (Fintype.equivFinOfCardEq hc), Fintype.equivFinOfCardEq hc
    ⟨(v₁, v₂), hv.subset_extend _ rfl⟩, ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.extend_apply_self]
  exact ⟨hv₁, hv₂⟩

end FurtherNotions.GluedState
