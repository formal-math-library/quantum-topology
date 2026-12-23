/-
A lasagna algebra for `N = 1` with classes in nonpositive quantum degrees.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The product algebra in nonpositive quantum degrees

For `N = 1` the module of every link can be taken free of rank one in each bidegree of even
homological degree and quantum degree at most `0`, and zero in the others, with every diagram
multiplying its labels.  The round unknot then has classes below the degree of the dots and none
above it.

## Main definitions

* `Lasagna.NonposTheory.part R p`: the submodule of `R` in bidegree `p`.
* `Lasagna.NonposTheory.nonposTheory R`: the lasagna algebra.
-/

open scoped DirectSum Manifold

noncomputable section

namespace Lasagna.NonposTheory

variable (R : Type) [CommRing R]

/-- All of `R` in even homological and nonpositive quantum degree, and zero elsewhere. -/
def part (p : ℤ × ℤ) : Submodule R R := if Even p.1 ∧ p.2 ≤ 0 then ⊤ else ⊥

variable {R} {ι : Type} [Fintype ι]

theorem mem_part_of_nonpos {p : ℤ × ℤ} (h : Even p.1) (hp : p.2 ≤ 0) (r : R) : r ∈ part R p := by
  simp [part, hp, h]

theorem eq_zero_of_not {p : ℤ × ℤ} (hp : ¬(Even p.1 ∧ p.2 ≤ 0)) (x : part R p) : (x : R) = 0 := by
  have := x.2
  simpa [part, hp] using this

/-- A product of elements of the parts lies in the part of the sum. -/
theorem prod_mem_part {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i)
    (v : ∀ i, part R (d i)) : ∏ i, (v i : R) ∈ part R q := by
  by_cases h : ∀ i, Even (d i).1 ∧ (d i).2 ≤ 0
  · refine mem_part_of_nonpos ?_ ?_ _
    · rw [hq, Prod.fst_sum]
      exact Finset.even_sum _ fun i _ => (h i).1
    · rw [hq, Prod.snd_sum]
      exact Finset.sum_nonpos fun i _ => (h i).2
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (eq_zero_of_not hi (v i))]
    exact zero_mem _

/-- Elements of equal value, in one bidegree unless that value is zero, are equal in the sum. -/
theorem of_eq_of_coe_eq {a b : ℤ × ℤ} {x : part R a} {y : part R b} (h : (x : R) = y)
    (hab : (y : R) ≠ 0 → a = b) :
    DirectSum.of (fun p => part R p) a x = DirectSum.of (fun p => part R p) b y := by
  by_cases hy : (y : R) = 0
  · rw [show x = 0 from Subtype.ext (h.trans hy), show y = 0 from Subtype.ext hy, map_zero,
      map_zero]
  · obtain rfl := hab hy
    rw [Subtype.ext h]

/-- Elements that are equal in the sum have equal values, in one bidegree unless zero. -/
theorem coe_eq_of_of_eq {a b : ℤ × ℤ} {x : part R a} {y : part R b}
    (h : DirectSum.of (fun p => part R p) a x = DirectSum.of (fun p => part R p) b y) :
    (x : R) = y ∧ ((y : R) ≠ 0 → a = b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨congrArg Subtype.val (DirectSum.of_injective (β := fun p => part R p) a h),
      fun _ => rfl⟩
  · have ha := congrArg (fun z : ⨁ p, part R p => (z a : R)) h
    have hb := congrArg (fun z : ⨁ p, part R p => (z b : R)) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hab,
      DirectSum.of_eq_of_ne _ _ _ hab.symm, ZeroMemClass.coe_zero] at ha hb
    exact ⟨ha.trans hb, fun hy => absurd hb.symm hy⟩

/-- With `N = 1` the bidegree of a surface is the sum of those of the labels. -/
theorem degree_one (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (d : ι → ℤ × ℤ) :
    S.degree 1 d = ∑ i, d i := by
  simp [Surface.degree, Prod.ext_iff]

variable (R)

/-- The product of labels, with values in the part of the sum of their bidegrees. -/
def product {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i) :
    MultilinearMap R (fun i => part R (d i)) (part R q) :=
  (((MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i => (part R (d i)).subtype).codRestrict
    (part R q) fun v => prod_mem_part hq v)

theorem coe_product {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i)
    (v : ∀ i, part R (d i)) : (product R hq v : R) = ∏ i, (v i : R) := rfl

/-- Rank one in each bidegree of even homological and nonpositive quantum degree on every link, with
multiplication as the value of every diagram, for `N = 1`. -/
def nonposTheory : Theory.{0} R 1 where
  space _ p := ModuleCat.of R (part R p)
  transport _ _ _ _ _ p := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := product R (degree_one D.surface d)
  evaluate_isotopic' := by
    intro ι _ _ L T D D' _ d v
    exact of_eq_of_coe_eq rfl fun _ => (degree_one _ d).trans (degree_one _ d).symm
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    have hv := fun i => coe_eq_of_of_eq (h i)
    by_cases hd : ∀ i, Even (d i).1 ∧ (d i).2 ≤ 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 := eq_zero_of_not hi (v i)
      have hz : product R (degree_one D.surface d) v = 0 :=
        Subtype.ext (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hz' : product R (degree_one D'.surface d') v' = 0 :=
        Subtype.ext (Finset.prod_eq_zero (Finset.mem_univ (e i)) ((hv i).1.trans h0))
      show DirectSum.of (fun p => part R p) _ (product R (degree_one D'.surface d') v') =
        _ • DirectSum.of (fun p => part R p) _ (product R (degree_one D.surface d) v)
      rw [hz, hz', map_zero, map_zero, smul_zero]
    rw [koszulSign_eq_one fun i j _ _ => (hd i).1.mul_right _, Units.val_one, one_smul]
    have hp : ∏ i, (v' i : part R (d' i)).1 = ∏ i, (v i : part R (d i)).1 :=
      (e.prod_comp fun i => (v' i : part R (d' i)).1).symm.trans
        (Finset.prod_congr rfl fun i _ => (hv i).1)
    refine of_eq_of_coe_eq hp fun hne => ?_
    rw [degree_one, degree_one]
    exact (e.sum_comp d').symm.trans (Finset.sum_congr rfl fun i _ => (hv i).2 fun hi =>
      hne (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  evaluate_radial' := by
    intro K D _ p x
    exact of_eq_of_coe_eq ((coe_product R _ _).trans (Fintype.prod_unique _))
      fun _ => (degree_one _ _).trans (Fintype.sum_unique _)
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D _ d₁ d₂ v₁ v₂
    refine of_eq_of_coe_eq ?_ fun _ => ?_
    · erw [coe_product, coe_product, Fintype.prod_sum_type, Fintype.prod_option]
      rfl
    rw [degree_one, degree_one, Fintype.sum_sum_type, Fintype.sum_option]
    simp [degree_one]

end Lasagna.NonposTheory

end
