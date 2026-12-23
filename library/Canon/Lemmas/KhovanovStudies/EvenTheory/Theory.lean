/-
A lasagna algebra for three colours with classes in even bidegrees only.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.ShiftedTheory

/-!
# The product algebra in even bidegrees

For `N = 3` every diagram moves the quantum degree by the even number `-2 χ`.  So the module of
every link can be taken free of rank one in each bidegree with both entries even and zero in the
others, every diagram multiplying its labels.  The round unknot then has classes in degree `0`,
below the degree `2` of the dots, and none in degree `1 = N - 2`.

## Main definitions

* `KhovanovStudies.EvenTheory.part R p`: the submodule of `R` in bidegree `p`.
* `KhovanovStudies.EvenTheory.evenTheory R`: the lasagna algebra.
-/

open scoped DirectSum Manifold
open Lasagna

noncomputable section

namespace KhovanovStudies.EvenTheory

variable (R : Type) [CommRing R]

/-- All of `R` where both degrees are even, and zero elsewhere. -/
def part (p : ℤ × ℤ) : Submodule R R := if Even p.1 ∧ Even p.2 then ⊤ else ⊥

variable {R} {ι : Type} [Fintype ι]

/-- Every element lies in the parts of even bidegree. -/
theorem mem_part_of_even {p : ℤ × ℤ} (h : Even p.1) (hp : Even p.2) (r : R) : r ∈ part R p := by
  simp [part, hp, h]

/-- The other parts are zero. -/
theorem eq_zero_of_not {p : ℤ × ℤ} (hp : ¬(Even p.1 ∧ Even p.2)) (x : part R p) :
    (x : R) = 0 := by
  have := x.2
  simpa [part, hp] using this

/-- A product of elements of the parts lies in the part of the moved sum. -/
theorem prod_mem_part (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) {d : ι → ℤ × ℤ}
    (v : ∀ i, part R (d i)) : ∏ i, (v i : R) ∈ part R (S.degree 3 d) := by
  by_cases h : ∀ i, Even (d i).1 ∧ Even (d i).2
  · refine mem_part_of_even ?_ ?_ _
    · simpa [Surface.degree, Prod.fst_sum] using Finset.even_sum _ fun i _ => (h i).1
    · simp only [Surface.degree, Prod.snd_add, Prod.snd_sum]
      exact (Finset.even_sum _ fun i _ => (h i).2).add ((show Even (1 - ((3 : ℕ) : ℤ)) by decide).mul_right _)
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

variable (R)

/-- The product of the labels of a surface. -/
def product (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => part R (d i)) (part R (S.degree 3 d)) :=
  (((MultilinearMap.mkPiAlgebra R ι R).compLinearMap fun i => (part R (d i)).subtype).codRestrict
    (part R (S.degree 3 d)) fun v => prod_mem_part S v)

/-- The value of the product. -/
theorem coe_product (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) {d : ι → ℤ × ℤ}
    (v : ∀ i, part R (d i)) : (product R S d v : R) = ∏ i, (v i : R) := rfl

open AlgebraicTopology in
/-- Rank one in each even bidegree on every link, with multiplication as the value of every
diagram, for `N = 3`. -/
def evenTheory : Theory.{0} R 3 where
  space _ p := ModuleCat.of R (part R p)
  transport _ _ _ _ _ p := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := product R D.surface d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    obtain ⟨-, F, -, -, -, -, hcar, -⟩ := h
    have e : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
      eulerCharacteristic_eq_of_homeomorph
        (((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hcar))
    exact of_eq_of_coe_eq rfl fun _ => by simp only [Surface.degree, e]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    have hv := fun i => coe_eq_of_of_eq (h i)
    by_cases hd : ∀ i, Even (d i).1 ∧ Even (d i).2
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 := eq_zero_of_not hi (v i)
      have hz : product R D.surface d v = 0 :=
        Subtype.ext (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hz' : product R D'.surface d' v' = 0 :=
        Subtype.ext (Finset.prod_eq_zero (Finset.mem_univ (e i)) ((hv i).1.trans h0))
      show DirectSum.of (fun p => part R p) _ (product R D'.surface d' v') =
        _ • DirectSum.of (fun p => part R p) _ (product R D.surface d v)
      rw [hz, hz', map_zero, map_zero, smul_zero]
    rw [koszulSign_eq_one fun i j _ _ => (hd i).1.mul_right _, Units.val_one, one_smul]
    have hp : ∏ i, (v' i : part R (d' i)).1 = ∏ i, (v i : part R (d i)).1 :=
      (e.prod_comp fun i => (v' i : part R (d' i)).1).symm.trans
        (Finset.prod_congr rfl fun i _ => (hv i).1)
    refine of_eq_of_coe_eq hp fun hne => ?_
    have hs : ∑ i, d' i = ∑ i, d i := (e.sum_comp d').symm.trans
      (Finset.sum_congr rfl fun i _ => (hv i).2 fun hi =>
        hne (Finset.prod_eq_zero (Finset.mem_univ i) hi))
    have he : eulerCharacteristic D.surface.carrier = eulerCharacteristic D'.surface.carrier :=
      eulerCharacteristic_eq_of_homeomorph
        ((f.toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hG.1))
    simp only [Surface.degree, hs, he]
  evaluate_radial' := by
    intro K D hD p x
    refine of_eq_of_coe_eq ((coe_product R _ _).trans (Fintype.prod_unique _)) fun _ => ?_
    simp [Surface.degree, Lasagna.ShiftedTheory.eulerCharacteristic_of_isRadial hD]
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D h d₁ d₂ v₁ v₂
    refine of_eq_of_coe_eq ?_ fun _ => ?_
    · erw [coe_product, coe_product, Fintype.prod_sum_type, Fintype.prod_option]
      rfl
    simp only [Surface.degree,
      Lasagna.ShiftedTheory.eulerCharacteristic_insertion D₁ D₂ D h, Fintype.sum_sum_type,
      Fintype.sum_option, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
      mul_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    constructor <;> ring

end KhovanovStudies.EvenTheory

end
