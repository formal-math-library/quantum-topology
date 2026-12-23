import Canon.Lemmas.Lescop.BorromeanTopSum
import Canon.Lemmas.Lescop.ClosurePotential
import Canon.Lemmas.Braid.ClosureComponents
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lescop's coefficient of the Borromean rings

The closure of the braid `(σ₀⁻¹ σ₁)³` is the standard diagram of the Borromean rings. Its
potential polynomial is the product of the `x - x⁻¹` over the three components, so Lescop's
coefficient `ζ` is `1`: the sign of the multivariable Alexander function of a link with three
components is `+`, and a sign change of one crossing would be seen.

## Main results

* `Lescop.mixedDerivative_prod_sub_inv`: the product of the `x - x⁻¹` has mixed derivative `1`.
* `Lescop.exists_isZeta_borromeanWord`: a link with that diagram has `ζ = 1`.
-/

open Braid Matrix Diagram
open scoped Manifold

namespace Lescop

/-- The product of the `x - x⁻¹` over all the variables has mixed derivative `1`. -/
theorem mixedDerivative_prod_sub_inv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    mixedDerivative (∏ i : ι, (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ) -
      AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) (1 : ℤ))) = 1 := by
  have hadd : ∀ P Q : AddMonoidAlgebra ℤ (ι → ℤ),
      mixedDerivative (P + Q) = mixedDerivative P + mixedDerivative Q := fun P Q => by
    rw [mixedDerivative, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
      (by intros; push_cast; ring)]
    rfl
  have hsum : ∀ (S : Finset (Finset ι)) (f : Finset ι → AddMonoidAlgebra ℤ (ι → ℤ)),
      mixedDerivative (∑ t ∈ S, f t) = ∑ t ∈ S, mixedDerivative (f t) := fun S f =>
    map_sum (AddMonoidHom.mk' mixedDerivative hadd) f S
  rw [Finset.prod_sub, hsum]
  have key : ∀ t : Finset ι, mixedDerivative (((-1) ^ t.card *
      ∏ i ∈ Finset.univ \ t, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ)) *
        ∏ i ∈ t, AddMonoidAlgebra.single (-Pi.single i (1 : ℤ)) (1 : ℤ)) =
      (1 / 2) ^ Fintype.card ι := fun t => by
    have hv : ∀ j, ((∑ i ∈ Finset.univ \ t, Pi.single i (1 : ℤ)) +
        ∑ i ∈ t, -Pi.single i (1 : ℤ) : ι → ℤ) j = if j ∈ t then -1 else 1 := fun j => by
      by_cases h : j ∈ t <;> simp [Finset.sum_apply, Pi.single_apply, h]
    rw [mul_assoc, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.prod_single,
      AddMonoidAlgebra.single_mul_single, Finset.prod_const_one, Finset.prod_const_one, mul_one]
    have hc : (-1 : AddMonoidAlgebra ℤ (ι → ℤ)) ^ t.card =
        AddMonoidAlgebra.single 0 ((-1) ^ t.card) := by
      rcases neg_one_pow_eq_or ℤ t.card with h | h <;>
        simp [← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def, h] at *
    rw [hc, AddMonoidAlgebra.single_mul_single, zero_add, mul_one, mixedDerivative,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp_rw [hv, apply_ite (Int.cast : ℤ → ℚ), ite_div, Int.cast_neg, Int.cast_one]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.card_compl_add_card t, pow_add, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff]
    push_cast
    rw [neg_div, neg_pow (1 / 2 : ℚ), ← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
    ring
  rw [Finset.sum_congr rfl fun t _ => key t, Finset.sum_const, Finset.card_powerset,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
  norm_num

/-- **The potential polynomial of the Borromean diagram.** -/
theorem isPotentialPolynomial_borromeanWord :
    IsPotentialPolynomial (closureDiagram borromeanWord) (closureOrientation borromeanWord)
      (∏ a, ((componentVariable (closureDiagram borromeanWord) a :
          AddMonoidAlgebra ℤ ((closureDiagram borromeanWord).Component → ℤ)) -
        ((componentVariable (closureDiagram borromeanWord) a)⁻¹ :
          (AddMonoidAlgebra ℤ ((closureDiagram borromeanWord).Component → ℤ))ˣ))) := by
  have h3 : Fintype.card (closureDiagram borromeanWord).Component = 3 := by decide +kernel
  obtain ⟨P, lab, hP, hsurj, -, h⟩ := exists_closurePotential borromeanWord (by omega)
  have hlab : Function.Bijective lab :=
    (Fintype.bijective_iff_surjective_and_card lab).2 ⟨hsurj, by rw [Fintype.card_fin, h3]⟩
  convert hP using 1
  symm
  let X := fun q : Fin (2 + 1) => componentVariable (closureDiagram borromeanWord) (lab q)
  let S := AddMonoidAlgebra ℤ ((closureDiagram borromeanWord).Component → ℤ)
  let f := algebraMap S (FractionRing S)
  refine mul_right_cancel₀ (componentVariable_sub_inv_ne_zero _ (lab (Fin.last 2))) (h.trans ?_)
  apply IsFractionRing.injective S (FractionRing S)
  change f (topSum borromeanWord X (Fin.last 2)) = f _
  rw [map_topSum, show (fun q => (X q).map f.toMonoidHom) =
      ![(X 0).map f.toMonoidHom, (X 1).map f.toMonoidHom, (X 2).map f.toMonoidHom] from
      funext fun q => by fin_cases q <;> rfl]
  refine (topSum_borromeanWord _ _ _).trans ?_
  rw [map_mul, ← Equiv.prod_comp (Equiv.ofBijective lab hlab), Fin.prod_univ_three, map_mul,
    map_mul, map_sub, map_sub, map_sub, map_sub]
  rfl

/-- **The Borromean rings have `ζ = 1`**: some link has the diagram, and each such link has this
coefficient. -/
theorem exists_isZeta_borromeanWord :
    (∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord) L) ∧
    ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord) L →
        IsZeta L 1 := by
  refine ⟨?_, fun L hL => ⟨_, _, hL, Or.inr ⟨by norm_num, _,
    isPotentialPolynomial_borromeanWord, ?_⟩⟩⟩
  · obtain ⟨K, hK⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (k := 3) borromeanWord
      (by decide +kernel)
    exact ⟨_, hK.isDiagramOf.toSphere⟩
  · classical
    rw [show ((-1 : ℚ) ^ (3 - 1)) = 1 by norm_num, one_mul]
    exact (mixedDerivative_prod_sub_inv _).symm

end Lescop
