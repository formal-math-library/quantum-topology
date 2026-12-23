/-
The morphism groups of the split Grothendieck category of Rouquier's 2-category are free over the
Laurent polynomials.
-/
import Canon.Lemmas.Bicategory.GradedStrictReflect
import Canon.Lemmas.KacMoody.Brundan.Isomorphism
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# The split Grothendieck category of `A` is free over the Laurent polynomials

Brundan's isomorphism is bijective on 2-morphisms, linear and keeps and reflects degrees, so the
finiteness properties of the 2-morphisms of `U` hold in Rouquier's 2-category `A`, and the
morphism groups of the split Grothendieck category of its shifted 1-morphisms are free over
`ℤ[T;T⁻¹]`.

* `KacMoody.A.free_laurent_hom_of_symm`: the freeness.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The morphisms between any two objects of the split Grothendieck category of the shifted
1-morphisms of Rouquier's 2-category `A` over a field form a free module over `ℤ[T;T⁻¹]`, for a
homogeneous symmetric matrix `Q` with zero diagonal in which the coefficient of `u ^ (-a_ij)` of
`Q_ij` is a unit and for which compatible bubble parameters exist. -/
theorem A.free_laurent_hom_of_symm (c : X → I → kˣ) [hc : Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hunit : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a b : SplitGrothendieck (Shifted (A k α h Q))) :
    letI := A.grading k α h Q C hα hQ0 hQ
    Module.Free (LaurentPolynomial ℤ) (a ⟶ b) := by
  classical
  let t : I → I → kˣ := fun i j => if hij : i = j then 1 else (hunit i j hij).unit
  have ht₁ : ∀ i, t i i = 1 := fun i => dif_pos rfl
  have ht : ∀ i j, i ≠ j →
      (Q i j).coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) = (t i j : k) :=
    fun i j hij => by simp only [t, dif_neg hij, IsUnit.unit_spec]
  have hct : ∀ lam i j, c (lam + α j) i = t i j * c lam i := fun lam i j => by
    by_cases hij : i = j
    · subst hij
      simp only [ht₁, one_mul, hc.out.1]
    · refine Units.ext ?_
      rw [Units.val_mul, ← ht i j hij, hc.out.2 lam i j hij, hα]
  obtain ⟨Φ, hiso, hlin, hdeg, -⟩ :=
    exists_strictPseudofunctor_bijective_of_scalars C α h hα k Q hQ0 hQsymm hQ t ht ht₁ c hct
  let instA : Grading (A k α h Q) := A.grading k α h Q C hα hQ0 hQ
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hU := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0 hQ
    (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm hunit) a br x hw)
  obtain ⟨hbdd, hfin⟩ := Φ.reflects_bdd_fin (k := k) hiso.2.2 hlin hdeg hU.1 hU.2
  exact @SplitGrothendieck.free_laurent_hom (A k α h Q) _ _ instA k _ _
    (fun {a b f g n} r {x} hx => PresentedBicategory.smul_mem_grading_deg
      (k := k) (f := f) (g := g) _ _ r hx) hbdd hfin a b

end KacMoody
