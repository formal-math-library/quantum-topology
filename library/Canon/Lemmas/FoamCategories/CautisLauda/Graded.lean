/-
The comparison with the diagrams of Cautis and Lauda is graded and linear.
-/
import Canon.Lemmas.FoamCategories.CautisLauda.Comparison
import Canon.Lemmas.FoamCategories.CautisLauda.Degree

/-!
# The comparison with the diagrams of Cautis and Lauda is graded and linear
-/

universe u v w

open CategoryTheory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat.CautisLauda

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {t : I → I → kˣ} {c : X → I → kˣ}

/-- The degree of a generator of `KacMoody.U` is the degree of its piece. -/
theorem deg_ofGen (C : CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hd : ∀ i, C.d i = 1)
    (g : Gen I X (LeftGen I X)) : deg α h (ofGen g) = Gen.deg C h (leftDeg C h) g := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
    simp [ofGen, deg, Gen.deg, leftDeg, hd, hα]

variable [Fact (IsBubbleCompatible α h Q c)] (hF : Fits α h Q t)
  (ht : ∀ i j, i ≠ j → (Q i j).coeff (Finsupp.single 0 (-h i (α j)).toNat) = (t i j : k))

/-- The 2-functor to the diagrams of Cautis and Lauda keeps degrees. -/
theorem functor_map₂_mem_deg (C : CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hd : ∀ i, C.d i = 1)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {a b : U k α h Q c} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (hη : η ∈ (U.grading k α h Q c C hα hF.zero hQ).deg f g n) :
    (functor hF ht).map₂ η ∈
      (grading t hF.toIsSimplyLaced).deg ((functor hF ht).map f) ((functor hF ht).map g) n := by
  refine substFunctor_map₂_mem_deg (gdeg := Gen.deg C h (leftDeg C h)) (gdeg' := deg α h) _ _ _
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hF.zero lam x y)
      (extendedRel_homogeneous hα c lam x y))
    (fun _ _ _ _ hr _ => hr.elim fun _ hr => hr.elim fun _ hr =>
      hr.2 ▸ hr.1.homogeneous hF.toIsSimplyLaced) (fun g => ?_) hη
  rw [← deg_ofGen C hα hd g]
  simpa [draw, Checks.CautisLauda.scaled, incl] using
    ι_mem_homogeneousPart (k := k) (gdeg := deg α h)
      (([] : List (Letter I)), ofGen g, ([] : List (Letter I)))

/-- The 2-functor to the diagrams of Cautis and Lauda is linear. -/
theorem functor_map₂_smul_add {a b : U k α h Q c} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (functor hF ht).map₂ (r • η + θ) = r • (functor hF ht).map₂ η + (functor hF ht).map₂ θ :=
  substFunctor_map₂_smul_add _ _ _ r η θ

end FoamCat.CautisLauda
