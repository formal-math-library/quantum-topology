/-
Brundan's isomorphism between graded additive 2-categories.
-/
import Canon.Lemmas.FurtherTheory.Bicategory.StrictCompletion
import Canon.Lemmas.KacMoody.Brundan.Isomorphism

/-!
# Brundan's isomorphism with formal shifts and sums

The 1-morphisms of the graded additive forms of the 2-Kac–Moody algebra `A` of Rouquier and of the
2-category `U` of Khovanov and Lauda are formal sums of shifted words, and the 2-morphisms are
matrices of 2-morphisms whose degrees fit the shifts.  Brundan's isomorphism extends to them.

* `KacMoody.exists_isIsomorphism_formalSums_shifted`.
-/

universe u v w

noncomputable section

open CategoryTheory Bicategory FurtherTheory

namespace KacMoody

attribute [local instance] FormalSums.bicategory

/-- **Brundan's isomorphism of graded additive 2-categories.**  The isomorphism `Φ` between the
2-Kac–Moody algebra `A` and the 2-category `U` extends to an isomorphism between the 2-categories
of formal sums of shifted 1-morphisms.  The scalars `c` are compatible with `Q` by `hc`
(`KacMoody.isBubbleCompatible_of_scalars`). -/
theorem exists_isIsomorphism_formalSums_shifted
    {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (k : Type w) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (c : X → I → kˣ)
    (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    [Fact (IsBubbleCompatible α h Q c)]
    [gA : Grading (A k α h Q)] (hA : gA = A.grading k α h Q C hα hQ₀ hQ)
    [gU : Grading (U k α h Q c)] (hU : gU = U.grading k α h Q c C hα hQ₀ hQ) :
    ∃ (Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c))
      (hdeg : ∀ {a b : A k α h Q} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
        η ∈ Grading.deg f g n → Φ.map₂ η ∈ Grading.deg (Φ.map f) (Φ.map g) n)
      (hadd : ∀ {a b : Shifted (A k α h Q)} {f g : a ⟶ b} (η θ : f ⟶ g),
        (strictShifted hdeg).map₂ (η + θ) =
          (strictShifted hdeg).map₂ η + (strictShifted hdeg).map₂ θ),
      (strictFormalSums hadd).IsIsomorphism ∧
      (∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam) ∧
      (∀ (i : I) (lam : X),
        HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
        HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
        HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam)) ∧
      ∀ (i j : I) (lam : X),
        HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam) := by
  subst hA hU
  let := A.grading k α h Q C hα hQ₀ hQ
  let := U.grading k α h Q c C hα hQ₀ hQ
  refine (exists_strictPseudofunctor_bijective_of_scalars C α h hα k Q hQ₀ hQsymm hQ t ht ht₁ c
    hc).elim fun Φ H => ?_
  have hadd : ∀ {a b : A k α h Q} {f g : a ⟶ b} (η θ : f ⟶ g),
      Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ := fun η θ => by
    simpa using H.2.1 _ _ _ _ 1 η θ
  have hdeg : ∀ {a b : A k α h Q} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g},
      η ∈ Grading.deg f g n → Φ.map₂ η ∈ Grading.deg (Φ.map f) (Φ.map g) n :=
    fun {a b f g n η} hη => (H.2.2.1 a b f g n η).1 hη
  exact ⟨Φ, hdeg, fun η θ => Subtype.ext (hadd η.1 θ.1),
    isIsomorphism_strictFormalSums _ (isIsomorphism_strictShifted hdeg H.1 hadd),
    H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1⟩

end KacMoody
