/-
Freeness over the Laurent polynomials of the split Grothendieck category of the 2-category `U`
of Khovanov and Lauda, from bounds on its graded spaces of 2-morphisms.
-/
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.ShiftedKrullSchmidt

/-!
# The split Grothendieck category of `U` is free over the Laurent polynomials

The homogeneous parts of the 2-morphisms of a presented 2-category, graded by the degrees of
its generators, are stable under the scalars.  For the 2-category `U` of Khovanov and Lauda
over a field this reduces the freeness over `ℤ[T;T⁻¹]` of the morphism groups of the split
Grothendieck category of its shifted 1-morphisms to two properties of its graded spaces of
2-morphisms: the degrees are bounded below, and each homogeneous part is finite-dimensional
modulo the 2-morphisms divisible by an endomorphism of positive degree of an identity
1-morphism (a closed diagram in the leftmost region).

## Main results

* `PresentedBicategory.smul_mem_grading_deg`, `KacMoody.U.smul_mem_grading_deg`: stability of
  the homogeneous parts under the scalars.
* `KacMoody.U.free_laurent_hom`: the reduction.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace PresentedBicategory

variable {X : Type*} {L : Type*} {G : Type*}
variable {k : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
variable {R : X → List L → List L → Set (PreCell k L G)}

/-- The homogeneous parts of the grading of a presented 2-category by the degrees of its
generators are stable under the scalars. -/
theorem smul_mem_grading_deg (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)
    {a b : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g}
    (hx : x ∈ (grading gdeg hR).deg f g n) : r • x ∈ (grading gdeg hR).deg f g n :=
  (Hom₂.degree gdeg R a.as f.1 g.1 n).smul_mem r hx

end PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- The homogeneous parts of the 2-morphisms of the 2-category `U` of Khovanov and Lauda are
stable under the scalars. -/
theorem U.smul_mem_grading_deg [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {a b : U k α h Q c} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g}
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n) :
    r • x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n :=
  PresentedBicategory.smul_mem_grading_deg _ _ r hx

/-- **The split Grothendieck category of `U` is free over the Laurent polynomials**, given the
two finiteness properties of the graded 2-morphism spaces of `U` over a field: for all
1-morphisms `f` and `g` the degrees of the 2-morphisms `f ⟶ g` are bounded below, and for every
degree `n` there is a finite set `S` of 2-morphisms such that every 2-morphism `f ⟶ g` of
degree `n` is a linear combination of `S` up to a sum of 2-morphisms
`(λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η` with `π` an endomorphism of positive degree of the
identity 1-morphism.  Then the morphisms between any two objects of the split Grothendieck
category of the shifted 1-morphisms of `U` form a free module over `ℤ[T;T⁻¹]`. -/
theorem U.free_laurent_hom [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hbdd : ∀ {a b : U k α h Q c} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N,
      (U.grading k α h Q c C hα hQ0 hQ).deg f g n = ⊥)
    (hfin : ∀ {a b : U k α h Q c} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n,
        ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
          x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
            0 < m ∧ π ∈ (U.grading k α h Q c C hα hQ0 hQ).deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})
    (a b : SplitGrothendieck (Shifted (U k α h Q c))) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Module.Free (LaurentPolynomial ℤ) (a ⟶ b) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  SplitGrothendieck.free_laurent_hom k (U.smul_mem_grading_deg C hα hQ0 hQ) hbdd hfin a b

end KacMoody
