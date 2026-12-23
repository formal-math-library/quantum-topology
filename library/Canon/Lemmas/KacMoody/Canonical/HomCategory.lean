/-
The graded categories of 1-morphisms of the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.Bicategory.PresentedGraded
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# The graded categories of 1-morphisms of `U`

The homogeneous parts of the 2-morphisms between the 1-morphisms from `λ` to `μ` are subspaces
that compose by adding degrees and vanish in low degrees.

* `KacMoody.U.degreeSubmodule`: the homogeneous parts as subspaces.
* `KacMoody.U.comp_mem_degreeSubmodule`, `KacMoody.U.exists_forall_degreeSubmodule_eq_bot`: the
  two properties.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X} {h : I → X →+ ℤ}

/-- The subspace of the 2-morphisms of degree `n` between two 1-morphisms of `U`. -/
def U.degreeSubmodule [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    {a b : U k α h Q c} (f g : a ⟶ b) (n : ℤ) : Submodule k (f ⟶ g) where
  toAddSubmonoid := ((U.grading k α h Q c C hα hQ0 hQ).deg f g n).toAddSubmonoid
  smul_mem' r _ hx := U.smul_mem_grading_deg C hα hQ0 hQ r hx

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
    [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- Composition adds the degrees. -/
theorem U.comp_mem_degreeSubmodule {a b : U k α h Q c} {f g g' : a ⟶ b} {m n : ℤ} {x : f ⟶ g}
    {y : g ⟶ g'} (hx : x ∈ U.degreeSubmodule C hα hQ0 hQ f g m)
    (hy : y ∈ U.degreeSubmodule C hα hQ0 hQ g g' n) :
    x ≫ y ∈ U.degreeSubmodule C hα hQ0 hQ f g' (m + n) :=
  (U.grading k α h Q c C hα hQ0 hQ).comp_mem hx hy

/-- The degrees of the 2-morphisms between two 1-morphisms are bounded below. -/
theorem U.exists_forall_degreeSubmodule_eq_bot
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    {a b : U k α h Q c} (f g : a ⟶ b) :
    ∃ N : ℤ, ∀ n < N, U.degreeSubmodule C hα hQ0 hQ f g n = ⊥ := by
  obtain ⟨N, hN⟩ := (U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)).1 f g
  refine ⟨N, fun n hn => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  have hx' : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg f g n := hx
  rwa [hN n hn, AddSubgroup.mem_bot] at hx'

end KacMoody
