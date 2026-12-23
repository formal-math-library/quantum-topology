/-
The second duality of the Kac–Moody 2-category, with shifts.
-/
import Canon.Bicategory.Presented.Graded
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.ShiftedAdjunction
import Canon.Lemmas.KacMoody.Brundan.Assembly
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# `F_i` without shift is left dual to a shift of `E_i`

In the 2-category of shifted 1-morphisms of `KacMoody.U` the 1-morphism `F_i 1_λ` without shift
is left dual to `E_i 1_{λ - α_i}` with the shift `d_i (⟨h_i, λ⟩ - 1)`, by the second duality. A
pseudofunctor to categories carries this duality to an adjunction.

## Main statements

* `KacMoody.U.nonempty_adjunction_map_shift`: the adjunction.
-/

universe u v w v' u'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- Under a pseudofunctor on shifted 1-morphisms `F_i` without shift is left adjoint to the shift
of `E_i` by `d_i (⟨h_i, λ⟩ - 1)`. -/
theorem nonempty_adjunction_map_shift (i : I) {lam mu : X} (hw : lam - α i = mu)
    (hw' : mu + α i = lam) :
    letI := U.grading k α h Q c C hα hQ₀ hQ
    ∀ Φ : Pseudofunctor (Shifted (U k α h Q c)) Cat.{v', u'},
      Nonempty ((Φ.map (Shifted.shift (U.F k α h Q c i lam mu hw) 0)).toFunctor ⊣
        (Φ.map (Shifted.shift (U.E k α h Q c i mu lam hw')
          ((C.d i : ℤ) * (h i lam - 1)))).toFunctor) := by
  let _ := U.grading k α h Q c C hα hQ₀ hQ
  intro Φ
  obtain rfl : lam = mu + α i := hw'.symm
  have hη : gen k α (mu + α i) [] (Gen.lunit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (mu + α i) [] ([(1, i)] ++ [(-1, i)]) :=
    gen_lunit_mem_cells (mu + α i) [] i []
  have hε : gen k α mu [] (Gen.lcounit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) mu ([(-1, i)] ++ [(1, i)]) [] :=
    gen_lcounit_mem_cells mu [] i []
  have h1 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (a := mu + α i) (x := [(-1, i)]) (y := [(-1, i)])
    (ρ := gen k α (mu + α i) [(-1, i)] (Gen.lunit i) [] *
      gen k α (mu + α i) [] (Gen.lcounit i) [(-1, i)] - 1)
    (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    (extendedRel_subset_cells h c _ _ _ (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  have h2 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (a := mu) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α mu [] (Gen.lunit i) [(1, i)] * gen k α mu [(1, i)] (Gen.lcounit i) [] - 1)
    (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    (extendedRel_subset_cells h c _ _ _ (Or.inl ⟨i, rfl, rfl, rfl⟩))
  let adj : U.F k α h Q c i (mu + α i) mu hw ⊣ U.E k α h Q c i mu (mu + α i) hw' :=
    adjunctionOfCells _ _ (gen k α (mu + α i) [] (Gen.lunit i) [])
      (gen k α mu [] (Gen.lcounit i) []) hη hε
      (by simpa [gen, wordAct, homMk, U.E, U.F, U.obj] using h1)
      (by simpa [gen, wordAct, homMk, U.E, U.F, U.obj] using h2)
  refine ⟨CategoryTheory.Adjunction.ofCat (Φ.mapAdjunction
    (Shifted.adjunction adj (n := -((C.d i : ℤ) * (h i (mu + α i) - 1))) ?_ ?_
      (s := 0) (t := (C.d i : ℤ) * (h i (mu + α i) - 1)) (by ring)))⟩
  · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
      ⟨_, hη, mem_homogeneousPart_of_eq (gen_lunit_mem_homogeneousPart (mu + α i) [] i []) ?_, rfl⟩
    simp only [wordAct_nil]
    ring
  · refine (mem_grading_deg_iff (Gen.deg C h (leftDeg C h)) _).2
      ⟨_, hε, mem_homogeneousPart_of_eq (gen_lcounit_mem_homogeneousPart mu [] i []) ?_, rfl⟩
    simp only [wordAct_nil, map_add, hα, C.cartan_diag]
    ring

end KacMoody.U
