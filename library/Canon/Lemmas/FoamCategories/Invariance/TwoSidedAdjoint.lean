/-
The two adjunctions of a letter with the cap and the cup of an inner region as counit and unit.
-/
import Canon.Lemmas.KacMoody.Brundan.Assembly
import Canon.KacMoody.Grading

/-!
# `E_i` arriving at a weight is a left adjoint

For a weight `ν` the 1-morphism `E_i` arriving at `ν` has `F_i` leaving `ν` as right adjoint,
the cap `ε_{i,ν}` being the counit and the unit a cup whose degree is recorded.

## Main results

* `FoamCat.exists_adjunction_counit`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- `E_i` arriving at `ν` is left adjoint to `F_i` by the cap at `ν` and a cup of degree
`d_i (⟨h_i, ν⟩ - 1)`. -/
theorem exists_adjunction_counit (i : I) (nu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ adj : U.E k α h Q c i (nu - α i) nu (sub_add_cancel nu (α i)) ⊣
        U.F k α h Q c i nu (nu - α i) rfl,
      adj.counit = U.counit k α h Q c i nu ∧
      adj.unit ∈ Grading.deg _ _ ((C.d i : ℤ) * (h i nu - 1)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hη : gen k α (nu - α i) [] (Gen.unit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) (nu - α i) [] ([(-1, i)] ++ [(1, i)]) :=
    gen_unit_mem_cells (nu - α i) [] i []
  have hε : gen k α nu [] (Gen.counit i) [] ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) nu ([(1, i)] ++ [(-1, i)]) [] :=
    gen_counit_mem_cells nu [] i []
  have h1 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
    (a := nu - α i) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α (nu - α i) [(1, i)] (Gen.unit i) [] *
      gen k α (nu - α i) [] (Gen.counit i) [(1, i)] - 1)
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
    (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))
  have h2 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod)
    (a := nu) (x := [(-1, i)]) (y := [(-1, i)])
    (ρ := gen k α nu [] (Gen.unit i) [(-1, i)] * gen k α nu [(-1, i)] (Gen.counit i) [] - 1)
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
    (coreRel_subset_cells Q _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨i, rfl, rfl, rfl⟩)))))))))
  refine ⟨adjunctionOfCells _ _ (gen k α (nu - α i) [] (Gen.unit i) [])
    (gen k α nu [] (Gen.counit i) []) hη hε ?_ ?_, (U.counit_eq_cell k α h Q c i nu).symm, ?_⟩
  · simp [gen, wordAct, act, sub_add_cancel] at h1
    simpa [gen, wordAct, act, sub_add_cancel, U.E, Presented.E, homMk, U.obj] using h1
  · simp [gen, wordAct, act, ← sub_eq_add_neg] at h2
    simpa [gen, wordAct, act, ← sub_eq_add_neg, U.F, Presented.F, homMk, U.obj] using h2
  · refine mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
      (gen_unit_mem_homogeneousPart C h (leftDeg C h) (nu - α i) [] i []) ?_)
    simp only [wordAct_nil, map_sub, hα, C.cartan_diag]
    ring

end FoamCat
