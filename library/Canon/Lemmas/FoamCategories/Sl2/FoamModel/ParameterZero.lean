/-
Foams with vanishing parameter are foams modulo the parameter.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.CentralRelation
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation

/-!
# Foams modulo the parameter

The parameter is central, so what vanishes when the parameter is set equal to zero is a multiple
of the parameter up to the relations of foams. With the model this shows that the foams with
vanishing parameter between empty ladders do not collapse.

* `FoamCat.Sl2.mem_paramMultiples_of_mem_ideal`: the zero ideal consists of multiples of the
  parameter.
* `FoamCat.Sl2.Colouring.smul_one_notMem_relationsZero`: the empty foam has no torsion.
-/

noncomputable section

namespace FoamCat.Sl2

open PresentedBicategory

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {c : Cell m}

/-- The parameter on the upper end of the word `u`. -/
def paramAt (x : Option (Labels m)) (u : List (Rung m)) : Cell m :=
  whisk ℤ u [] (foamCell x [] .param [])

/-- The parameter is an endomorphism of every ladder. -/
theorem paramAt_mem : paramAt x u ∈ foamCells x u u := by
  have h := whisk_left_mem_cells u (foamCell_mem_cells (x := x) [] (Piece.param : Piece m _ _) [])
  simp only [Piece.dom, Piece.cod, List.append_nil] at h
  exact h

/-- The combinations that are multiples of the parameter up to relations. -/
def paramMultiples (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  (foamCells x u v).map (LinearMap.mulLeft ℤ (paramAt x u)) ⊔ foamIdeal x u v

/-- The parameter moves past a rung. -/
theorem paramAt_rung_mem (l : Rung m) (x : Option (Labels m)) :
    paramAt x [l] - whisk ℤ [] [l] (foamCell (l.act x) [] .param []) ∈ foamIdeal x [l] [l] := by
  have e : paramAt x [l] = foamCell x [l] .param [] := by
    simpa [paramAt] using whisk_foamCell (x := x) [l] [] [] .param []
  have e' : whisk ℤ [] [l] (foamCell (l.act x) [] .param []) = foamCell x [] .param [l] :=
    whisk_foamCell (x := x) [] [l] [] .param []
  rw [e, e']
  exact mem_of_isotopy (.param_past l ·)
    (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))

/-- **What vanishes with the parameter is a multiple of the parameter.** -/
theorem mem_paramMultiples_of_mem_ideal
    (h : c ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u v) :
    c ∈ paramMultiples x u v := by
  have hζ : ∀ x : Option (Labels m), foamCell x [] .param [] ∈ foamCells x [] [] := fun x => by
    simpa [Piece.dom, Piece.cod] using foamCell_mem_cells (x := x) [] (Piece.param : Piece m _ _) []
  obtain ⟨γ, hγ, h⟩ := exists_of_mem_ideal_central hζ (fun _ _ _ _ h => h)
    (fun x l => paramAt_rung_mem l x) h
  exact sub_add_cancel c (paramAt x u * γ) ▸ add_mem (Submodule.mem_sup_right h)
    (Submodule.mem_sup_left ⟨γ, hγ, rfl⟩)

namespace Colouring

open Polynomial

/-- With vanishing parameter the empty foam over zeros and twos has no torsion, as soon as the
endomorphisms of the empty ladder are decorations. -/
theorem smul_one_notMem_relationsZero {ℓ : Labels m} (h02 : ∀ j, ℓ j ≠ 1)
    (hend : ∀ c ∈ foamCells (some ℓ) [] [], Bottom (some ℓ) c) {n : ℤ} (hn : n ≠ 0) :
    n • (1 : Cell m) ∉ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero (some ℓ) [] [] := by
  intro h
  obtain ⟨_, ⟨γ, hγ, rfl⟩, i, hi, hsum⟩ :=
    Submodule.mem_sup.1 (mem_paramMultiples_of_mem_ideal h)
  obtain ⟨f, hf⟩ := (hend γ hγ).exists_polynomial h02
  simp only [LinearMap.mulLeft_apply, paramAt, whisk_nil] at hsum
  set P := foamCell (some ℓ) [] .param [] with hPdef
  have hP : P ∈ foamCells (some ℓ) [] [] := by
    simpa [paramAt, whisk_nil] using paramAt_mem (x := some ℓ) (u := [])
  have h' := aeval_param_mem_foamIdeal_iff.1 (show
    aeval P (C n - Polynomial.X * f) ∈ foamIdeal (some ℓ) [] [] by
      rw [map_sub, map_mul, aeval_X, aeval_C,
        show algebraMap ℤ (Cell m) n = P * γ + i from
          (Algebra.algebraMap_eq_smul_one n).trans hsum.symm,
        show P * γ + i - P * aeval P f = P * (γ - aeval P f) + i by noncomm_ring]
      exact add_mem (mul_mem_ideal_of_mem_cells' hP hf) hi)
  refine hn ?_
  have e := congrArg (fun q => q.coeff 0) h'
  simpa using e

end Colouring

end FoamCat.Sl2
