/-
A type D structure that represents a solid torus.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Resolutions
import Canon.Lemmas.BorderedFloer.CountModule.Module
import Canon.Lemmas.BorderedFloer.DiagonalTorus.AllStructures
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Canon.Lemmas.FurtherTheory.BorderedPairing.DiagonalRepresents

/-!
# The type D structure of a solid torus

The diagonal diagram has the same counts of curves for every structure split near the puncture: the
two short chords in the sectors of its triangles lead from the first generator to the second, once
each.  So one type D structure serves every structure, and it represents the solid torus of the
diagram.

## Main results

* `BorderedFloer.DiagonalCells.typeDCoefficient_start_finish`: the coefficient of the second
  generator in `δ¹` of the first.
* `BorderedFloer.SolidModel.exists_isTypeDRepresentative_slopeOne`: the type D structure.
-/

open Set HeegaardFloer BorderedFloer.MatchedAlgebra
open BorderedFloer.AnalyticDiagramTest (torusCircle diagonalTorus)
open BorderedFloer.TriangleCurve (start finish structureFamily structureFamily_mem)
open BorderedFloer.DiagonalCounts (start_ne_finish occupied_eq generator_eq)
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer

/-- The differential of the element of a chord between neighbouring points vanishes. -/
theorem MatchedAlgebra.differential_chordElement_of_succ {k : ℕ} (Z : PointedMatchedCircle k)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : (c.2 : ℕ) = c.1 + 1) :
    differential (chordElement Z {c}) = 0 := by
  classical
  rw [eq_sum_coeffAt (differential (chordElement Z {c}))]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ρ' _ => ?_
  have h : (differential (chordElement Z {c})).coeffAt s ρ' = 0 := by
    change diffConstant Z s {c} ρ' = 0
    rw [diffConstant_eq, if_neg]
    rintro ⟨-, -, ⟨i, j, m, l, hij, hjm, hml, hil, -, -⟩, -⟩
    obtain rfl := Finset.mem_singleton.1 hil
    have := Fin.lt_def.1 hij
    have := Fin.le_def.1 hjm
    have := Fin.lt_def.1 hml
    simp only at hc
    omega
  rw [h, zero_smul]

namespace DiagonalCells

variable {J : diagonalTorus.StructureFamily} {V : Set diagonalTorus.Surface}
  (hV : V ∈ 𝓝 diagonalTorus.puncture)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈ diagonalTorus.structuresSplitOver V)
include hV hJ

/-- The coefficient of the second generator in `δ¹` of the first: the elements of the two short
chords, reversed. -/
theorem typeDCoefficient_start_finish : diagonalTorus.typeDCoefficient J start finish =
    idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
      (chordElement torusCircle.reverse {((0 : Fin 4), (1 : Fin 4))} +
        chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))}) *
      idempotent torusCircle.reverse ({0} : Finset (Fin 2)) := by
  classical
  have hl : ∀ (l : List (Fin 4 × Fin 4)) (c : Fin 4 × Fin 4),
      (l.map fun c => ({c} : Finset (Fin 4 × Fin 4))) = [{c}] → l = [c] := fun l c e => by
    rcases l with _ | ⟨d, _ | ⟨d', l⟩⟩ <;> simp at e
    rw [e]
  rw [AnalyticBorderedDiagram.typeDCoefficient, finsum_eq_sum_of_support_subset _
      (s := {[((2 : Fin 4), (3 : Fin 4))], [((0 : Fin 4), (1 : Fin 4))]}) (fun l h => ?_),
    Finset.sum_pair (by decide), curveCount_eq hV hJ, curveCount_eq hV hJ,
    if_pos ⟨rfl, rfl, Or.inr rfl⟩, if_pos ⟨rfl, rfl, Or.inl rfl⟩, one_smul, one_smul,
    occupied_eq.1, occupied_eq.2,
    show ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} by decide,
    show ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} by decide]
  · simp only [AnalyticBorderedDiagram.reversedChordProduct, List.map_singleton,
      List.prod_singleton]
    rfl
  · rw [Function.mem_support, curveCount_eq hV hJ] at h
    by_contra hne
    refine h ?_
    rw [if_neg, zero_smul]
    rintro ⟨-, -, e | e⟩ <;> exact hne (by simp [hl l _ e])

/-- The other coefficients of `δ¹` vanish. -/
theorem typeDCoefficient_eq_zero {x y : diagonalTorus.Generator} (h : ¬ (x = start ∧ y = finish)) :
    diagonalTorus.typeDCoefficient J x y = 0 := by
  classical
  rw [AnalyticBorderedDiagram.typeDCoefficient, finsum_eq_zero_of_forall_eq_zero fun l => ?_,
    mul_zero, zero_mul]
  rw [curveCount_eq hV hJ, if_neg fun e => h ⟨e.1, e.2.1⟩, zero_smul]

omit hV hJ in
/-- **One type D structure serves every structure.** -/
theorem exists_isTypeDStructure :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      ∀ (V : Set diagonalTorus.Surface) (J : diagonalTorus.StructureFamily),
        V ∈ 𝓝 diagonalTorus.puncture →
        (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈ diagonalTorus.structuresSplitOver V →
        diagonalTorus.IsTypeDStructure J N := by
  classical
  have hF := structureFamily_mem univ
  have := finite_generators diagonalTorus
  have := Fintype.ofFinite diagonalTorus.Generator
  suffices ∃ N, diagonalTorus.IsTypeDStructure structureFamily N by
    obtain ⟨N, hN⟩ := this
    refine ⟨N, fun V J hV hJ => ⟨⟨V, hV, hJ⟩, hN.2.imp fun e he => ⟨he.1, fun a b => ?_⟩⟩⟩
    rw [he.2, AnalyticBorderedDiagram.typeDCoefficient, AnalyticBorderedDiagram.typeDCoefficient]
    simp only [curveCount_eq hV hJ, curveCount_eq Filter.univ_mem hF]
  refine BorderedFloer.exists_isTypeDStructure diagonalTorus structureFamily
    ⟨univ, Filter.univ_mem, hF⟩ (Matrix.ext fun x z => ?_)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.zero_apply]
  rw [Finset.sum_eq_zero fun y _ => ?_, zero_add]
  · by_cases h : x = start ∧ z = finish
    · rw [h.1, h.2, typeDCoefficient_start_finish Filter.univ_mem hF]
      have h₁ := differential_chordElement_of_succ torusCircle.reverse
        (c := ((0 : Fin 4), (1 : Fin 4))) rfl
      have h₂ := differential_chordElement_of_succ torusCircle.reverse
        (c := ((2 : Fin 4), (3 : Fin 4))) rfl
      show differential _ = 0
      rw [differential_mul, differential_mul, differential_idempotent, differential_idempotent,
        map_add, h₁, h₂]
      simp
    · rw [typeDCoefficient_eq_zero Filter.univ_mem hF h]
      exact map_zero _
  · by_cases h : x = start ∧ y = finish
    · rw [typeDCoefficient_eq_zero Filter.univ_mem hF (x := y) fun h' =>
        start_ne_finish (h'.1.symm.trans h.2), mul_zero]
    · rw [typeDCoefficient_eq_zero Filter.univ_mem hF h, zero_mul]

end DiagonalCells

/-- **A type D structure that represents a solid torus.**  It has two generators and one non-zero
coefficient, the sum of the elements of two short chords. -/
theorem SolidModel.exists_isTypeDRepresentative_slopeOne :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse),
      IsTypeDRepresentative SolidModel.orientation
        (SolidModel.framed torusCircle !![1, 0; -1, 1]) N ∧
      ∃ a b : N.Gen, a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧ N.idem a = ({1} : Finset (Fin 2)) ∧
        N.idem b = ({0} : Finset (Fin 2)) ∧ N.δ a a = 0 ∧ N.δ b a = 0 ∧ N.δ b b = 0 ∧
        N.δ a b = idempotent torusCircle.reverse ({1} : Finset (Fin 2)) *
          (chordElement torusCircle.reverse {((0 : Fin 4), (1 : Fin 4))} +
            chordElement torusCircle.reverse {((2 : Fin 4), (3 : Fin 4))}) *
          idempotent torusCircle.reverse ({0} : Finset (Fin 2)) := by
  have hF := structureFamily_mem univ
  obtain ⟨N, hN⟩ := DiagonalCells.exists_isTypeDStructure
  obtain ⟨-, e, hi, hδ⟩ := hN univ structureFamily Filter.univ_mem hF
  refine ⟨N, ⟨diagonalTorus, SolidModel.diagonalTorus_represents,
    DiagonalCells.isProvinciallyAdmissible, fun V hV hp _ => ⟨univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨N, hN V _ (hV.mem_nhds hp) J.2, TypeDStructure.IsHomotopyEquivalent.refl N⟩⟩⟩,
    e.symm start, e.symm finish, fun h => start_ne_finish (e.symm.injective h), fun c => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rcases generator_eq (e c) with h | h
    exacts [.inl (e.eq_symm_apply.2 h), .inr (e.eq_symm_apply.2 h)]
  · rw [hi, e.apply_symm_apply, occupied_eq.1]
    decide
  · rw [hi, e.apply_symm_apply, occupied_eq.2]
    decide
  · rw [hδ, e.apply_symm_apply]
    exact DiagonalCells.typeDCoefficient_eq_zero Filter.univ_mem hF fun h => start_ne_finish h.2
  · rw [hδ, e.apply_symm_apply, e.apply_symm_apply]
    exact DiagonalCells.typeDCoefficient_eq_zero Filter.univ_mem hF fun h => start_ne_finish h.2
  · rw [hδ, e.apply_symm_apply]
    exact DiagonalCells.typeDCoefficient_eq_zero Filter.univ_mem hF fun h =>
      start_ne_finish h.1.symm
  · rw [hδ, e.apply_symm_apply, e.apply_symm_apply]
    exact DiagonalCells.typeDCoefficient_start_finish Filter.univ_mem hF

end BorderedFloer
