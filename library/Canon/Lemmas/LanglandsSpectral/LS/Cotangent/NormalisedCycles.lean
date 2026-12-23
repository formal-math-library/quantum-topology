import Canon.DerivedGeometry.CotangentSpace
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness of normalised chains on elements

Where the normalised chains of a simplicial module are exact in degree one, a simplex of dimension
one with zero faces is the zeroth face of one whose other faces are zero; where they are exact in
degree zero, a vertex is the zeroth face of an edge from zero.

## Main results

* `LanglandsSpectral.exists_filler_of_exactAt_one`
* `LanglandsSpectral.exists_filler_of_exactAt_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry AlgebraicTopology
open AlgebraicTopology.NormalizedMooreComplex (objX objD)

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  (M : SimplicialObject (ModuleCat.{u} K))

/-- A simplex whose faces but the zeroth vanish is a normalised chain. -/
theorem exists_objX_arrow_eq (n : ℕ) (y : M _⦋n + 1⦌)
    (hy : ∀ i : Fin (n + 1), (M.δ i.succ).hom y = 0) :
    ∃ z, (objX M (n + 1)).arrow.hom z = y := by
  let f : ModuleCat.of K K ⟶ M _⦋n + 1⦌ := ModuleCat.ofHom (LinearMap.toSpanSingleton K _ y)
  have hf : (objX M (n + 1)).Factors f := by
    refine (Subobject.finset_inf_factors _).2 fun i _ => kernelSubobject_factors _ f ?_
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (congrArg (M.δ i.succ).hom (one_smul K y)).trans (hy i)
  exact ⟨((objX M (n + 1)).factorThru f hf).hom 1,
    (congr($((objX M (n + 1)).factorThru_arrow f hf) (1 : K))).trans (one_smul K y)⟩

/-- All faces but the zeroth of a normalised chain vanish. -/
theorem δ_succ_objX_arrow (n : ℕ) (i : Fin (n + 1)) (z : (objX M (n + 1) : ModuleCat.{u} K)) :
    (M.δ i.succ).hom ((objX M (n + 1)).arrow.hom z) = 0 := by
  have h : (objX M (n + 1)).arrow ≫ M.δ i.succ = 0 := by
    change (Finset.univ.inf fun j : Fin (n + 1) => kernelSubobject (M.δ j.succ)).arrow ≫ _ = 0
    rw [← Subobject.factorThru_arrow _ _ (Subobject.finset_inf_arrow_factors Finset.univ
      (fun j : Fin (n + 1) => kernelSubobject (M.δ j.succ)) i (Finset.mem_univ _)),
      Category.assoc, kernelSubobject_arrow_comp, comp_zero]
  exact congr($h z)

/-- The differential of normalised chains is the zeroth face. -/
theorem arrow_normalizedMooreComplex_d (n : ℕ) :
    ((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d (n + 1) n ≫ (objX M n).arrow =
      (objX M (n + 1)).arrow ≫ M.δ 0 := by
  rw [show ((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d (n + 1) n = objD M n from
    normalizedMooreComplex_objD M n]
  cases n with
  | zero =>
    change ((objX M 1).arrow ≫ M.δ (0 : Fin 2) ≫ inv (⊤ : Subobject (M _⦋0⦌)).arrow) ≫
      (⊤ : Subobject (M _⦋0⦌)).arrow = _
    simp
  | succ n =>
    dsimp only [objD]
    exact Subobject.factorThru_arrow _ _ _

/-- **Exactness in degree one**, on elements. -/
theorem exists_filler_of_exactAt_one (hM : ((normalisedChains K).obj M).ExactAt 1)
    (x : M _⦋1⦌) (h₀ : (M.δ 0).hom x = 0) (h₁ : (M.δ 1).hom x = 0) :
    ∃ c : M _⦋2⦌, (M.δ 0).hom c = x ∧ (M.δ 1).hom c = 0 ∧ (M.δ 2).hom c = 0 := by
  have hE := (HomologicalComplex.extend_exactAt_iff
    ((normalizedMooreComplex (ModuleCat.{u} K)).obj M) natDegrees (j := 1) (j' := 1) rfl).1 hM
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hE
  obtain ⟨z, rfl⟩ := exists_objX_arrow_eq M 0 x fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h₁
  obtain ⟨w, hw⟩ := hE z (((ModuleCat.mono_iff_injective (objX M 0).arrow).1 inferInstance)
    ((congr($(arrow_normalizedMooreComplex_d M 0) z)).trans (h₀.trans (map_zero _).symm)))
  refine ⟨(objX M 2).arrow.hom w, ?_, δ_succ_objX_arrow M 1 0 w, δ_succ_objX_arrow M 1 1 w⟩
  exact (congr($(arrow_normalizedMooreComplex_d M 1) w)).symm.trans
    (congrArg (objX M 1).arrow.hom hw)

/-- **Exactness in degree zero**, on elements. -/
theorem exists_filler_of_exactAt_zero (hM : ((normalisedChains K).obj M).ExactAt 0)
    (x : M _⦋0⦌) : ∃ c : M _⦋1⦌, (M.δ 0).hom c = x ∧ (M.δ 1).hom c = 0 := by
  have hE := (HomologicalComplex.extend_exactAt_iff
    ((normalizedMooreComplex (ModuleCat.{u} K)).obj M) natDegrees (j := 0) (j' := 0) rfl).1 hM
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hE
  have hz : ((normalizedMooreComplex (ModuleCat.{u} K)).obj M).d 0 0 = 0 :=
    HomologicalComplex.shape _ _ _ (by simp)
  have : IsIso (objX M 0).arrow := inferInstanceAs (IsIso (⊤ : Subobject (M _⦋0⦌)).arrow)
  obtain ⟨w, hw⟩ := hE ((inv (objX M 0).arrow).hom x) (congr($hz _))
  refine ⟨(objX M 1).arrow.hom w, ?_, δ_succ_objX_arrow M 0 0 w⟩
  exact (congr($(arrow_normalizedMooreComplex_d M 0) w)).symm.trans
    ((congrArg (objX M 0).arrow.hom hw).trans (congr($(IsIso.inv_hom_id (objX M 0).arrow) x)))

end LanglandsSpectral

end
