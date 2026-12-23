/-
Homology of degreewise split extensions with a quotient acyclic in neighbouring degrees.
-/
import Canon.Lemmas.Homology.ContractibleRange
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Homology through a split extension

## Main results

* `HomologicalComplex.IsContractibleOn.map`: additive functors keep contractibility on a set of
  degrees.
* `HomologicalComplex.IsContractibleOn.isZero_homology`: the homology vanishes there.
* `CochainComplex.nonempty_homologyIso_of_shortExact`: in a short exact sequence of complexes
  the subcomplex and the middle one have the same homology in degree `i` when the quotient has
  none in degrees `i - 1` and `i`.
-/

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι : Type*} {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
  {c : ComplexShape ι} {K : HomologicalComplex C c} {U : Set ι}

/-- An additive functor keeps contractibility on a set of degrees. -/
theorem IsContractibleOn.map (h : K.IsContractibleOn U) (F : C ⥤ D) [F.Additive] :
    ((F.mapHomologicalComplex c).obj K).IsContractibleOn U := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i j => F.map (s i j), fun i hi => ?_⟩
  have e := congrArg F.map (hs i hi)
  rw [nullHomotopicMap_f_apply, F.map_add, F.map_comp, F.map_comp, F.map_id] at e
  exact (nullHomotopicMap_f_apply _ i).trans e

/-- The homology vanishes in the degrees in which a complex is contractible. -/
theorem IsContractibleOn.isZero_homology (h : K.IsContractibleOn U) {i : ι} (hi : i ∈ U)
    [K.HasHomology i] : IsZero (K.homology i) := by
  obtain ⟨s, hs⟩ := h
  have e := hs i hi
  rw [nullHomotopicMap_f_apply] at e
  have hc : K.iCycles i ≫ s i (c.prev i) ≫ K.d (c.prev i) i = K.iCycles i := by
    conv_rhs => rw [← Category.comp_id (K.iCycles i), ← e, Preadditive.comp_add]
    simp
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ i)]
  have hf : (K.iCycles i ≫ s i (c.prev i)) ≫ K.toCycles (c.prev i) i = 𝟙 (K.cycles i) := by
    rw [← cancel_mono (K.iCycles i), Category.assoc, toCycles_i, Category.id_comp,
      Category.assoc]
    exact hc
  rw [Category.comp_id, comp_zero, ← Category.id_comp (K.homologyπ i), ← hf, Category.assoc,
    toCycles_comp_homologyπ, comp_zero]

end HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- In a short exact sequence of complexes the subcomplex and the middle complex have the same
homology in degree `i` when the quotient has none in degrees `i - 1` and `i`. -/
theorem nonempty_homologyIso_of_shortExact {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) {i : ℤ} (h₀ : IsZero (S.X₃.homology (i - 1)))
    (h₁ : IsZero (S.X₃.homology i)) : Nonempty (S.X₁.homology i ≅ S.X₂.homology i) := by
  have hmono : Mono (HomologicalComplex.homologyMap S.f i) :=
    (hS.homology_exact₁ (i - 1) i (by simp)).mono_g (h₀.eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap S.f i) :=
    (hS.homology_exact₂ i).epi_f (h₁.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f i)
  exact ⟨asIso (HomologicalComplex.homologyMap S.f i)⟩

end CochainComplex
