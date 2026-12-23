/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Comparison

/-!
# Sections when restriction is an equivalence

If restriction along a map over the base is an equivalence of infinity-categories of sections, then
every section over the source is, up to natural equivalence, the restriction of one over the target,
and sections over the target are equivalent if their restrictions are.

## Main results

* `InfinityCat.exists_section_of_isEquivalence`
* `InfinityCat.areNaturallyEquivalentOver_of_restrict`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {M N E B : SSet.{u}} {π : E ⟶ B} {m : M ⟶ B} {n : N ⟶ B} {P : (M ⟶ E) → Prop}
  {Q : (N ⟶ E) → Prop} {F : M ⟶ N} {hF : F ≫ n = m}
  {hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G)}

/-- Restriction of sections along a map over the base, on objects. -/
private theorem homVertexEquiv_symm_sectionsPrecomposition
    (y : (sectionsWith π n Q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E).symm ((sectionsPrecomposition hF hPQ).app _ y).1 =
      F ≫ (homVertexEquiv N E).symm y.1 := by
  rw [Equiv.symm_apply_eq, ← HigherCat.pre_app_homVertexEquiv, Equiv.apply_symm_apply]
  rfl

variable [InnerFibration π] [Quasicategory B]

/-- **If restriction is an equivalence, every section is a restriction**, up to natural
equivalence. -/
theorem exists_section_of_isEquivalence (h : IsEquivalence (sectionsPrecomposition hF hPQ))
    {f : M ⟶ E} (hf : f ≫ π = m) (hP : P f) :
    ∃ g : N ⟶ E, g ≫ π = n ∧ Q g ∧ AreNaturallyEquivalentOver π (F ≫ g) f := by
  have := isEquivalence_hoFunctor_map h
  obtain ⟨y, hy⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map (sectionsPrecomposition hF hPQ)).toFunctor) (hoObj (sectionVertex f hf hP))
  obtain ⟨y, rfl⟩ : ∃ z : (sectionsWith π n Q : SSet.{u}) _⦋0⦌, hoObj z = y :=
    Truncated.HomotopyCategory.mk_surjective y
  refine ⟨(homVertexEquiv N E).symm y.1, (sectionsWith_vertex y).1, (sectionsWith_vertex y).2, ?_⟩
  rw [← homVertexEquiv_symm_sectionsPrecomposition (hF := hF) (hPQ := hPQ),
    ← homVertexEquiv_symm_sectionVertex f hf hP]
  exact (HigherCat.nonempty_iso_sectionsWith_iff _ _).1 hy

/-- **If restriction is an equivalence, sections with equivalent restrictions are equivalent.** -/
theorem areNaturallyEquivalentOver_of_restrict
    (h : IsEquivalence (sectionsPrecomposition hF hPQ)) {g g' : N ⟶ E} (hg : g ≫ π = n)
    (hg' : g' ≫ π = n) (hQ : Q g) (hQ' : Q g')
    (hgg : AreNaturallyEquivalentOver π (F ≫ g) (F ≫ g')) : AreNaturallyEquivalentOver π g g' := by
  have := isEquivalence_hoFunctor_map h
  rw [← homVertexEquiv_symm_sectionVertex g hg hQ, ← homVertexEquiv_symm_sectionVertex g' hg' hQ',
    ← homVertexEquiv_symm_sectionsPrecomposition (hF := hF) (hPQ := hPQ),
    ← homVertexEquiv_symm_sectionsPrecomposition (hF := hF) (hPQ := hPQ)] at hgg
  obtain ⟨i⟩ := (HigherCat.nonempty_iso_sectionsWith_iff _ _).2 hgg
  have e := (HigherCat.nonempty_iso_sectionsWith_iff (sectionVertex g hg hQ)
    (sectionVertex g' hg' hQ')).1
      ⟨(hoFunctor.map (sectionsPrecomposition hF hPQ)).toFunctor.preimageIso i⟩
  rwa [homVertexEquiv_symm_sectionVertex, homVertexEquiv_symm_sectionVertex] at e

end InfinityCat
