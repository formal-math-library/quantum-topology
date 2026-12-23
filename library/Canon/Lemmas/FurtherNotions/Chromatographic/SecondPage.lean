import Canon.CategoryTheory.Triangulated.SpectralObject.SpectralSequence
import Canon.Lemmas.FurtherNotions.Chromatographic.Subquotients
import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# The second page of the spectral sequence of a filtered object

A homological functor turns a filtered object of a triangulated category into a spectral sequence.
Its first page consists of the values of the functor on the complex of graded pieces, and its second
page of the cohomology of this complex.

## Main definitions and results

* `FurtherNotions.HasGradedComplex F K`: the complex `K` consists of the graded pieces of `F`.
* `FurtherNotions.nonempty_secondPage_iso`: the second page.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows

namespace FurtherNotions

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The complex `K` consists of the graded pieces of the sequence `F`: the term of degree `p` is the
cone of the map `F (-(p + 1)) ⟶ F (-p)`, shifted by `p`, and the differentials are the boundary maps
between neighbouring pieces. -/
def HasGradedComplex (F : ℤ ⥤ C) (K : CochainComplex C ℤ) : Prop :=
  ∃ (g : ∀ p, F.obj (-p) ⟶ (K.X p)⟦-p⟧) (δ : ∀ p, (K.X p)⟦-p⟧ ⟶ (F.obj (-(p + 1)))⟦(1 : ℤ)⟧),
    (∀ p, Triangle.mk (F.map (homOfLE (by lia : -(p + 1) ≤ -p))) (g p) (δ p) ∈ distTriang C) ∧
    ∀ p, δ p ≫ (g (p + 1))⟦(1 : ℤ)⟧' = (K.d p (p + 1))⟦-p⟧' ≫
      (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (K.X (p + 1))

instance : Abelian.SpectralObject.coreE₁Homological.HasFirstPageComputation where
  hi₀₁ _ := rfl
  hi₂₃ pq := by
    change pq.1 = pq.1 + 1 - 1
    lia

variable {F : ℤ ⥤ C} {X : Triangulated.SpectralObject C ℤ} (hX : IsSubquotients F X)
  {K : CochainComplex C ℤ} (hK : HasGradedComplex F K)

include hX hK

/-- The graded pieces of the spectral object are the terms of the complex. -/
theorem exists_piece_iso : ∃ e : ∀ p, X.ω₁.obj (mk₁ (homOfLE (by lia : -(p + 1) ≤ -p))) ≅
    (K.X p)⟦-p⟧, ∀ p, X.δ (homOfLE (by lia : -(p + 1 + 1) ≤ -(p + 1))) (homOfLE (by lia)) ≫
      (e (p + 1)).hom⟦(1 : ℤ)⟧' = (e p).hom ≫ (K.d p (p + 1))⟦-p⟧' ≫
        (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (K.X (p + 1)) := by
  obtain ⟨p', d, hT, hδ⟩ := hX
  obtain ⟨g, δ, hT', hδ'⟩ := hK
  let E (p : ℤ) := isoTriangleOfIso₁₂ _ _ (hT (homOfLE (by lia : -(p + 1) ≤ -p))) (hT' p)
    (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨fun p ↦ Triangle.π₃.mapIso (E p), fun p ↦ ?_⟩
  have h₁ : d.app _ = (E p).hom.hom₃ ≫ δ p := ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _).symm)).trans (E p).hom.comm₃
  have h₂ : p'.app _ ≫ (E (p + 1)).hom.hom₃ = g (p + 1) :=
    (E (p + 1)).hom.comm₂.trans (Category.id_comp _)
  refine (congrArg (· ≫ _) (hδ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (((shiftFunctor C (1 : ℤ)).map_comp _ _).symm.trans
    (congrArg _ h₂))).trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (hδ' p)

section Page

variable {B : Type*} [Category* B] [Abelian B] (π : C ⥤ B) [π.IsHomological] [π.ShiftSequence ℤ]

/-- The first page of the spectral sequence consists of the values of the homological functor on the
complex of graded pieces. -/
theorem exists_firstPage_iso (q : ℤ) : ∃ e : ∀ p, ((X.spectralSequence π).page 1).X (-p, -q) ≅
    (π.shift q).obj (K.X p), ∀ p, ((X.spectralSequence π).page 1).d (-p, -q) (-(p + 1), -q) ≫
      (e (p + 1)).hom = (e p).hom ≫ (π.shift q).map (K.d p (p + 1)) := by
  obtain ⟨e, he⟩ := exists_piece_iso hX hK
  let E (p : ℤ) := (X.mapHomologicalFunctor π).spectralSequenceFirstPageXIso
    Abelian.SpectralObject.coreE₁Homological (-p, -q) (-(p + 1)) (-p)
    (by change _ = -p - 1; lia) rfl (p + q) (by change _ = -(-p + -q); lia)
  refine ⟨fun p ↦ E p ≪≫ (π.shift (p + q)).mapIso (e p) ≪≫
    (π.shiftIso (-p) (p + q) q (by lia)).app (K.X p), fun p ↦ ?_⟩
  have h₁ := (X.mapHomologicalFunctor π).spectralSequence_first_page_d_eq
    Abelian.SpectralObject.coreE₁Homological (-p, -q) (-(p + 1), -q)
    (Prod.ext (by change -p + -1 = -(p + 1); lia) (by change -q + (1 - 1) = -q; lia))
    (-(p + 1 + 1)) (-(p + 1)) (-p) (by change _ = -(p + 1) - 1; lia) (by change _ = -p - 1; lia)
    rfl (p + q) (p + 1 + q) (by change _ = -(-p + -q); lia) (by lia)
  let δ := X.δ (homOfLE (by lia : -(p + 1 + 1) ≤ -(p + 1))) (homOfLE (by lia : -(p + 1) ≤ -p))
  have h₂ : ((X.spectralSequence π).page 1).d (-p, -q) (-(p + 1), -q) ≫ (E (p + 1)).hom =
      (E p).hom ≫ π.shiftMap δ (p + q) (p + 1 + q) (by lia) := by
    refine (congrArg (· ≫ _) h₁).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (E (p + 1)).inv_hom_id).trans (Category.comp_id _))))
  have h₃ : π.shiftMap δ (p + q) (p + 1 + q) (by lia) ≫ (π.shift (p + 1 + q)).map (e (p + 1)).hom ≫
      (π.shiftIso (-(p + 1)) (p + 1 + q) q (by lia)).hom.app (K.X (p + 1)) =
      (π.shift (p + q)).map (e p).hom ≫ (π.shiftIso (-p) (p + q) q (by lia)).hom.app (K.X p) ≫
        (π.shift q).map (K.d p (p + 1)) := by
    rw [← π.shiftMap_comp_assoc, he, π.shiftMap_comp', Category.assoc, ← π.shiftIso_hom_naturality,
      π.shiftIso_add'_hom_app 1 (-(p + 1)) (-p) (by lia) (p + q) (p + 1 + q) q (by lia) (by lia),
      π.shiftMap_comp', Category.assoc, Functor.shiftMap, Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg ((E p).hom ≫ ·) (h₃.trans
    (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)

/-- **The second page.** The second page of the spectral sequence of a filtered object consists of
the cohomology of the complex of graded pieces, to which the homological functor is applied. -/
theorem nonempty_secondPage_iso (p q : ℤ) : Nonempty (((X.spectralSequence π).page 2).X (-p, -q) ≅
    (((π.shift q).mapHomologicalComplex _).obj K).homology p) := by
  obtain ⟨e, he⟩ := exists_firstPage_iso hX hK π q
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by lia⟩
  let S := X.spectralSequence π
  let L := ((π.shift q).mapHomologicalComplex _).obj K
  have h₁ : (ComplexShape.up' ((-1, 1 - 1) : ℤ × ℤ)).prev (-(p + 1), -q) = (-p, -q) :=
    ComplexShape.prev_eq' _ (Prod.ext (by change -p + -1 = -(p + 1); lia) (by simp))
  have h₂ : (ComplexShape.up' ((-1, 1 - 1) : ℤ × ℤ)).next (-(p + 1), -q) = (-(p + 1 + 1), -q) :=
    ComplexShape.next_eq' _ (Prod.ext (by change -(p + 1) + -1 = -(p + 1 + 1); lia) (by simp))
  let i : (S.page 1).sc' (-p, -q) (-(p + 1), -q) (-(p + 1 + 1), -q) ≅ L.sc' p (p + 1) (p + 1 + 1) :=
    ShortComplex.isoMk (e p) (e (p + 1)) (e (p + 1 + 1)) (he p).symm (he (p + 1)).symm
  exact ⟨(S.iso 1 2 (-(p + 1), -q)).symm ≪≫ (S.page 1).homologyIsoSc' _ _ _ h₁ h₂ ≪≫
    ShortComplex.homologyMapIso i ≪≫ (L.homologyIsoSc' p (p + 1) (p + 1 + 1) (by simp)
      (by simp)).symm⟩

end Page

end FurtherNotions
