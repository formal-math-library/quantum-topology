import Canon.HigherFusion.GappedBoundary.Proofs.FusCells
import Canon.Lemmas.HigherCat.Proofs.TwoMorphismMaps
import Canon.Lemmas.TensorCat.TC.Proofs.MoritaLabels

/-!
# `Fus` inside the Morita category

The symmetric monoidal 3-category `Fus` is the sub-3-category of the Morita category
`B = Alg₁(Rex_ℂ)` of finitely cocomplete linear categories on the fusion categories and their finite
semisimple bimodule categories.  Its objects and 1-morphisms are, up to equivalence, those of `B`
that are such a category, and it has all the 2-morphisms and all the 3-morphisms of `B` between
these.

## Main results

* `HigherFusion.isFullOnTwoMorphisms_fusGamma`: the 2-morphisms and the 3-morphisms of `Fus` are
  those of the 3-category of finite tensor categories.
* `HigherFusion.exists_fusGamma_toMorita`: the functor from `Fus` to the Morita category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open ComparisonTheorems.TCPresentation CobordismProgram

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- `Fus` contains every 2-dimensional cell whose source and target it contains. -/
theorem isFullOnTwoMorphisms_fusGamma (m : SegalGamma) :
    IsFullOnTwoMorphisms (n := 1) ((fusGamma.ι P).app m) := by
  have key {K : Fin 1 → SimplexCategory} (c : ((A.obj m).obj
      (op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, K))))) _⦋0⦌) (j : Fin 2)
      {L : Fin 3 → SimplexCategory}
      (φ : L ⟶ (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, K))) (v : op ⦋0⦌ ⟶ op ⦋0⦌) :
      ((A.obj m).map φ.op).app (op ⦋0⦌) (((A.obj m).obj _).map v
        (((A.obj m).map (twoEnd K j).op).app (op ⦋0⦌) c)) =
      ((A.obj m).map (φ ≫ twoEnd K j).op).app (op ⦋0⦌) (((A.obj m).obj _).map v c) := by
    rw [op_comp, Functor.map_comp, ← NatTrans.naturality_apply]
    rfl
  refine fun K c hc ↦ ⟨⟨c, fun g v ↦ ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩⟩, rfl⟩
  · obtain ⟨j, φ', hφ⟩ := exists_comp_twoEnd rfl φ.unop
    obtain ⟨z, hz⟩ := hc j
    have h := (z.2 g v).1 φ'.op
    rwa [show z.1 = _ from hz, key, hφ] at h
  · obtain ⟨j, φ', hφ⟩ := exists_comp_twoEnd rfl φ.unop
    obtain ⟨z, hz⟩ := hc j
    have h := (z.2 g v).2 φ'.op
    rwa [show z.1 = _ from hz, key, hφ] at h

/-- Lifted to a higher universe, `Fus` has all the 2-morphisms and all the 3-morphisms of the
3-category of finite tensor categories. -/
theorem isIso_twoMorphisms_fusGamma (m : SegalGamma) (x y) (u v) :
    IsIso (homSpaceMap (homSpaceMap
      (Functor.whiskerRight ((fusGamma.ι P).app m) SSet.uliftFunctor.{2}) x y) u v) := by
  have h := isFullOnTwoMorphisms_fusGamma P m
  exact (IsFullOnTwoMorphisms.whiskerRight.{0, 2} h).isIso_homSpaceMap
    (fun K ↦ IsComponentwiseMono.uliftFunctor_map ⟨(isComponentInclusion_fusGamma P m K).injective,
      fun L s v ↦ (isComponentInclusion_fusGamma P m K).mem_range (m := L.len) s v⟩) x y u v

/-- **`Fus` is the sub-3-category of the Morita category on the fusion categories and their finite
semisimple bimodule categories.**  The 3-category `A` of finite tensor categories has a presentation
`P` and a symmetric monoidal functor `F` from `fusGamma P` to the Morita category
`B = Alg₁(Rex_ℂ)` such that an object of `B` is equivalent to a value of `F` exactly if it is a
fusion category, a 1-morphism of `B` exactly if it is a finite semisimple bimodule category between
fusion categories, and `F` is an equivalence on the 2-morphisms and 3-morphisms between any two
1-morphisms. -/
theorem exists_fusGamma_toMorita (hA : IsTC ℂ A) :
    ∃ (P : TCPresentation ℂ A) (Y B : SegalGamma ⥤ NUpleSimplicialSpace.{2} (1 + 1 + 1))
      (ι : Y ⟶ rowsAmbient (rows (RexOp.{0} ℂ)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B)
      (F : fusGamma P ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{2} ⟶ B),
      IsAlgStrongRex ℂ ι i ∧
      (∀ b, (∃ x, IsEquivalentObj (B.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) b) ↔
        ∃ Φ, IsFusionCat Φ ∧ IsTensorCatObject ι i Φ b) ∧
      (∀ g, (∃ x, IsEquivalentObj ((B.obj (1 : ℕ)).curry _⦋1⦌)
          (objMap ((curryMap (F.app (1 : ℕ))).app (op ⦋1⦌)) x) g) ↔
        ∃ (Φ Ψ : _) (M : FinBimodCat ℂ Φ Ψ), IsFusionCat Φ ∧ IsFusionCat Ψ ∧
          IsSemisimple M.carrier ∧ IsBimodCatArrow ι i M g) ∧
      ∀ x y u v, IsDwyerKanEquivalence (homSpaceMap (homSpaceMap (F.app (1 : ℕ)) x y) u v) := by
  obtain ⟨kA, Y, B, C, ι, i, j, f, a, hι, hj, hf, ha⟩ := hA
  obtain ⟨P, hP, hP'⟩ := exists_presentation_isMorphismOf hι.1 hj kA ha
  refine ⟨P, Y, B, ι, i, Functor.whiskerRight (fusGamma.ι P) _ ≫ a ≫ f, hι, fun b ↦ ?_, fun g ↦ ?_,
    fun x y u v ↦ ?_⟩
  · constructor
    · rintro ⟨⟨x⟩, hx⟩
      have h : x.1 ∈ fusLabelObjects P.obj := by simpa using (x.2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
      obtain ⟨Φ, hΦ, e⟩ := h
      exact ⟨Φ, hΦ, (((hP Φ _).1 e).isEquivalentObj_iff hι.1 (hι.2 _) hf b).1 hx⟩
    · rintro ⟨Φ, hΦ, hb⟩
      obtain ⟨x, hx⟩ := (exists_fusGamma_obj_iff P Φ).2 hΦ
      have h := (hP Φ _).1 (IsEquivalentObj.refl _ _)
      rw [← hx] at h
      exact ⟨ULift.up x, (h.isEquivalentObj_iff hι.1 (hι.2 _) hf b).2 hb⟩
  · constructor
    · rintro ⟨⟨x⟩, hx⟩
      have h : x.1 ∈ fusArrows P := by simpa using (x.2 (𝟙 _) (𝟙 _)).2 (𝟙 _)
      obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, e⟩ := h
      exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, (((hP' M _).1 e).isEquivalentObj_iff hι.1 (hι.2 _) hf g).1 hx⟩
    · rintro ⟨Φ, Ψ, M, hΦ, hΨ, hM, hg⟩
      obtain ⟨x, hx⟩ := (exists_fusGamma_arrow_iff P hΦ hΨ M).2 hM
      have h := (hP' M _).1 (IsEquivalentObj.refl _ _)
      rw [← hx] at h
      exact ⟨ULift.up x, (h.isEquivalentObj_iff hι.1 (hι.2 _) hf g).2 hg⟩
  · have e := isDwyerKanEquivalence_twoMorphisms_comp
      (fun K ↦ (SSet.Ulift.kanComplex_iff _).2 (kA (1 : ℕ) K)) (hj (1 : ℕ)).2.1.1.kanComplex_level
      (ha (1 : ℕ)) (hι.2 (1 : ℕ)).2.1.1 (isDwyerKanEquivalence_twoMorphisms (hι.2 (1 : ℕ))
        (hj (1 : ℕ)) (congrArg (fun t : _ ⟶ B ↦ t.app (1 : ℕ)) hf))
    have := isIso_twoMorphisms_fusGamma P (1 : ℕ) x y u v
    exact isDwyerKanEquivalence_twoMorphisms_isIso_comp
      (Functor.whiskerRight ((fusGamma.ι P).app (1 : ℕ)) SSet.uliftFunctor.{2}) e x y u v

end HigherFusion
