import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorPresentable
import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowersNerve
import Canon.Lemmas.InfinityCat.BarRealization.StablePrL
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Colimits of presentable stable infinity-categories

The colimits of presentable stable infinity-categories and cocontinuous functors are those of the
subcategory of the infinity-category of infinity-categories on these objects and morphisms.

## Main results

* `InfinityCat.BarRealization.exists_isColimitCocone_stablePrL_iff`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.BarRealization

/-- Presentable stable infinity-categories have powers by simplices. -/
theorem IsPresentableStable.ihom {E : SSet.{u}} (hE : IsPresentableStable.{w} E) (q : ℕ) :
    IsPresentableStable.{w} ((ihom Δ[q]).obj E) := by
  obtain ⟨⟨_, hp⟩, hs⟩ := hE
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} q
  exact ⟨⟨inferInstance, isPresentable_functors (fun n => inferInstance) hp⟩,
    isStableCategory_ihom _ hs⟩

/-- The infinity-category that an object of the infinity-category of presentable stable
infinity-categories is. -/
noncomputable abbrev carrier (T : (stablePrL.{w, u} : SSet.{u + 1}) _⦋0⦌) : SSet.{u} :=
  (CatInfty.obj (stableInclusion.app _ T)).obj

/-- Colimit cocones of presentable stable infinity-categories are colimit cocones in the subcategory
of presentable stable infinity-categories and cocontinuous functors. -/
theorem exists_isColimitCocone_stablePrL_iff (T : (stablePrL.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ hT : CoherentNerve.vertexOf (C := CatObj.{u}) (CatInfty.obj (stableInclusion.app _ T)) ∈
        (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} IsPresentableStable.{w})).obj (op ⦋0⦌),
      ∀ {K : SSet.{u + 1}} (m : K ⊗ Δ[1] ⟶ CatInfty.{u}),
        (∃ c : K ⊗ Δ[1] ⟶ (stablePrL.{w, u} : SSet.{u + 1}),
          c ≫ stableInclusion = m ∧ IsColimitCocone c T) ↔
        ∃ c : K ⊗ Δ[1] ⟶ (edgeSubcomplex CatInfty.{u}
            (cocontinuousEdges.{w} IsPresentableStable.{w}) : SSet.{u + 1}),
          c ≫ (edgeSubcomplex _ _).ι = m ∧ IsColimitCocone c ⟨_, hT⟩ := by
  obtain ⟨e, he⟩ := exists_iso_stablePrL.{w, u}
  let T' : CatObj.{u} := CatInfty.obj (stableInclusion.app _ T)
  have heT : (e.hom.app _ T).1 = CoherentNerve.vertexOf (C := CatObj.{u}) T' :=
    (congrArg (fun φ : (stablePrL.{w, u} : SSet.{u + 1}) ⟶ CatInfty.{u} => φ.app _ T)
      he).trans (coneSlice.vertex_ext rfl)
  refine ⟨heT ▸ (e.hom.app _ T).2, fun m => ⟨fun ⟨c, h₁, h₂⟩ => ⟨c ≫ e.hom, ?_, ?_⟩,
    fun ⟨c, h₁, h₂⟩ => ⟨c ≫ e.inv, ?_, ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) he).trans h₁)
  · have := ComplementaryLemmas.isColimitCocone_comp_of_isIso e.hom h₂
    rwa [show e.hom.app _ T = ⟨_, _⟩ from Subtype.ext heT] at this
  · rw [Category.assoc, (Iso.inv_comp_eq e).2 he.symm]
    exact h₁
  · have : e.inv.app _ ⟨_, heT ▸ (e.hom.app _ T).2⟩ = T :=
      (congrArg (e.inv.app _) (Subtype.ext heT.symm)).trans (congrArg
        (fun φ : (stablePrL.{w, u} : SSet.{u + 1}) ⟶ _ => φ.app _ T) e.hom_inv_id)
    rw [← this]
    exact ComplementaryLemmas.isColimitCocone_comp_of_isIso e.inv h₂

end InfinityCat.BarRealization
