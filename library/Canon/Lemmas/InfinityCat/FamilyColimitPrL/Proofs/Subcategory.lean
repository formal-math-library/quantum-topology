import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowersNerve
import Canon.Lemmas.InfinityCat.BarRealization.StablePrL
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# The infinity-category of presentable infinity-categories as a subcategory

`InfinityCat.PrL` is the subcategory of the infinity-category of infinity-categories on the
presentable ones and the functors between them that preserve small colimits, and colimit cocones in
it are colimit cocones in this subcategory.

## Main definitions and results

* `InfinityCat.presentableSubcategory`: this subcategory.
* `InfinityCat.exists_iso_prL`
* `InfinityCat.exists_isColimitCocone_prL_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open InfinityCat.BarRealization

namespace InfinityCat

/-- The simplicial set `C` is a presentable infinity-category. -/
def IsPresentableCategory (C : SSet.{u}) : Prop :=
  ∃ _ : C.Quasicategory, IsPresentable.{w} C

/-- The subcategory of the infinity-category of infinity-categories on the presentable ones and the
functors between them that preserve small colimits. -/
noncomputable abbrev presentableSubcategory : (CatInfty.{u}).Subcomplex :=
  edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} IsPresentableCategory.{w})

/-- **Presentable infinity-categories and cocontinuous functors** form the subcategory of the
infinity-category of infinity-categories on these objects and morphisms. -/
theorem exists_iso_prL :
    ∃ e : PrL.{w, u} ≅ (presentableSubcategory.{w, u} : SSet.{u + 1}),
      e.hom ≫ presentableSubcategory.ι = PrL.inclusion.{w, u} := by
  let D := presentableSubcategory.{w, u}
  obtain ⟨p, hp⟩ := exists_lift_prL_inclusion.{w} D.ι
    (fun v => mem_edgeSubcomplex_cocontinuousEdges_iff.1 v.2)
    fun s => (edge_mem_of_mem_edgeSubcomplex s.2).2.2
  have hobj : ∀ x : PrL.{w, u} _⦋0⦌,
      IsPresentableCategory.{w} (CatInfty.obj (PrL.inclusion.app _ x)).obj :=
    fun x => (show PresentableObj.{w, u} from EnrichedFunctor.obj x ⟨⟨0⟩⟩).2
  have h : Subcomplex.range PrL.inclusion.{w, u} ≤ D := range_le_edgeSubcomplex _ _ fun s =>
    ⟨hobj (PrL.{w, u}.δ 1 s), hobj (PrL.{w, u}.δ 0 s), preservesSmallColimits_mapOf s⟩
  refine ⟨⟨Subcomplex.lift PrL.inclusion h, p, ?_, ?_⟩, Subcomplex.lift_ι _ h⟩
  · rw [← cancel_mono PrL.inclusion, Category.assoc, hp, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, hp, Category.id_comp]

/-- Colimit cocones in `PrL` are colimit cocones in the subcategory of presentable
infinity-categories and cocontinuous functors. -/
theorem exists_isColimitCocone_prL_iff (T : PresentableObj.{w, u}) :
    ∃ hT : CoherentNerve.vertexOf (C := CatObj.{u}) (EnrichedFunctor.obj PresentableObj.forget T) ∈
        presentableSubcategory.{w, u}.obj (op ⦋0⦌),
      ∀ {K : SSet.{u + 1}} (m : K ⊗ Δ[1] ⟶ CatInfty.{u}),
        (∃ c : K ⊗ Δ[1] ⟶ PrL.{w, u}, c ≫ PrL.inclusion = m ∧
          IsColimitCocone c (CoherentNerve.vertexOf (C := PresentableObj.{w, u}) T)) ↔
        ∃ c : K ⊗ Δ[1] ⟶ (presentableSubcategory.{w, u} : SSet.{u + 1}),
          c ≫ presentableSubcategory.ι = m ∧ IsColimitCocone c ⟨_, hT⟩ := by
  obtain ⟨e, he⟩ := exists_iso_prL.{w, u}
  let x : PrL.{w, u} _⦋0⦌ := CoherentNerve.vertexOf (C := PresentableObj.{w, u}) T
  have hx : (e.hom.app _ x).1 = CoherentNerve.vertexOf (C := CatObj.{u})
      (EnrichedFunctor.obj PresentableObj.forget T) :=
    (congrArg (fun φ : PrL.{w, u} ⟶ CatInfty.{u} => φ.app _ x) he).trans (coneSlice.vertex_ext rfl)
  refine ⟨hx ▸ (e.hom.app _ x).2, fun m => ⟨fun ⟨c, h₁, h₂⟩ => ⟨c ≫ e.hom, ?_, ?_⟩,
    fun ⟨c, h₁, h₂⟩ => ⟨c ≫ e.inv, ?_, ?_⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) he).trans h₁)
  · have := ComplementaryLemmas.isColimitCocone_comp_of_isIso e.hom h₂
    rwa [show e.hom.app _ x = ⟨_, _⟩ from Subtype.ext hx] at this
  · rw [Category.assoc, (Iso.inv_comp_eq e).2 he.symm]
    exact h₁
  · have := ComplementaryLemmas.isColimitCocone_comp_of_isIso e.inv h₂
    rwa [show e.inv.app _ ⟨_, _⟩ = x from (congrArg (e.inv.app _) (Subtype.ext hx.symm)).trans
      (congrArg (fun φ : PrL.{w, u} ⟶ _ => φ.app _ x) e.hom_inv_id)] at this

end InfinityCat
