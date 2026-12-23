import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Colimits
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.UnitAndValues
import Canon.Lemmas.FoundationalLemmas.TensorPresentableTensor
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.OperadicColimitPrism

/-!
# Operadic colimits of rational vector spaces

A cocone of multilinear maps from a diagram of families of rational vector spaces to one vector
space `W` is an operadic colimit diagram if every other such cocone factors uniquely through a
linear map out of `W`: the tensor products of the members have `W` as colimit, and tensoring with a
vector space preserves colimits.

## Main results

* `InfinityCat.AreNaturallyEquivalent.isColimitCocone_iff`
* `FoundationalLemmas.TensorPresentable.RatVect.isOperadicColimit_of_existsUnique`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Naturally equivalent maps preserve the same colimit cocones. -/
theorem AreNaturallyEquivalent.isColimitCocone_iff {K X Y : SSet.{u}} [Quasicategory Y]
    {f g : X ⟶ Y} (e : AreNaturallyEquivalent f g) {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (h ≫ f) (f.app _ x) ↔ IsColimitCocone (h ≫ g) (g.app _ x) := by
  obtain ⟨W, rfl, rfl, hW⟩ := e
  have key := FurtherTheory.isColimitCocone_ends_iff (H := h ▷ Δ[1] ≫ W)
    (e := componentEdge W rfl rfl x) (fun k => ?_)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_eq_app_σ W x) (hW x)) ?_
  · rwa [ι₀_comp_assoc, ι₁_comp_assoc] at key
  · refine isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv ?_) (hW (h.app _ k))
    rw [lift_whiskerRight_assoc, const_comp]
  · rw [← comp_whiskerRight_assoc, hx]
    refine Eq.trans ?_ (congrArg (snd K Δ[1] ≫ ·)
      (SSet.yonedaEquiv.symm_apply_eq.2 (component_eq_app_σ W x).symm)).symm
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    rfl

end InfinityCat

namespace FoundationalLemmas.TensorPresentable.RatVect

open InfinityCat

/-- **Operadic colimits of rational vector spaces.**  A cocone of families of vector spaces over `ℚ`
is an operadic colimit diagram if every other one over the same pointed maps factors uniquely
through it. -/
theorem isOperadicColimit_of_existsUnique {J : Type 1} [Category.{0} J] {p : J ⥤ Fam} {W : Vect}
    (c : p ⟶ (Functor.const J).obj (single.obj W))
    (h : ∀ (b : Vect) (β : p ⟶ (Functor.const J).obj (single.obj b)),
      (∀ j, (β.app j).index = (c.app j).index) →
        ∃! g : W ⟶ b, ∀ j, c.app j ≫ single.map g = β.app j) :
    IsOperadicColimit (nerveMap p) (nerveHomotopy c)
      (underlyingIso.hom.app _ (nerveEquiv.symm W)) := by
  have : InnerFibration proj := isCoCartesianFibration_proj.1
  have : Quasicategory (underlying proj : SSet.{1}) := quasicategory_fibre proj _
  have hι : ∀ V : Vect, (underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm V)).1 =
      nerveEquiv.symm (single.obj V) := fun V =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app underlyingIso_hom_ι (op ⦋0⦌)) _).trans
      (nerveMap_app_symm single V)
  have hW : underlyingIso.inv.app (op ⦋0⦌) (underlyingIso.hom.app _ (nerveEquiv.symm W)) =
      nerveEquiv.symm W := Iso.hom_inv_id_app_apply underlyingIso (op ⦋0⦌) _
  obtain ⟨σ, h', hσ₁, hσ, hσ₀, hh⟩ := exists_coCartesian_prism (q := proj) (nerveHomotopy c)
    (y := underlyingIso.hom.app _ (nerveEquiv.symm W))
    ((ι₁_nerveHomotopy c).trans ((nerveMap_const _).trans (congrArg SSet.const (hι W).symm)))
  -- the cocone of vector spaces
  let g : nerve J ⊗ Δ[1] ⟶ nerve Vect := h' ≫ underlyingIso.inv
  let F : J ⥤ Vect := functorOfNerveMap (ι₀ ≫ g)
  have hg : g ≫ nerveMap single = h' ≫ (underlying proj).ι := by
    rw [← underlyingIso_hom_ι, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨⟨b, t⟩, ht, hb⟩ := exists_nerveCocone_eq (F := F) g (nerveEquiv.symm W)
    (nerveMap_functorOfNerveMap _).symm ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ underlyingIso.inv) hh).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hW))))
  obtain rfl : b = W := nerveEquiv.symm.injective hb
  -- the coCartesian transformation
  have h₁ : ι₁ ≫ nerve J ◁ stdSimplex.δ 2 ≫ σ = nerveMap (F ⋙ single) := by
    rw [nerveMap_comp', nerveMap_functorOfNerveMap, Category.assoc, hg, ← hσ₀,
      reassoc_of% ι₀_whiskerLeft_δ_zero]
  let α : p ⟶ F ⋙ single := homotopyTransformation (nerve J ◁ stdSimplex.δ 2 ≫ σ)
    (by rw [reassoc_of% ι₀_whiskerLeft_δ_two, hσ₁, ι₀_nerveHomotopy]) h₁
  have hα : ∀ j, IsCoCartesianEdge proj (ComposableArrows.mk₁ (α.app j)) := fun j => by
    rw [← component_nerveHomotopy α j, ← eq_nerveHomotopy, lift_whiskerLeft_assoc, Category.id_comp]
    exact hσ _
  have hc : α ≫ (single.mapCocone ⟨b, t⟩).ι = c := comp_eq_of_prism σ (eq_nerveHomotopy _ _ _)
    (by rw [hσ₀, ← hg, ← ht]; exact nerveCocone_comp_nerveMap _ _) hσ₁
  have hcol : IsColimitCocone h' (underlyingIso.hom.app _ (nerveEquiv.symm b)) := by
    refine (isColimitCocone_comp_iso_iff underlyingIso.inv h' _).1 ?_
    rw [hW]
    refine (congrArg (IsColimitCocone · _) ht).mp ((isColimitCocone_nerveCocone_iff _).2
      ⟨IsColimit.ofExistsUnique fun s => ?_⟩)
    obtain ⟨f, hf, hu⟩ := h s.pt (α ≫ (single.mapCocone s).ι) fun j => by
      rw [← hc]
      rfl
    have hj (j : J) (f' : b ⟶ s.pt) :
        c.app j ≫ single.map f' = α.app j ≫ single.map (t.app j ≫ f') := by
      rw [← hc, Functor.map_comp, ← Category.assoc]
      rfl
    refine ⟨f, fun j => ?_, fun f' hf' => hu f' fun j => (hj j f').trans
      (congrArg (α.app j ≫ single.map ·) (hf' j))⟩
    have := ((isCoCartesianEdge_nerveMap_mk₁_iff index (α.app j)).1 (hα j)
      (α.app j ≫ single.map (s.ι.app j)) (index.map (single.map (s.ι.app j)))
      (index.map_comp _ _).symm).unique (y₁ := single.map (t.app j ≫ f))
        ⟨rfl, (hj j f).symm.trans (hf j)⟩ ⟨rfl, rfl⟩
    exact congrFun ((fam 1).map_injective this) 0
  have key := (isOperadicColimit_prism_iff hσ hσ₀ (underlyingIso.hom.app _ (nerveEquiv.symm b))).2
    ⟨hcol, fun V T hT => ?_⟩
  · rwa [hσ₁, ι₀_nerveHomotopy] at key
  · obtain ⟨T₀, hT₀, hT₀'⟩ := exists_isTensorProduct
    obtain ⟨V, rfl⟩ : ∃ V' : Vect, underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm V') = V :=
      ⟨nerveEquiv (underlyingIso.inv.app _ V),
        (congrArg (underlyingIso.hom.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _)).trans
          (Iso.inv_hom_id_app_apply underlyingIso (op ⦋0⦌) V)⟩
    refine ((areNaturallyEquivalent_of_isTensorFunctor hT₀ hT).isColimitCocone_iff hh).1 ?_
    rw [hT₀']
    exact PreservesColimitsOfShape.iso_comp_iso underlyingIso.symm underlyingIso
      (preservesColimitsOfShape_tensorWith _ V) h' _ hcol

end FoundationalLemmas.TensorPresentable.RatVect
