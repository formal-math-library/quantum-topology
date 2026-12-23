import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Links2.Proofs.RibbonGraph.ImageGraph
import Canon.Lemmas.Links2.Proofs.Skein.GraphInSpace
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Map
import Canon.Published2.RibbonSkein.Map

/-!
# Induced maps of the skein modules of a ribbon category

An orientation-preserving embedding of three-manifolds induces a linear map of the skein modules on
closed graphs, given by framed curves and squares, and one of the official skein modules, on
pictures of graphs.  Taking pictures carries one to the other.

## Main results

* `Published2.Links.RibbonSkein.map_mk_eq`: on the class of a graph.
* `Published2.Links.RibbonSkein.comp_map_eq`: on the whole skein module.
-/

universe w v u

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon (ClosedEmbeddedRibbonGraph CouponColour RibbonSkeinModule)
open _root_.RibbonSkein _root_.RibbonSkein.OtherBridge

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N} {φ : M → N}

/-- **The induced maps on the class of a graph.**  Let `F'` carry the class of each graph of `N` to
the classes of its pictures.  Then it carries the image of the class of a graph `T` of `M` to the
official image of the class of each picture of `T`. -/
theorem map_mk_eq {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ {F' : RibbonSkeinModule o'.toOther k V →ₗ[k] skeinModule k θ o'},
      (∀ (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) N)
        (T' : RibbonGraphB.InManifold V o'), IsPictureOf T T' →
          F' (RibbonSkeinModule.mk o'.toOther k T) = skeinModule.mk k θ T') →
      ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
        {T' : RibbonGraphB.InManifold V o}, IsPictureOf T T' →
          F' (RibbonSkeinModule.map k hφ hinj ((o.preserves_toOther_iff o' φ).2 ho)
            (RibbonSkeinModule.mk o.toOther k T)) =
          Published2.RibbonSkein.map k θ hφ hinj ho (skeinModule.mk k θ T') := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  intro F' hF' T T' hT
  have h : Published2.RibbonSkein.map k θ hφ hinj ho (skeinModule.mk k θ T') =
      skeinModule.mk k θ (Published2.RibbonSkein.graphImage T' hφ hinj ho) :=
    skeinModule.lift_mk _ _ _ T'
  rw [RibbonSkeinModule.map_mk, h]
  exact hF' _ _ ((RibbonGraph.isPictureOf_map_iff ⟨univ, isOpen_univ, subset_univ _,
    hφ.contMDiffOn, hinj.injOn, fun p _ => ho p⟩ hφ hinj _).2 hT)

/-- **Taking pictures commutes with the induced maps.**  Let `F` and `F'` carry the class of each
graph of `M` and of `N` to the classes of its pictures.  They carry the induced map of the skein
modules on graphs to the official one. -/
theorem comp_map_eq [T2Space M] [SigmaCompactSpace M] [Nonempty M] {θ : 𝟭 V ≅ 𝟭 V}
    (hθ : TensorCat.IsRibbon θ)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∀ {F : RibbonSkeinModule o.toOther k V →ₗ[k] skeinModule k θ o}
      {F' : RibbonSkeinModule o'.toOther k V →ₗ[k] skeinModule k θ o'},
      (∀ (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
        (T' : RibbonGraphB.InManifold V o), IsPictureOf T T' →
          F (RibbonSkeinModule.mk o.toOther k T) = skeinModule.mk k θ T') →
      (∀ (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) N)
        (T' : RibbonGraphB.InManifold V o'), IsPictureOf T T' →
          F' (RibbonSkeinModule.mk o'.toOther k T) = skeinModule.mk k θ T') →
      F' ∘ₗ RibbonSkeinModule.map k hφ hinj ((o.preserves_toOther_iff o' φ).2 ho) =
        Published2.RibbonSkein.map k θ hφ hinj ho ∘ₗ F := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  intro F F' hF hF'
  refine LinearMap.ext_on RibbonSkeinModule.span_range_mk ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_isUprightIn o T
  obtain ⟨T', hT'⟩ := exists_isPictureOf hψ
  exact (map_mk_eq hθ hφ hinj ho hF' hT').trans (congrArg _ (hF T T' hT').symm)

end Published2.Links.RibbonSkein

end
