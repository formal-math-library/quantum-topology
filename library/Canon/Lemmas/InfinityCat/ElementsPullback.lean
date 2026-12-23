import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The nerve of the category of elements of a composite functor

For functors `Φ : B ⥤ B'` and `G : B' ⥤ Type`, the nerve of the category of elements of
`Φ ⋙ G` is the pullback, along the nerve of `Φ`, of the nerve of the category of elements of
`G`.

## Main results

* `InfinityCat.isPullback_nerveMap_elements_precomp`: the pullback square.
* `InfinityCat.isPullback_nerveMap_elements_of_iso`: the same for a functor naturally
  isomorphic to `Φ ⋙ G`.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {B B' : Type u} [Category.{v} B] [Category.{v} B'] (Φ : B ⥤ B') (G : B' ⥤ Type u)

/-- The nerve of the category of elements of `Φ ⋙ G` is the pullback of the nerve of the
category of elements of `G` along the nerve of `Φ`: a chain of morphisms of elements of
`Φ ⋙ G` is a chain of morphisms of `B` with a chain of morphisms of elements of `G` over its
image. -/
theorem isPullback_nerveMap_elements_precomp :
    IsPullback (nerveMap (Functor.Elements.precomp Φ G))
      (nerveMap (CategoryOfElements.π (Φ ⋙ G))) (nerveMap (CategoryOfElements.π G))
      (nerveMap Φ) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (Φ ⋙ G).Elements Δ.unop.len at s t
    change s ⋙ Functor.Elements.precomp Φ G = t ⋙ Functor.Elements.precomp Φ G at h₁
    change s ⋙ CategoryOfElements.π (Φ ⋙ G) = t ⋙ CategoryOfElements.π (Φ ⋙ G) at h₂
    refine elements_simplex_ext (Φ ⋙ G) s t h₂ (Sigma.ext ?_ ?_)
    · exact congrArg (fun x : ComposableArrows B Δ.unop.len => x.obj 0) h₂
    · exact (Sigma.ext_iff.1
        (congrArg (fun x : ComposableArrows G.Elements Δ.unop.len => x.obj 0) h₁)).2
  · intro σ τ h
    change ComposableArrows G.Elements Δ.unop.len at σ
    change ComposableArrows B Δ.unop.len at τ
    change σ ⋙ CategoryOfElements.π G = τ ⋙ Φ at h
    have h0 : (σ.obj 0).1 = Φ.obj (τ.obj 0) :=
      congrArg (fun x : ComposableArrows B' Δ.unop.len => x.obj 0) h
    refine ⟨liftElements (Φ ⋙ G) τ (cast (congrArg G.obj h0) (σ.obj 0).2), ?_, rfl⟩
    change liftElements (Φ ⋙ G) τ _ ⋙ Functor.Elements.precomp Φ G = σ
    refine elements_simplex_ext G _ σ h.symm (Sigma.ext h0.symm ?_)
    change HEq (G.map (Φ.map (τ.map (homOfLE (Fin.zero_le 0)))) _) _
    have hid : τ.map (homOfLE (Fin.zero_le (0 : Fin (Δ.unop.len + 1)))) = 𝟙 _ := τ.map_id 0
    rw [hid, Φ.map_id, G.map_id]
    exact cast_heq _ _

/-- A functor `F` naturally isomorphic to `Φ ⋙ G` has the same pullback property: the nerve of
its category of elements is a pullback of the nerve of the category of elements of `G` along
the nerve of `Φ`. -/
theorem isPullback_nerveMap_elements_of_iso {F : B ⥤ Type u} (e : F ≅ Φ ⋙ G) :
    IsPullback (nerveMap (NatTrans.mapElements e.hom) ≫ nerveMap (Functor.Elements.precomp Φ G))
      (nerveMap (CategoryOfElements.π F)) (nerveMap (CategoryOfElements.π G))
      (nerveMap Φ) := by
  have hiso : IsIso (nerveMap (NatTrans.mapElements e.hom)) :=
    (nerveFunctor.mapIso (Functor.elementsFunctor.mapIso e)).isIso_hom
  have left : IsPullback (nerveMap (NatTrans.mapElements e.hom))
      (nerveMap (CategoryOfElements.π F)) (nerveMap (CategoryOfElements.π (Φ ⋙ G)))
      (𝟙 (nerve B)) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have := left.paste_horiz (isPullback_nerveMap_elements_precomp Φ G)
  rwa [Category.id_comp] at this

end InfinityCat
