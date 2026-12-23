import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Nerves of cosieves and of full subcategories

A fully faithful functor, injective on objects, whose image contains the target of every map out
of it, has a nerve with unique lifts from the first vertex.  The nerve of a full subcategory
given by an inverse image is a pullback.

## Main results

* `InfinityCat.isDiscreteLeftFibration_nerveMap_of_cosieve`.
* `InfinityCat.IsDiscreteLeftFibration.comp`, `InfinityCat.IsDiscreteLeftFibration.prod_id`.
* `InfinityCat.isPullback_nerveMap_lift_inverseImage`: the pullback square.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The nerve of a cosieve has unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_nerveMap_of_cosieve {C D : Type u} [Category.{v} C]
    [Category.{v} D] (F : C ⥤ D) [F.Full] [F.Faithful] (hinj : Function.Injective F.obj)
    (hout : ∀ (c : C) (d : D), (F.obj c ⟶ d) → ∃ c', F.obj c' = d) :
    IsDiscreteLeftFibration (nerveMap F) := by
  intro n τ x hx
  change ComposableArrows D n at τ
  have h0 : F.obj (x.obj 0) = τ.obj 0 :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) hx
  choose g hg using fun i : Fin (n + 1) =>
    hout (x.obj 0) (τ.obj i) (eqToHom h0 ≫ τ.map (homOfLE (Fin.zero_le i)))
  let σ : ComposableArrows C n :=
    { obj := g
      map := fun {i j} f => F.preimage (eqToHom (hg i) ≫ τ.map f ≫ eqToHom (hg j).symm)
      map_id := fun i => F.map_injective (by simp)
      map_comp := fun f f' => F.map_injective (by simp) }
  have hσ : σ ⋙ F = τ := CategoryTheory.Functor.ext hg fun i j f => F.map_preimage _
  refine ⟨σ, ⟨hσ, ComposableArrows.ext₀ (hinj ((hg 0).trans h0.symm))⟩, ?_⟩
  rintro (s : ComposableArrows C n) ⟨hs, -⟩
  change s ⋙ F = τ at hs
  refine CategoryTheory.Functor.ext
    (fun i => hinj ((congrArg (fun z : ComposableArrows D n => z.obj i) hs).trans (hg i).symm))
    fun i j f => F.map_injective ?_
  have e := CategoryTheory.Functor.congr_hom (hs.trans hσ.symm) f
  simpa [eqToHom_map] using e

namespace IsDiscreteLeftFibration

variable {X Y Z : SSet.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}

/-- The property is stable under composition. -/
theorem comp (hp : IsDiscreteLeftFibration p) (hq : IsDiscreteLeftFibration q) :
    IsDiscreteLeftFibration (p ≫ q) := by
  intro n t x hx
  obtain ⟨y, ⟨hy, hy₀⟩, huy⟩ := hq n t (p.app _ x) hx
  obtain ⟨s, ⟨hs, hs₀⟩, hus⟩ := hp n y x hy₀.symm
  refine ⟨s, ⟨by rw [NatTrans.comp_app_apply, hs, hy], hs₀⟩, fun s' hs' => hus s' ⟨?_, hs'.2⟩⟩
  exact huy _ ⟨hs'.1, by rw [vertexOf_app, hs'.2]⟩

/-- The property is kept by a product with a fixed simplicial set. -/
theorem prod_id (hp : IsDiscreteLeftFibration p) (W : SSet.{u}) :
    IsDiscreteLeftFibration (lift (fst X W ≫ p) (snd X W)) := by
  intro n t x hx
  obtain ⟨s, ⟨hs, hs₀⟩, hus⟩ := hp n t.1 x.1 (congrArg Prod.fst hx)
  refine ⟨(s, t.2), ⟨Prod.ext hs rfl, Prod.ext hs₀ ?_⟩, fun s' hs' => Prod.ext
    (hus s'.1 ⟨congrArg Prod.fst hs'.1, congrArg Prod.fst hs'.2⟩) (Eq.trans rfl (congrArg (fun z : (Y ⊗ W).obj _ => z.2) hs'.1))⟩
  exact (congrArg Prod.snd hx).symm

end IsDiscreteLeftFibration

/-- The nerve of a full subcategory given by an inverse image is a pullback. -/
theorem isPullback_nerveMap_lift_inverseImage {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) (P : ObjectProperty D) :
    IsPullback (nerveMap (P.lift ((P.inverseImage F).ι ⋙ F) fun c => c.property))
      (nerveMap (P.inverseImage F).ι) (nerveMap P.ι) (nerveMap F) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨-, h⟩
    change ComposableArrows (P.inverseImage F).FullSubcategory Δ.unop.len at s t
    change s ⋙ (P.inverseImage F).ι = t ⋙ (P.inverseImage F).ι at h
    refine CategoryTheory.Functor.ext (fun i => ObjectProperty.FullSubcategory.ext
      (congrArg (fun z : ComposableArrows C Δ.unop.len => z.obj i) h))
      fun i j f => (P.inverseImage F).ι.map_injective ?_
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h f
  · intro σ τ h
    change ComposableArrows P.FullSubcategory Δ.unop.len at σ
    change ComposableArrows C Δ.unop.len at τ
    change σ ⋙ P.ι = τ ⋙ F at h
    refine ⟨(P.inverseImage F).lift τ fun i => ?_, ?_, rfl⟩
    · change P ((τ ⋙ F).obj i)
      rw [← congrArg (fun z : ComposableArrows D Δ.unop.len => z.obj i) h]
      exact (σ.obj i).property
    · change (P.inverseImage F).lift τ _ ⋙ P.lift _ _ = σ
      refine CategoryTheory.Functor.ext (fun i => ObjectProperty.FullSubcategory.ext
        (congrArg (fun z : ComposableArrows D Δ.unop.len => z.obj i) h).symm)
        fun i j f => P.ι.map_injective ?_
      simp only [Functor.map_comp, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom h.symm f

end InfinityCat
