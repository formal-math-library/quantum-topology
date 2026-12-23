import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Ordered elements of a composite functor

For a functor `Φ : B ⥤ B'` and a functor `F` from `B'` to partial orders, the nerve of the
ordered elements of `Φ ⋙ F` is the pullback of that of `F` along the nerve of `Φ`.

## Main results

* `InfinityCat.OrderedElements.isPullback_nerveMap_precomp`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.OrderedElements

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] (Φ : B ⥤ B')
  (F : B' ⥤ PartOrd.{u})

/-- The functor of ordered elements over `Φ`. -/
def precomp : OrderedElements (Φ ⋙ F) ⥤ OrderedElements F where
  obj x := ⟨Φ.obj x.base, x.val⟩
  map f := ⟨Φ.map f.1, f.2⟩
  map_id x := Subtype.ext (Φ.map_id x.base)
  map_comp f g := Subtype.ext (Φ.map_comp f.1 g.1)

/-- The nerve of the ordered elements of `Φ ⋙ F` is a pullback. -/
theorem isPullback_nerveMap_precomp :
    IsPullback (nerveMap (precomp Φ F)) (nerveMap (π (Φ ⋙ F))) (nerveMap (π F))
      (nerveMap Φ) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows (OrderedElements (Φ ⋙ F)) Δ.unop.len at s t
    change s ⋙ precomp Φ F = t ⋙ precomp Φ F at h₁
    change s ⋙ π (Φ ⋙ F) = t ⋙ π (Φ ⋙ F) at h₂
    refine functor_ext _ h₂ fun i => ?_
    have hb := Functor.congr_obj h₂ i
    have hv := Functor.congr_obj h₁ i
    change (s.obj i).base = (t.obj i).base at hb
    change (⟨Φ.obj (s.obj i).base, (s.obj i).val⟩ : OrderedElements F) =
      ⟨Φ.obj (t.obj i).base, (t.obj i).val⟩ at hv
    generalize s.obj i = x at hb hv
    generalize t.obj i = y at hb hv
    obtain ⟨b, v⟩ := x
    obtain ⟨b', v'⟩ := y
    obtain rfl : b = b' := hb
    exact congrArg (OrderedElements.mk b) (val_injective F hv)
  · intro σ τ h
    change ComposableArrows (OrderedElements F) Δ.unop.len at σ
    change ComposableArrows B Δ.unop.len at τ
    change σ ⋙ π F = τ ⋙ Φ at h
    have hb : ∀ i, (σ.obj i).base = Φ.obj (τ.obj i) := Functor.congr_obj h
    have hmono : ∀ {i j : Fin (Δ.unop.len + 1)} (f : i ⟶ j),
        (Φ ⋙ F).map (τ.map f) (F.map (eqToHom (hb i)) (σ.obj i).val) ≤
          F.map (eqToHom (hb j)) (σ.obj j).val := by
      intro i j f
      have hm := Functor.congr_hom h f
      change (σ.map f).1 = eqToHom (hb i) ≫ Φ.map (τ.map f) ≫ eqToHom (hb j).symm at hm
      refine le_trans (le_of_eq ?_) ((F.map (eqToHom (hb j))).hom.monotone (σ.map f).2)
      change F.map (Φ.map (τ.map f)) (F.map _ (σ.obj i).val) =
        F.map (eqToHom (hb j)) (F.map (σ.map f).1 (σ.obj i).val)
      rw [map_map_apply, map_map_apply, hm]
      simp
    refine ⟨lift (Φ ⋙ F) τ (fun i => F.map (eqToHom (hb i)) (σ.obj i).val) hmono, ?_, rfl⟩
    change lift (Φ ⋙ F) τ _ hmono ⋙ precomp Φ F = σ
    exact functor_ext F h.symm fun i => mk_map_eqToHom F (σ.obj i) (hb i)

end InfinityCat.OrderedElements
