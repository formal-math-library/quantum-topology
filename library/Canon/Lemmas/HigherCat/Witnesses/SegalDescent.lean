import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.HigherCat.ObjectSquares

/-!
# Descent of the Segal condition

The Segal condition descends along a map of simplicial spaces that is fully faithful in all degrees
and meets every path component of objects.

## Main results

* `HigherCat.hasSegalSquares_of_isFullyFaithfulAt`
-/

universe u

open CategoryTheory Simplicial Opposite
open AdditionalLemmas.Completion (isHomotopyPullback_map_of_cover surjective_mapπ₀_of_comp_eq
  surjective_mapπ₀_tensorHom)

namespace HigherCat

variable {X Y : SimplicialObject SSet.{u}} {φ : X ⟶ Y}

/-- A power of a map that meets every path component meets every path component. -/
theorem surjective_mapπ₀_vertexPower_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : Function.Surjective (SSet.mapπ₀ f)) (a : SimplexCategoryᵒᵖ) :
    Function.Surjective (SSet.mapπ₀ ((vertexPower.obj a).map f)) := by
  induction a using Opposite.rec with
  | _ a =>
  induction a using SimplexCategory.rec with
  | _ n =>
  induction n with
  | zero =>
    exact surjective_mapπ₀_of_comp_eq (β := (vertexPowerZeroIso B).hom)
      (α := (vertexPowerZeroIso A).hom) (g := f) rfl
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.1
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.2 hf
  | succ n ih =>
    exact surjective_mapπ₀_of_comp_eq (β := (vertexPowerSuccIso n B).hom)
      (α := (vertexPowerSuccIso n A).hom)
      (g := MonoidalCategoryStruct.tensorHom f ((vertexPower.obj (op ⦋n⦌)).map f)) rfl
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.1
      (isWeakEquivalence_of_isIso _).bijective_mapπ₀.2 (surjective_mapπ₀_tensorHom hf ih)

/-- A map that meets every path component, up to weak homotopy equivalences. -/
theorem surjective_mapπ₀_of_isWeakEquivalence {A B A' B' : SSet.{u}} {f : A ⟶ B} {β : B ⟶ B'}
    {α : A ⟶ A'} {g : A' ⟶ B'} (w : f ≫ β = α ≫ g) (hβ : IsWeakEquivalence β)
    (hf : Function.Surjective (SSet.mapπ₀ f)) : Function.Surjective (SSet.mapπ₀ g) := fun c => by
  obtain ⟨b, rfl⟩ := hβ.bijective_mapπ₀.2 c
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨SSet.mapπ₀ α a, by rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, w]⟩

/-- The Segal condition descends to simplicial spaces with Kan levels. -/
theorem isSegalSpace_of_isFullyFaithfulAt (hX : ∀ a, SSet.KanComplex (X.obj a))
    (hY : ∀ a, SSet.KanComplex (Y.obj a)) (hφ : ∀ a, IsFullyFaithfulAt φ a)
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) (h : IsSegalSpace X) :
    IsSegalSpace Y := by
  have kX := hX (op ⦋0⦌)
  have kY := hY (op ⦋0⦌)
  exact ⟨fun n => hY _, fun m n => isHomotopyPullback_map_of_cover (E' := X) (E := Y) (p := φ)
    (q := toVertexObjects X) (r := toVertexObjects Y) (s := vertexPower.flip.map (φ.app (op ⦋0⦌)))
    hφ (fun a => surjective_mapπ₀_vertexPower_map hs a) hX hY (fun a => kanComplex_vertexPower a _)
    (fun a => kanComplex_vertexPower a _) (map_subinterval_comp_map_const Y m n) (h.2 m n)
    ((isSegalSpace_vertexPower_flip_obj _).2 m n) ((isSegalSpace_vertexPower_flip_obj _).2 m n)⟩

/-- **Descent of the Segal condition.** A simplicial space satisfies the Segal condition when a
fully faithful map to it, from one that does, meets every path component of objects. -/
theorem hasSegalSquares_of_isFullyFaithfulAt (hφ : ∀ a, IsFullyFaithfulAt φ a)
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) (h : HasSegalSquares X) :
    HasSegalSquares Y := by
  obtain ⟨R, ι, hR, hι⟩ := exists_functor_isWeakEquivalence_levels.{u}
  have w := ι.naturality φ
  exact (hasSegalSquares_iff_of_isWeakEquivalence (hι Y)).2 (isSegalSpace_of_isFullyFaithfulAt
    (hR X) (hR Y) (fun a => (isFullyFaithfulAt_iff_of_isWeakEquivalence w (hι X) (hι Y) a).1 (hφ a))
    (surjective_mapπ₀_of_isWeakEquivalence (NatTrans.congr_app w (op ⦋0⦌)) (hι Y _) hs)
    ⟨fun n => hR _ _, (hasSegalSquares_iff_of_isWeakEquivalence (hι X)).1 h⟩).2

end HigherCat
