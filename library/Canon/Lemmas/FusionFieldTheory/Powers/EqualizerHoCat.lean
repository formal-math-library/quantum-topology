/-
Morphisms of homotopy categories of fibred equalisers.
-/
import Canon.Lemmas.FusionFieldTheory.Powers.EqualizerComponents
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoCat
import Canon.HigherCat.Core
import Canon.Lemmas.HigherCat.HomSpaceKan

/-!
# Morphisms of homotopy categories of fibred equalisers

Let a map of simplicial spaces be a levelwise fibred equaliser. The comparison of morphisms of
homotopy categories is injective when parallel paths between arrows of the target are homotopic.

* `FusionFieldTheory.homCongr_map_homMk`: images of classes of arrows, with named ends.
* `FusionFieldTheory.eq_of_map_eq_of_fibredEqualizer`: injectivity.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FusionFieldTheory

variable {n : ℕ}

/-- The image of a class of arrows between named images of objects. -/
theorem homCongr_map_homMk {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (a : (X.homSpace x y).Obj) :
    (eqToIso (congrArg hoCat.mk hx)).homCongr (eqToIso (congrArg hoCat.mk hy))
        ((hoCat.map f).map (hoCat.homMk a)) =
      hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) a) := by
  subst hx hy
  refine Eq.trans ?_ (hoCat.map_map_homMk f a)
  exact Eq.trans (Category.id_comp ((hoCat.map f).map (hoCat.homMk a) ≫ 𝟙 (hoCat.mk (objMap f y))))
    (Category.comp_id _)

variable {P L X : NUpleSimplicialSpace.{u} 1} {r : P ⟶ L} {e₀ e₁ : L ⟶ X}
  (h : ∀ j, IsFibredEqualizer (r.app j) (e₀.app j) (e₁.app j))
  {x y : P.Obj} {x' y' : L.Obj} {x'' y'' : X.Obj}
  (hx : objMap r x = x') (hy : objMap r y = y') (hx₀ : objMap e₀ x' = x'')
  (hy₀ : objMap e₀ y' = y'') (hx₁ : objMap e₁ x' = x'') (hy₁ : objMap e₁ y' = y'')

include h hx hy hx₀ hy₀ hx₁ hy₁ in
/-- **Injectivity.** When parallel paths between arrows of the target are homotopic, morphisms
of the equaliser with equal images in the middle are equal. -/
theorem eq_of_map_eq_of_fibredEqualizer (hP : IsSegalSpace P.zeroSlice)
    (hL : IsSegalSpace L.zeroSlice) (kL : ∀ M, SSet.KanComplex (L.obj M))
    (hfill : ∀ u v : (X.homSpace x'' y'').core _⦋1⦌,
      (X.homSpace x'' y'').core.δ 1 u = (X.homSpace x'' y'').core.δ 1 v →
      (X.homSpace x'' y'').core.δ 0 u = (X.homSpace x'' y'').core.δ 0 v →
      ∃ S : (X.homSpace x'' y'').core _⦋2⦌, (X.homSpace x'' y'').core.δ 2 S = u ∧
        (X.homSpace x'' y'').core.δ 1 S = v ∧
        (X.homSpace x'' y'').core.δ 0 S =
          (X.homSpace x'' y'').core.σ 0 ((X.homSpace x'' y'').core.δ 0 u))
    {ψ ψ' : hoCat.mk x ⟶ hoCat.mk y} (e : (hoCat.map r).map ψ = (hoCat.map r).map ψ') :
    ψ = ψ' := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hP ψ
  obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hP ψ'
  have e' : hoCat.homMk (objMap (homSpaceMapOfEq r hx hy) a) =
      hoCat.homMk (objMap (homSpaceMapOfEq r hx hy) b) := by
    rw [← homCongr_map_homMk r hx hy, ← homCongr_map_homMk r hx hy]
    exact congrArg _ e
  have : SSet.KanComplex ((L.homSpace x' y').obj (op (zeroIndex 0))) :=
    kanComplex_homSpace_obj kL x' y' _
  refine congrArg (fun q ↦ (CategoryTheory.Quotient.functor (hoRel P)).map
    ((Paths.of (HoQuiver P)).map q)) (hoCat.class_eq_of_π₀_mk_eq ?_)
  exact (isFibredEqualizer_homSpaceMapOfEq h hx hy hx₀ hy₀ hx₁ hy₁
    (op (zeroIndex 0))).π₀_eq hfill (hoCat.π₀_mk_eq_of_homMk_eq hL e')

end FusionFieldTheory
