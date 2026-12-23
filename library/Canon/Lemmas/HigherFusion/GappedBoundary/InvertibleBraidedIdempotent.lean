/-
Idempotent objects of invertible braided categories, and a category that fails to be invertible
although its unit has only scalar endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.InvertibleBraided
import Canon.Lemmas.HigherFusion.GappedBoundary.InvertibleIdempotent
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Idempotent objects of invertible braided categories

In an invertible braided category a morphism `ι : 𝟙 ⟶ e` that becomes invertible after
tensoring with `e` is invertible, unless `e` is zero. The arrows of finite-dimensional vector
spaces, tensored pointwise, are therefore not invertible: the arrow `k ⟶ 0` is such an `e`. Their
unit has only the scalars as endomorphisms and is not zero.

## Main results

* `HigherFusion.IsInvertibleBraidedCategory.isIso_or_isZero`: idempotent objects are trivial.
* `HigherFusion.not_isInvertibleBraidedCategory_arrows`: arrows of vector spaces are not
  invertible, by `HigherFusion.arrows_exists_eq_smul_id` not for want of scalars.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

open Functor.LaxMonoidal

noncomputable section

universe u

namespace HigherFusion

variable {k : Type u} [Field k]

/-- In an invertible braided category an object that is idempotent under the unit is zero or
the unit. -/
theorem IsInvertibleBraidedCategory.isIso_or_isZero {B : Type (u + 1)} [Category.{u} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    (h : IsInvertibleBraidedCategory k B) {e : B} (ι : 𝟙_ B ⟶ e) (hι : IsIso (e ◁ ι)) :
    IsIso ι ∨ IsZero e := by
  obtain ⟨-, -, X, I, _, _, _, hI, hX⟩ := h
  have := hI.full
  have := hI.faithful
  have h1 : IsIso (I.obj e ◁ I.map ι) := by
    have : IsIso (I.obj e ◁ I.map ι ≫ μ I e e) := by
      rw [μ_natural_right]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (μ I e e)
  have h2 : IsIso (I.obj e ◁ (ε I ≫ I.map ι)) := by
    rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  rcases isIso_or_isZero_of_isInvertibleObject (X := ⟨X, trivial⟩) hX (ε I ≫ I.map ι) h2 with
    h3 | h3
  · have : IsIso (I.map ι) := IsIso.of_isIso_comp_left (ε I) _
    exact Or.inl (isIso_of_fully_faithful I ι)
  · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (I.map_injective (h3.eq_of_src _ _)))

variable (k) in
/-- Every endomorphism of the unit of the arrows of finite-dimensional vector spaces is a
scalar. -/
theorem arrows_exists_eq_smul_id
    (t : 𝟙_ (ComposableArrows (FGModuleCat.{u} k) 1) ⟶
      𝟙_ (ComposableArrows (FGModuleCat.{u} k) 1)) :
    ∃ z : k, t = z • 𝟙 _ := by
  refine ⟨(show k from (t.app 0).hom.hom (1 : k)), ?_⟩
  have h01 : t.app 0 = t.app 1 := by
    have := t.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    simpa using this.symm
  have h0 : ∀ f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k),
      f = (show k from f.hom.hom (1 : k)) • 𝟙 _ := fun f => by
    apply FGModuleCat.hom_ext
    exact LinearMap.ext_ring
      (show _ = (show k from f.hom.hom (1 : k)) * 1 by simp)
  refine ComposableArrows.hom_ext₁ (h0 (t.app 0)) ?_
  exact h01.symm.trans (h0 (t.app 0))

variable (k) in
/-- The arrows of finite-dimensional vector spaces, tensored pointwise, are not invertible:
tensoring with `k ⟶ 0` inverts the morphism from the unit to it, and it is neither zero nor the
unit. -/
theorem not_isInvertibleBraidedCategory_arrows :
    ¬ IsInvertibleBraidedCategory k (ComposableArrows (FGModuleCat.{u} k) 1) := fun h => by
  let V := FGModuleCat.{u} k
  let z : V := FGModuleCat.of k PUnit.{u + 1}
  have hz : IsZero z := (IsZero.iff_id_eq_zero _).2 (FGModuleCat.hom_ext (LinearMap.ext fun x =>
    Subsingleton.elim (α := PUnit.{u + 1}) _ _))
  let e : ComposableArrows V 1 := ComposableArrows.mk₁ (0 : 𝟙_ V ⟶ z)
  let ι : 𝟙_ (ComposableArrows V 1) ⟶ e :=
    ComposableArrows.homMk₁ (𝟙 (𝟙_ V)) 0 (hz.eq_of_tgt _ _)
  have h1 : ¬ IsZero e := fun he => by
    have : 𝟙 (e.obj 0) = 0 :=
      (congrArg (fun f : e ⟶ e => f.app 0) (he.eq_of_src (𝟙 e) 0)).trans (NatTrans.app_zero _)
    exact one_ne_zero (α := k) (LinearMap.congr_fun (congrArg (fun f => f.hom.hom) this) (1 : k))
  have h2 : ¬ IsIso ι := fun _ => by
    have h3 : IsIso (ι.app 1) := inferInstance
    have : IsZero (𝟙_ V) := hz.of_iso (@asIso _ _ _ _ _ h3)
    exact one_ne_zero (α := k) (LinearMap.congr_fun
      (congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).1 this)) (1 : k))
  have h3 : IsIso (e ◁ ι) := by
    have : ∀ i, IsIso ((e ◁ ι).app i) := fun i => by
      match i with
      | 0 => exact inferInstanceAs (IsIso (𝟙_ V ◁ 𝟙 (𝟙_ V)))
      | 1 =>
        have hzz : ∀ x : V, IsZero (z ⊗ x) := fun x => (tensorRight x).map_isZero hz
        exact ⟨0, (hzz _).eq_of_src _ _, (hzz _).eq_of_src _ _⟩
    exact NatIso.isIso_of_isIso_app _
  rcases h.isIso_or_isZero ι h3 with h4 | h4
  · exact h2 h4
  · exact h1 h4

end HigherFusion

end
