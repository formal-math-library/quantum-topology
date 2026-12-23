import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.TensorCat.TC.Presentation

/-!
# Composites and invertible arrows in homotopy categories

* `π₀_mk_app_eq`: a map carries vertices in one path component to vertices in one path component.
* `isIso_hoCat_homMk_of_isInvertibleArrow`: an invertible arrow has an invertible class.
* `isSymmetricMonoidal_iff_of_levelwise`: a levelwise weak equivalence of functors from `Γ` with
  Kan levels preserves and reflects symmetric monoidality.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable (X : SimplicialObject SSet.{u})

variable {X} (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))

/-- A map carries vertices in one path component to vertices in one path component. -/
theorem π₀_mk_app_eq {A B : SSet.{u}} (φ : A ⟶ B) {a b : A _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (φ.app _ a) = SSet.π₀.mk (φ.app _ b) := by
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

noncomputable section

universe u

open CategoryTheory HigherCat.NUpleSimplicialSpace

open _root_.TensorCat (IsCompositeArrow foldMorphism)

open _root_.TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare IsNaturalComposite)

namespace HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A composite arrow has the composite class. -/
theorem hoCat_homMk_comp_of_isCompositeArrow {x y z : X.Obj} {f : (X.homSpace x y).Obj}
    {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj} (H : IsCompositeArrow X f g h) :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  obtain ⟨t, h₁, h₂, h₃⟩ := H
  rw [← hoCat.homMk_eq_of_isEquivalentObj h₁, ← hoCat.homMk_eq_of_isEquivalentObj h₂,
    ← hoCat.homMk_eq_of_isEquivalentObj h₃, hoCat.homMk_comp]

/-- A commuting square of arrows gives a commuting square in the homotopy category. -/
theorem hoCat_homMk_comp_eq_of_isCommutingSquare {a b c d : X.Obj} {f : (X.homSpace a b).Obj}
    {g : (X.homSpace b d).Obj} {f' : (X.homSpace a c).Obj} {g' : (X.homSpace c d).Obj}
    (H : IsCommutingSquare X f g f' g') :
    hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk f' ≫ hoCat.homMk g' := by
  obtain ⟨h, h₁, h₂⟩ := H
  rw [hoCat_homMk_comp_of_isCompositeArrow h₁, hoCat_homMk_comp_of_isCompositeArrow h₂]

/-- An invertible arrow has an invertible class. -/
theorem isIso_hoCat_homMk_of_isInvertibleArrow {x y : X.Obj} {f : (X.homSpace x y).Obj}
    (H : IsInvertibleArrow X f) : IsIso (hoCat.homMk f) := by
  obtain ⟨g, h₁, h₂⟩ := H
  exact ⟨hoCat.homMk g, (hoCat_homMk_comp_of_isCompositeArrow h₁).trans (hoCat.homMk_idHom x),
    (hoCat_homMk_comp_of_isCompositeArrow h₂).trans (hoCat.homMk_idHom y)⟩

end HigherCat

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u w₁ v₁ w₂ v₂

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ}

/-- A levelwise weak equivalence of functors from `Γ` with Kan levels preserves and reflects
symmetric monoidality. -/
theorem isSymmetricMonoidal_iff_of_levelwise {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : A ⟶ B) (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k))
    (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (hf : ∀ m k, IsWeakEquivalence ((f.app m).app k)) :
    IsSymmetricMonoidal A ↔ IsSymmetricMonoidal B := by
  refine and_congr (forall_congr' fun m =>
    isNFoldSegal_iff_of_levelwise (f.app m) (kA m) (kB m) (hf m))
    (forall_congr' fun m => forall_congr' fun k => ?_)
  have h₁ : ∀ _ : Fin m, SSet.KanComplex ((A.obj (1 : ℕ)).obj k) := fun _ => kA _ k
  have h₂ : ∀ _ : Fin m, SSet.KanComplex ((B.obj (1 : ℕ)).obj k) := fun _ => kB _ k
  have hp := isWeakEquivalence_pi_map (f := fun _ : Fin m => (f.app (1 : ℕ)).app k) fun _ => hf _ k
  have e : (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) ≫
      Limits.Pi.map (fun _ : Fin m => (f.app (1 : ℕ)).app k) =
        (f.app m).app k ≫
          Pi.lift fun β : Fin m => (B.map (SegalGamma.segalMorphism m β)).app k := by
    ext β : 1
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, limit.lift_π, ← Category.assoc,
      limit.lift_π]
    exact congrArg (fun t => t.app k) (f.naturality (SegalGamma.segalMorphism m β))
  refine ⟨fun h => IsWeakEquivalence.of_comp_left (hf m k) ?_,
    fun h => IsWeakEquivalence.of_comp_right hp ?_⟩
  · rw [← e]
    exact h.comp hp
  · rw [e]
    exact (hf m k).comp h

end HigherCat

end FurtherTheory.FusionLoops
