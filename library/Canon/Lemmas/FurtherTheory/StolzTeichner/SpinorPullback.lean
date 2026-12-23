import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderVacuum

/-!
# Pullbacks of spinors along maps of collars

A map of collars restricts to a morphism of the cores, which pulls spinors back.  Rotations of the
circle multiply its Fourier modes by numbers.

## Main results

* `FurtherTheory.Fermion.IsPullback.unique`: pullbacks are unique.
* `FurtherTheory.SuperCylinder.isPullback_rotation`: rotations of the circle.
-/

open TopologicalSpace Set
open scoped ContDiff ComplexConjugate

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {S' S : CSManifold.{u}}

/-- If a map of collars restricts to the morphism `g` of the cores, then it pulls spinors back along
`g`. -/
theorem Fermion.IsPullback.onGlobal_eq {f : Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : Collar.Map f Y' Y} {κ} (e : φ.germ = Quot.mk _ κ) {h : ∀ y, Y'.incl y ∈ κ.1.domain}
    {g : Hom Y'.core Y.core} (hg : κ.1.map.comp (Y'.incl.lift h) = Y.incl.comp g)
    {a : Y.core.oddFunctions ⊤} {a' : Y'.core.oddFunctions ⊤} (H : Fermion.IsPullback φ a a') :
    g.onGlobal a.1 = a'.1 := by
  obtain ⟨U, b, hb, hb'⟩ := H
  obtain ⟨hU, hb⟩ := Germ.isPullback_ofHom.1 hb
  have h₁ : (⊤ : Opens Y'.core.space) ≤ (κ.1.comp (.ofHom Y'.incl)).domain := fun x _ =>
    LocalHom.mem_domain_comp.2 ⟨trivial, h x⟩
  have e' : φ.germ.comp Y'.inclGerm = Quot.mk _ ⟨.ofHom (Y.incl.comp g), fun _ _ => trivial, by
      rintro _ ⟨x, -, rfl⟩; exact ⟨g x.1, rfl⟩⟩ := by
    refine (congrArg (Germ.comp · _) e).trans (Quot.sound ⟨⊤, h₁, le_rfl, fun _ _ => trivial, ?_⟩)
    refine (LocalHom.comp_map_comp_inclusion κ.1 (.ofHom Y'.incl) h₁ le_rfl fun x => h x.1).trans ?_
    have e₁ {M : CSManifold.{u}} (k : Hom Y'.core M) :
        (LocalHom.ofHom k).map.comp (Y'.core.inclusion le_rfl) = k.comp (Y'.core.incl ⊤) :=
      (Hom.comp_assoc _ _ _).trans (congrArg k.comp (incl_comp_inclusion le_rfl))
    refine Eq.trans ?_ (e₁ _).symm
    refine (congrArg κ.1.map.comp ((Hom.lift_congr (e₁ _) _ fun x => h x.1).trans
      (Hom.lift_comp _ h _).symm)).trans ?_
    exact (Hom.comp_assoc _ _ _).symm.trans (congrArg (Hom.comp · _) hg)
  rw [e'] at hb'
  obtain ⟨hU', hb'⟩ := Germ.isPullback_ofHom.1 hb'
  rw [← hb', ← hb]
  exact (Y.incl.onOpen_comp U hU g b).symm

/-- The pullback of a spinor along a map of collars is unique. -/
theorem Fermion.IsPullback.unique {f : Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : Collar.Map f Y' Y} {a : Y.core.oddFunctions ⊤} {a' a'' : Y'.core.oddFunctions ⊤}
    (h : Fermion.IsPullback φ a a') (h' : Fermion.IsPullback φ a a'') : a' = a'' := by
  obtain ⟨κ, e, -, ⟨_, g, hg⟩, -⟩ := φ.exists_isMap
  exact Subtype.ext ((h.onGlobal_eq e hg).symm.trans (h'.onGlobal_eq e hg))

namespace SuperCylinder

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h : ∀ s ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), (τ s).im = 0}

/-- The rotation of the circle by `τ` multiplies the Fourier mode `exp (2πikx) θ` by the number
`exp (2πikτ)`. -/
theorem isPullback_rotation (k : ℤ) : Fermion.IsPullback (rotation 0 hτ h) (mode ⊤ 0 k)
    (wind (k * τ 0) • mode ⊤ 0 k) := by
  refine ⟨⊤, harmonicMode ⊤ 0 k, Germ.isPullback_onOpen (U := ⊤) fun _ => trivial,
    Collar.isPullback_comp_inclGerm.2 ⟨fun _ => trivial, ?_⟩⟩
  refine ((translate 0 hτ).onGlobal_comp (circle ⊤ 0).incl _).trans
    ((congrArg (circle ⊤ 0).incl.onGlobal (translate_harmonicMode hτ k)).trans ?_)
  rw [Complex.conj_eq_iff_im.2 (h 0 trivial)]
  exact map_smul _ _ _

end SuperCylinder

end FurtherTheory

end
