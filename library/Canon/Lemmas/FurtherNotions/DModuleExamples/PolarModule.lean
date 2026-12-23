import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension

/-!
# Functions with poles modulo functions

For a function `f` on a scheme the functions with poles along the zeros of `f` form a D-module that
contains the functions. The quotient is the module of principal parts along the zeros of `f`. For
the coordinate of the line it is not zero.

## Main definitions

* `ClassicalLanglands.polarFunctions`: the functions with poles.
* `ClassicalLanglands.principalParts`: the functions with poles modulo the functions.

## Main results

* `ClassicalLanglands.not_isZero_principalParts_line`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (f : Γ(X.left, ⊤))

/-- The functions with poles along the zeros of `f`. -/
abbrev polarFunctions : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (extendFromOpen (X.left.basicOpen f) (differentialOperatorSheaf X)).obj (structureModule X)

/-- The functions among those with poles. -/
abbrev toPolar : structureModule X ⟶ polarFunctions X f :=
  (extendFromOpenUnit (X.left.basicOpen f) (differentialOperatorSheaf X)).app (structureModule X)

/-- The principal parts along the zeros of `f`: functions with poles there modulo functions. -/
abbrev principalParts : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  cokernel (toPolar X f)

end General

section Line

variable (k : Type u) [Field k]

/-- The coordinate of the line. -/
abbrev lineFunction : Γ((affineLineOver k).left, ⊤) := (affineLineCoordinate k).coord 0

theorem isIntegral_line : IsIntegral (affineLineOver k).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))

instance mono_toPolar_line : Mono (toPolar (affineLineOver k) (lineFunction k)) := by
  have := isIntegral_line k
  have hinj : ∀ V, Function.Injective ((toPolar (affineLineOver k) (lineFunction k)).val.app
      (op V)) := fun V a b hab => by
    rcases eq_or_ne V ⊥ with rfl | hV
    · exact @Subsingleton.elim Γ((affineLineOver k).left, ⊥) _ _ _
    rcases eq_or_ne (puncturedLine k) ⊥ with hW | hW
    · exact ((affineLineCoordinate k).basis.ne_zero 0 (by
        rw [(affineLineCoordinate k).basis_apply, (basicOpen_eq_bot_iff _).1 hW, map_zero])).elim
    obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (X := (affineLineOver k).left)
      (puncturedLine k).2 V.2 ((Opens.ne_bot_iff_nonempty _).1 hW)
      ((Opens.ne_bot_iff_nonempty V).1 hV)
    have : Nonempty (puncturedLine k ⊓ V : (affineLineOver k).left.Opens) := ⟨⟨y, hy⟩⟩
    exact map_injective_of_isIntegral (affineLineOver k).left
      (homOfLE (inf_le_right : puncturedLine k ⊓ V ≤ V)) hab
  exact ⟨fun g h e => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ =>
    ModuleCat.hom_ext (LinearMap.ext fun s => hinj V congr(($e).val.app (op V) s)))⟩

theorem not_isIso_toPolar_line : ¬ IsIso (toPolar (affineLineOver k) (lineFunction k)) := fun _ => by
  have : IsIso ((toPolar (affineLineOver k) (lineFunction k)).val.app (op ⊤)) :=
    inferInstanceAs (IsIso ((SheafOfModules.evaluation _ (op ⊤)).map (toPolar _ _)))
  exact not_bijective_unit_app k (ConcreteCategory.bijective_of_isIso _)

/-- There are functions with a pole at the origin of the line. -/
theorem not_isZero_principalParts_line :
    ¬ IsZero (principalParts (affineLineOver k) (lineFunction k)) := fun h => by
  have : Epi (toPolar (affineLineOver k) (lineFunction k)) :=
    Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt _ _)
  exact not_isIso_toPolar_line k (isIso_of_mono_of_epi _)

end Line

end ClassicalLanglands
