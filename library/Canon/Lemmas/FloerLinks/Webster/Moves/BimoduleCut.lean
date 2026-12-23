/-
Resolutions of graded bimodules cut at a finite degree.
-/
import Canon.GradedModule.GradedBimoduleCat
import Canon.Lemmas.FloerLinks.Webster.Moves.CutResolution

/-!
# Resolutions of bimodules cut at a finite degree

A resolution of a graded bimodule by bimodules, cut at a degree, whose terms below the cut are
projective as right modules, is a cut resolution of the underlying right module on which the
algebra on the left acts by lifts.

## Main definitions

* `FloerLinks.Webster.BimoduleCutResolution`: such a resolution.
* `FloerLinks.Webster.BimoduleCutResolution.right`: its resolution of the right module.
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite RightGradedModuleCat RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

variable {k : Type v} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

/-- A resolution of a graded bimodule by bimodules, cut at the degree `t`: exact, zero above `t`,
and below `t` projective as right modules. -/
structure BimoduleCutResolution (G : GradedBimodule 𝒜 ℬ ℤ) (t : ℕ) where
  /-- The terms. -/
  term : ℕ → GradedBimodule 𝒜 ℬ ℤ
  /-- The differentials. -/
  d : ∀ q, term (q + 1) ⟶ term q
  /-- The augmentation. -/
  aug : term 0 ⟶ G
  /-- The augmentation is onto. -/
  surjective_aug : Function.Surjective aug.1
  /-- It is exact at the first term. -/
  exact_aug : Function.Exact (d 0).1 aug.1
  /-- It is exact at the other terms. -/
  exact : ∀ q, Function.Exact (d (q + 1)).1 (d q).1
  /-- Nothing is above the cut. -/
  subsingleton : ∀ q, t < q → Subsingleton (term q).carrier
  /-- The terms below the cut are projective on the right. -/
  projective : ∀ q, q < t → Module.Projective Bᵐᵒᵖ (term q).carrier

namespace BimoduleCutResolution

variable {G : GradedBimodule 𝒜 ℬ ℤ} {t : ℕ} (S : BimoduleCutResolution G t)

/-- The resolution of the underlying right module. -/
abbrev right : RightCutResolution G.toRight t where
  term q := (S.term q).toRight
  d q := toRightHom (S.d q)
  aug := toRightHom S.aug
  surjective_aug := S.surjective_aug
  exact_aug := S.exact_aug
  exact := S.exact
  subsingleton := S.subsingleton
  projective := S.projective

/-- An element acting on the left, on right modules. -/
def leftMap (G : GradedBimodule 𝒜 ℬ ℤ) (a : A) : G.carrier →ₗ[Bᵐᵒᵖ] G.carrier :=
  DistribSMul.toLinearMap Bᵐᵒᵖ G.carrier a

/-- The left action lifts itself. -/
theorem isLift_leftMap (a : A) :
    RightCutResolution.IsLift (R := S.right) (R' := S.right) (leftMap G a)
      fun q => leftMap (S.term q) a :=
  ⟨fun x => S.aug.2.1 a x, fun q x => (S.d q).2.1 a x⟩

end BimoduleCutResolution

end FloerLinks.Webster

end
