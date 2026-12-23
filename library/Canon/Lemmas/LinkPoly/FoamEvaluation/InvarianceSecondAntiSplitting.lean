/-
The splitting of the square at an antiparallel bigon.
-/
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The splitting of a square at a bigon

Over a choice at the other crossings the four states at a bigon form a square from `A` through
`Y` and `Z` to `C`.  With a retraction of the step `A → Y`, a section of the step `Y → C`, maps
of `V` into and out of `Z` whose composite is an involution and a cross term that vanishes, the
middle `Y × Z` is the sum of the image of `A`, of `V` and of a copy of `C`.  All maps are sums of
composites of the given ones, so they are natural when these are.

* `GlFoam.BigonSquare`: the given maps and identities.
* `GlFoam.BigonSquare.retr_diff`, `GlFoam.BigonSquare.diff_sect`,
  `GlFoam.BigonSquare.proj_incl`: the three identities on `A`, `C` and `V`.
* `GlFoam.BigonSquare.diff_incl`, `GlFoam.BigonSquare.proj_diff`,
  `GlFoam.BigonSquare.retr_incl`, `GlFoam.BigonSquare.proj_sect`,
  `GlFoam.BigonSquare.retr_sect`: the products that vanish.
* `GlFoam.BigonSquare.fst_total`, `GlFoam.BigonSquare.snd_total`: the identity of the middle.
-/

namespace GlFoam

/-- The maps at a square `A → Y × Z → C` and a further module `V` under `Z`. -/
structure BigonSquare (R A Y Z C V : Type) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] [AddCommGroup C] [Module R C]
    [AddCommGroup V] [Module R V] where
  /-- From the first corner to the first middle one. -/
  first₁ : A →ₗ[R] Y
  /-- From the first corner to the second middle one. -/
  first₂ : A →ₗ[R] Z
  /-- From the first middle corner to the last. -/
  last₁ : Y →ₗ[R] C
  /-- From the second middle corner to the last. -/
  last₂ : Z →ₗ[R] C
  /-- The retraction. -/
  back₁ : Y →ₗ[R] A
  /-- The section. -/
  back₂ : C →ₗ[R] Y
  /-- Into the second middle corner. -/
  into : V →ₗ[R] Z
  /-- Out of it. -/
  out : Z →ₗ[R] V
  /-- The square anticommutes. -/
  square : ∀ x, last₁ (first₁ x) + last₂ (first₂ x) = 0
  /-- The retraction undoes the first step. -/
  back₁_first : ∀ x, back₁ (first₁ x) = x
  /-- The last step undoes the section. -/
  last_back₂ : ∀ x, last₁ (back₂ x) = x
  /-- In and out again is an involution. -/
  round : ∀ v, out (into (out (into v))) = v
  /-- The cross term vanishes. -/
  cross : ∀ v, out (first₂ (back₁ (back₂ (last₂ (into v))))) = 0
  /-- Three maps tell the middle apart. -/
  separate : ∀ y z, back₁ y = 0 → out z = 0 → last₁ y + last₂ z = 0 → y = 0 ∧ z = 0

namespace BigonSquare

variable {R A Y Z C V : Type} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] [AddCommGroup C] [Module R C]
  [AddCommGroup V] [Module R V] (S : BigonSquare R A Y Z C V)

/-- The first component of the inclusion. -/
def incl₁ : V →ₗ[R] Y :=
  -S.back₂ ∘ₗ S.last₂ ∘ₗ S.into

/-- The second component of the inclusion. -/
def incl₂ : V →ₗ[R] Z :=
  S.into

/-- The first component of the projection. -/
def proj₁ : Y →ₗ[R] V :=
  -S.out ∘ₗ S.into ∘ₗ S.out ∘ₗ S.first₂ ∘ₗ S.back₁

/-- The second component of the projection. -/
def proj₂ : Z →ₗ[R] V :=
  S.out ∘ₗ S.into ∘ₗ S.out

/-- The first component of the retraction. -/
def retr₁ : Y →ₗ[R] A :=
  S.back₁ - S.back₁ ∘ₗ S.incl₁ ∘ₗ S.proj₁

/-- The second component of the retraction. -/
def retr₂ : Z →ₗ[R] A :=
  -S.back₁ ∘ₗ S.incl₁ ∘ₗ S.proj₂

/-- The section before it is cleared of the first corner. -/
def preSect : C →ₗ[R] Y :=
  S.back₂ - S.incl₁ ∘ₗ S.proj₁ ∘ₗ S.back₂

/-- The first component of the section. -/
def sect₁ : C →ₗ[R] Y :=
  S.preSect - S.first₁ ∘ₗ S.back₁ ∘ₗ S.preSect

/-- The second component of the section. -/
def sect₂ : C →ₗ[R] Z :=
  -S.incl₂ ∘ₗ S.proj₁ ∘ₗ S.back₂ - S.first₂ ∘ₗ S.back₁ ∘ₗ S.preSect

/-- The projection undoes the inclusion. -/
theorem proj_incl (v : V) : S.proj₁ (S.incl₁ v) + S.proj₂ (S.incl₂ v) = v := by
  simp [proj₁, proj₂, incl₁, incl₂, S.cross, S.round]

/-- The last step kills the inclusion. -/
theorem diff_incl (v : V) : S.last₁ (S.incl₁ v) + S.last₂ (S.incl₂ v) = 0 := by
  simp [incl₁, incl₂, S.last_back₂]

/-- The projection kills the first step. -/
theorem proj_diff (x : A) : S.proj₁ (S.first₁ x) + S.proj₂ (S.first₂ x) = 0 := by
  simp [proj₁, proj₂, S.back₁_first]

/-- The retraction undoes the first step. -/
theorem retr_diff (x : A) : S.retr₁ (S.first₁ x) + S.retr₂ (S.first₂ x) = x := by
  have e := congrArg (fun v => S.back₁ (S.incl₁ v)) (S.proj_diff x)
  simp only [map_add, map_zero] at e
  simp only [retr₁, retr₂, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    S.back₁_first]
  linear_combination (norm := module) -e

/-- The retraction kills the inclusion. -/
theorem retr_incl (v : V) : S.retr₁ (S.incl₁ v) + S.retr₂ (S.incl₂ v) = 0 := by
  have e := congrArg (fun v => S.back₁ (S.incl₁ v)) (S.proj_incl v)
  simp only [map_add] at e
  simp only [retr₁, retr₂, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  linear_combination (norm := module) -e

/-- The last step undoes the section. -/
theorem diff_sect (x : C) : S.last₁ (S.sect₁ x) + S.last₂ (S.sect₂ x) = x := by
  have e := S.diff_incl (S.proj₁ (S.back₂ x))
  have e' := S.square (S.back₁ (S.preSect x))
  simp only [sect₁, sect₂, preSect, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, map_sub, map_neg, S.last_back₂] at e e' ⊢
  linear_combination (norm := module) -e - e'

/-- The projection kills the section. -/
theorem proj_sect (x : C) : S.proj₁ (S.sect₁ x) + S.proj₂ (S.sect₂ x) = 0 := by
  have e := S.proj_incl (S.proj₁ (S.back₂ x))
  have e' := S.proj_diff (S.back₁ (S.preSect x))
  simp only [sect₁, sect₂, preSect, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, map_sub, map_neg] at e e' ⊢
  linear_combination (norm := module) -e - e'

/-- The retraction kills the section. -/
theorem retr_sect (x : C) : S.retr₁ (S.sect₁ x) + S.retr₂ (S.sect₂ x) = 0 := by
  have e := S.retr_incl (S.proj₁ (S.back₂ x))
  have e' := S.retr_diff (S.back₁ (S.preSect x))
  have e₁ : S.retr₁ (S.back₂ x) = S.back₁ (S.preSect x) := by
    simp [retr₁, preSect]
  simp only [sect₁, sect₂, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    map_sub, map_neg] at e e' ⊢
  rw [show S.retr₁ (S.preSect x) =
    S.retr₁ (S.back₂ x) - S.retr₁ (S.incl₁ (S.proj₁ (S.back₂ x))) by simp [preSect], e₁]
  linear_combination (norm := module) -e - e'

/-- The rest of the middle after the three parts are taken away is zero. -/
theorem rest_eq_zero (y : Y) (z : Z) :
    let x := S.retr₁ y + S.retr₂ z
    let v := S.proj₁ y + S.proj₂ z
    let w := S.last₁ y + S.last₂ z
    y - S.first₁ x - S.incl₁ v - S.sect₁ w = 0 ∧
      z - S.first₂ x - S.incl₂ v - S.sect₂ w = 0 := by
  intro x v w
  set y' := y - S.first₁ x - S.incl₁ v - S.sect₁ w
  set z' := z - S.first₂ x - S.incl₂ v - S.sect₂ w
  have hr : S.retr₁ y' + S.retr₂ z' = 0 := by
    have h₁ := S.retr_diff x
    have h₂ := S.retr_incl v
    have h₃ := S.retr_sect w
    simp only [y', z', map_sub]
    linear_combination (norm := module) -h₁ - h₂ - h₃
  have hp : S.proj₁ y' + S.proj₂ z' = 0 := by
    have h₁ := S.proj_diff x
    have h₂ := S.proj_incl v
    have h₃ := S.proj_sect w
    simp only [y', z', map_sub]
    linear_combination (norm := module) -h₁ - h₂ - h₃
  have hl : S.last₁ y' + S.last₂ z' = 0 := by
    have h₁ := S.square x
    have h₂ := S.diff_incl v
    have h₃ := S.diff_sect w
    simp only [y', z', map_sub]
    linear_combination (norm := module) -h₁ - h₂ - h₃
  have hy : S.back₁ y' = 0 := by
    have e : S.retr₁ y' + S.retr₂ z' =
        S.back₁ y' - S.back₁ (S.incl₁ (S.proj₁ y' + S.proj₂ z')) := by
      simp only [retr₁, retr₂, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
        map_add]
      abel
    rwa [hr, hp, map_zero, map_zero, sub_zero, eq_comm] at e
  refine S.separate y' z' hy ?_ hl
  have e := congrArg (fun v => S.out (S.into v)) hp
  simp only [proj₁, proj₂, LinearMap.neg_apply, LinearMap.comp_apply, hy, map_zero, neg_zero,
    zero_add] at e
  rwa [S.round] at e

/-- **The identity of the middle**, at the first corner. -/
theorem fst_total (y : Y) (z : Z) :
    S.first₁ (S.retr₁ y + S.retr₂ z) + S.incl₁ (S.proj₁ y + S.proj₂ z) +
      S.sect₁ (S.last₁ y + S.last₂ z) = y := by
  linear_combination (norm := module) -(S.rest_eq_zero y z).1

/-- **The identity of the middle**, at the second corner. -/
theorem snd_total (y : Y) (z : Z) :
    S.first₂ (S.retr₁ y + S.retr₂ z) + S.incl₂ (S.proj₁ y + S.proj₂ z) +
      S.sect₂ (S.last₁ y + S.last₂ z) = z := by
  linear_combination (norm := module) -(S.rest_eq_zero y z).2

end BigonSquare

end GlFoam
