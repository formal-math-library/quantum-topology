/-
The lasagna machine over a commutative ring: agree at (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.AgreeAt
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Moves
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.Agree
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.LevelFamily.AgreeAlong

/-!
# Over a commutative ring: agree at

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.AgreeAt`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.AgreeAt.linkMap`: the comparison of the two parametrisations of one level.
* `CappedSystem.AgreeAt.sectMap`: the comparison of the two parametrisations of one section.
* `CappedSystem.AgreeAt.slab_linkMap`: **Slabs commute with the comparisons.**
* `CappedSystem.AgreeAt.sectMove_sectMap`: **Moves along caps commute with the comparisons.**
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine.CappedSystem

open Lasagna.GlTwo.CappedSystem

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

namespace AgreeAt

open Lasagna.GlTwo.CappedSystem.AgreeAt

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {J : Finset ι} {i : ι} {t a b τ : ℝ}
include h

variable {k : Type} [CommRing k] (A : SpaceTheory k)

/-- The comparison of the two parametrisations of one level. -/
def linkMap (hX : X.IsLevel J (p, t)) (hY : Y.IsLevel J (p', t)) (n : ℤ) :
    A.space (X.link hX) n →ₗ[k] A.space (Y.link hY) n :=
  A.relabel hY.isRegular (h.isLevelLink hX hY (X.isLevelLink_link hX)) (Y.isLevelLink_link hY) n

/-- The comparison of the two parametrisations of one section. -/
def sectMap (hX : (p, t) ∈ (X.sect i).dom) (hY : (p', t) ∈ (Y.sect i).dom) (n : ℤ) :
    A.space (X.sectLink hX) n →ₗ[k] A.space (Y.sectLink hY) n :=
  A.relabel (Y.sect_regular' i _ hY) (h.isLevelLink_sect hX hY (X.isLevelLink_sectLink hX))
    (Y.isLevelLink_sectLink hY) n

/-- **Slabs commute with the comparisons.** -/
theorem slab_linkMap (hab : a ≤ b) (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b))
    (ha' : Y.IsLevel J (p', a)) (hb' : Y.IsLevel J (p', b)) (n : ℤ) :
    CappedSystem.slab Y A hab ha' hb' n ∘ₗ CappedSystem.AgreeAt.linkMap h A ha ha' n =
      CappedSystem.AgreeAt.linkMap h A hb hb' n ∘ₗ CappedSystem.slab X A hab ha hb n := by
  have T := X.isTransversal_slabPath hab ha hb
  have T' := Y.isTransversal_slabPath hab ha' hb'
  have hag : LevelFamily.AgreeAlong (X.family J) (slabPath p a b) (Y.family J)
      (slabPath p' a b) := by
    rw [slabPath_eq, slabPath_eq] at *
    exact h.family J (slabHeight a b) (contDiff_slabHeight a b) T.2.2.1 T'.2.2.1
  exact LevelFamily.AgreeAlong.pathMap_relabel A hag (slabPath_zero p' a b) (slabPath_one p' a b) T
      T' ha'.isRegular
    hb'.isRegular _ _ _ _ _ _ n

/-- **Moves along caps commute with the comparisons.** -/
theorem sectMove_sectMap (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (ha' : (p', a) ∈ (Y.sect i).dom) (hb' : (p', b) ∈ (Y.sect i).dom) (n : ℤ) :
    CappedSystem.sectMove Y A ha' hb' n ∘ₗ CappedSystem.AgreeAt.sectMap h A ha ha' n =
      CappedSystem.AgreeAt.sectMap h A hb hb' n ∘ₗ CappedSystem.sectMove X A ha hb n := by
  have hag : LevelFamily.AgreeAlong (X.sect i) (slabPath p a b) (Y.sect i) (slabPath p' a b) := by
    have hd := X.slabPath_mem_sect_dom ha hb
    have hd' := Y.slabPath_mem_sect_dom ha' hb'
    rw [slabPath_eq] at hd hd' ⊢
    rw [slabPath_eq]
    exact h.sect i (slabHeight a b) (contDiff_slabHeight a b) hd hd'
  exact LevelFamily.AgreeAlong.pathMap_relabel A hag (slabPath_zero p' a b) (slabPath_one p' a b)
    (X.isTransversal_sect_slabPath ha hb) (Y.isTransversal_sect_slabPath ha' hb')
    (Y.sect_regular' i _ ha') (Y.sect_regular' i _ hb') _ _ _ _ _ _ n

end AgreeAt

end KhovanovStudies.RingMachine.CappedSystem

end
