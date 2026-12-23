/-
Coordinates near a face at infinity of a space of parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinates near a face at infinity

The parameters of a family of metrics form a vector space, and at infinity it has faces.  Near a
face one more coordinate is the length of a neck, and the other ones are the parameters of the
families on both sides of this neck.

## Main definitions

* `FurtherProofs.SingularCube.faceTime e g`: the length of the neck.
* `FurtherProofs.SingularCube.faceMap e g t`: the parameters for which this length is `t`.
-/

open scoped ContDiff
open Filter

namespace FurtherProofs.SingularCube

variable {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] (e : (Λ' × ℝ) ≃L[ℝ] Λ) {g : Λ' → ℝ} {t : ℝ}

/-- The distance of the parameter `l` to a face: the last coordinate, up to a function of the other
ones. -/
def faceTime (g : Λ' → ℝ) (l : Λ) : ℝ := (e.symm l).2 - g (e.symm l).1

/-- The parameters at the distance `t`. -/
def faceMap (g : Λ' → ℝ) (t : ℝ) (l : Λ') : Λ := e (l, t + g l)

@[simp]
theorem faceTime_faceMap (l : Λ') : faceTime e g (faceMap e g t l) = t := by
  simp [faceTime, faceMap]

@[simp]
theorem symm_faceMap_fst (l : Λ') : (e.symm (faceMap e g t l)).1 = l := by simp [faceMap]

@[simp]
theorem faceMap_faceTime (l : Λ) : faceMap e g (faceTime e g l) (e.symm l).1 = l := by
  simp [faceTime, faceMap]

theorem contDiff_faceMap (hg : ContDiff ℝ ∞ g) (t : ℝ) : ContDiff ℝ ∞ (faceMap e g t) :=
  e.contDiff.comp (contDiff_id.prodMk (contDiff_const.add hg))

theorem contDiff_faceTime (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (faceTime e g) :=
  (contDiff_snd.comp e.symm.contDiff).sub (hg.comp (contDiff_fst.comp e.symm.contDiff))

/-- Far out along a face the parameters leave each compact set. -/
theorem comap_faceTime_le_cocompact (hg : Continuous g) :
    comap (faceTime e g) atTop ≤ cocompact Λ := by
  refine fun s hs => ?_
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
  have h1 : Continuous (faceTime e g) := (continuous_snd.comp e.symm.continuous).sub
    (hg.comp (continuous_fst.comp e.symm.continuous))
  obtain ⟨b, hb⟩ := (hK.image h1).bddAbove
  refine mem_comap.2 ⟨Set.Ioi b, Ioi_mem_atTop b, fun l hl => hKs fun hlK => ?_⟩
  exact (hb ⟨l, hlK, rfl⟩).not_gt hl

end FurtherProofs.SingularCube
