/-
The half translation of the torus with two marked points.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Surfaces

/-!
# The half translation of the torus

The torus `ℝ² / ℤ²` marked at the points `(1 / 4, 1 / 2)` and `(3 / 4, 1 / 2)` has the translation
by `(1 / 2, 0)`, which exchanges them.

## Main definitions

* `LevelVacua.halfShift`: the translation.
* `LevelVacua.halfShiftHom`: the translation as a morphism, which exchanges the labels.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open scoped Manifold ContDiff

namespace LevelVacua

/-- The marked points of the torus. -/
theorem mem_points_circleTorus {M : Finset ℝ} {y : FlatTorus 2} :
    y ∈ (circleTorus M).points ↔ ∃ t ∈ M, FlatTorus.proj !₂[t, 1 / 2] = y := by
  classical exact Finset.mem_image

/-- The half translation of a point. -/
theorem addDiffeo_half_proj {s t : ℝ} (n : ℤ) (h : t - (1 / 2 + s) = n) (x : ℝ) :
    FlatTorus.addDiffeo (FlatTorus.proj !₂[1 / 2, 0]) (FlatTorus.proj !₂[s, x]) =
      FlatTorus.proj !₂[t, x] := by
  rw [FlatTorus.addDiffeo_apply, ← FlatTorus.proj_add, FlatTorus.proj_eq_proj_iff]
  refine fun i => ⟨![n, 0] i, ?_⟩
  fin_cases i
  · exact h
  · simp

/-- **The half translation** `(x₀, x₁) ↦ (x₀ + 1 / 2, x₁)` of the torus with two marked points. -/
def halfShift :
    Morphism.MarkedDiffeo (circleTorus {1 / 4, 3 / 4}) (circleTorus {1 / 4, 3 / 4}) := by
  have h₁ := addDiffeo_half_proj (s := 1 / 4) (t := 3 / 4) 0 (by norm_num) (1 / 2)
  have h₂ := addDiffeo_half_proj (s := 3 / 4) (t := 1 / 4) (-1) (by norm_num) (1 / 2)
  refine ⟨FlatTorus.addDiffeo (FlatTorus.proj !₂[1 / 2, 0]), FlatTorus.preserves_addDiffeo _,
    Set.ext fun y => ⟨?_, fun hy => ?_⟩, fun p hp => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_points_circleTorus.1 hx
    refine mem_points_circleTorus.2 ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨3 / 4, by simp, h₁.symm⟩
    · obtain rfl := Finset.mem_singleton.1 ht
      exact ⟨1 / 4, by simp, h₂.symm⟩
  · obtain ⟨t, ht, rfl⟩ := mem_points_circleTorus.1 hy
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨_, mem_points_circleTorus.2 ⟨3 / 4, by simp, rfl⟩, h₂⟩
    · obtain rfl := Finset.mem_singleton.1 ht
      exact ⟨_, mem_points_circleTorus.2 ⟨1 / 4, by simp, rfl⟩, h₁⟩
  · have h (x : FlatTorus 2) : mfderiv (𝓡 2) (𝓡 2)
        (FlatTorus.addDiffeo (FlatTorus.proj !₂[1 / 2, 0])) x (polar 1 0) = polar 1 0 := by
      rw [FlatTorus.mfderiv_addDiffeo]
      rfl
    exact ((Manifold.map_mfderiv_rayOfNeZero_eq_iff _ (by simp) p.1 _ _).2
      ((h p.1).symm ▸ SameRay.refl _)).symm

variable {Λ : Type}

/-- The label of a marked point of the torus. -/
theorem label_circleLabeled {M : Finset ℝ} {f : ℝ → Λ} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1)
    {p : (circleTorus M).points} (hp : p.1 = FlatTorus.proj !₂[t, 1 / 2]) :
    (circleLabeled M f).label p = f t := by
  refine congrArg f ((congrArg (fun y => FlatTorus.lift y 0) hp).trans ?_)
  exact (lift_proj_apply _ _).trans (Int.fract_eq_self.2 ⟨h₀, h₁⟩)

/-- **The half translation exchanges the labels.** -/
def halfShiftHom (f g : ℝ → Λ) (h₁ : g (1 / 4) = f (3 / 4)) (h₂ : g (3 / 4) = f (1 / 4)) :
    circleLabeled {1 / 4, 3 / 4} f ⟶ circleLabeled {1 / 4, 3 / 4} g :=
  ⟨⟨Quot.mk _ halfShift, 0⟩, Morphism.preservesLabels_of_mk halfShift rfl fun ⟨p, hp⟩ => by
    obtain ⟨t, ht, rfl⟩ := mem_points_circleTorus.1 hp
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact (label_circleLabeled (t := 3 / 4) (by norm_num) (by norm_num)
        (addDiffeo_half_proj 0 (by norm_num) _)).trans
          (h₂.trans (label_circleLabeled (by norm_num) (by norm_num) rfl).symm)
    · obtain rfl := Finset.mem_singleton.1 ht
      exact (label_circleLabeled (t := 1 / 4) (by norm_num) (by norm_num)
        (addDiffeo_half_proj (-1) (by norm_num) _)).trans
          (h₁.trans (label_circleLabeled (by norm_num) (by norm_num) rfl).symm)⟩

end LevelVacua

end
