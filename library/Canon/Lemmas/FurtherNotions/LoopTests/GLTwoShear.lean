import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.AffineGrassmannian.GeneralLinearTwo

/-!
# An arc of `GL₂` that moves a coset

The constant arc `[[1, 1], [0, 1]]` of `GL₂` does not fix the coset of the loop `diag(t, 1)`:
conjugation by this loop gives the arc a pole.  So the arcs act on the affine Grassmannian of `GL₂`
without fixing its points.

## Main results

* `FurtherNotions.LoopTests.diagLoop_conj_notMem`: the conjugated arc is no arc.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfPoint

namespace FurtherNotions.LoopTests

variable (k : Type u) [Field k]

/-- The arc of `GL₂` with the rows `(1, 1)` and `(0, 1)`. -/
def shearArc : ArcGroup k (GLTwo k) k :=
  GLTwo.pointOfMatrix ![![1, 1], ![0, 1]] (by simp)

/-- The loop `diag(t, 1)` of `GL₂`. -/
def diagLoop : LoopGroup k (GLTwo k) k :=
  GLTwo.pointOfMatrix ![![HahnSeries.single 1 1, 0], ![0, 1]] (by simp)

/-- **Conjugation by `diag(t, 1)` takes the arc to a loop with a pole.** -/
theorem diagLoop_conj_notMem :
    (diagLoop k)⁻¹ * ArcGroup.toLoopGroup k _ k (shearArc k) * diagLoop k ∉
      (ArcGroup.toLoopGroup k (GLTwo k) k).range := by
  rintro ⟨b, hb⟩
  have h : diagLoop k * ArcGroup.toLoopGroup k _ k b =
      ArcGroup.toLoopGroup k _ k (shearArc k) * diagLoop k := by rw [hb]; group
  have h₁ := congrArg (fun g : LoopGroup k (GLTwo k) k => g.val.ofConv (GLTwo.x 0 1)) h
  have hu (i j : Fin 2) : (ArcGroup.toLoopGroup k _ k (shearArc k)).val.ofConv (GLTwo.x i j) =
      HahnSeries.ofPowerSeries ℤ k (![![1, 1], ![0, 1]] i j) :=
    congrArg (HahnSeries.ofPowerSeries ℤ k) (GLTwo.pointOfMatrix_val_x _ (by simp) i j)
  have hb' : (ArcGroup.toLoopGroup k _ k b).val.ofConv (GLTwo.x 0 1) =
      HahnSeries.ofPowerSeries ℤ k (b.val.ofConv (GLTwo.x 0 1)) := rfl
  simp only [GLTwo.mul_val_x, Fin.sum_univ_two, hu, hb', diagLoop,
    GLTwo.pointOfMatrix_val_x] at h₁
  have h₂ : PowerSeries.X * b.val.ofConv (GLTwo.x 0 1) = 1 := by
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    rw [map_mul, HahnSeries.ofPowerSeries_X]
    simpa using h₁
  simpa using congrArg PowerSeries.constantCoeff h₂

end FurtherNotions.LoopTests

end
