/-
Rays in general position to finitely many curves.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.CurveClasses

/-!
# Rays in general position

In ray coordinates the feet may be moved within intervals, so finitely many curves may be assumed
nowhere vertical on the rays and given points off them.

## Main result

* `GoldmanTuraev.exists_regular_rays`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- Rays of given coordinates on which finitely many curves are nowhere vertical and which miss
finitely many given points. -/
theorem exists_regular_rays {e : P.Pi ≃* FreeGroup (Fin n)} {lo hi : Fin n → ℝ}
    (hlh : ∀ k, lo k < hi k)
    (hrays : ∀ x : Fin n → ℝ, (∀ k, x k ∈ Ioo (lo k) (hi k)) →
      ∃ (R : Rays n) (φ : R.Pi →* P.Pi), (∀ k, R.foot k 0 = x k) ∧ P.carrier ⊆ R.space ∧
        (∀ z, φ (R.toPi z) = e.symm z) ∧ KeepsClasses φ)
    {ι : Type*} [Finite ι] (α : ι → C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    {bad : Set (EuclideanSpace ℝ (Fin 2))} (hbad : bad.Finite) :
    ∃ (R : Rays n) (φ : R.Pi →* P.Pi), P.carrier ⊆ R.space ∧
      (∀ z, φ (R.toPi z) = e.symm z) ∧ KeepsClasses φ ∧ bad ⊆ R.slit ∧
      ∀ i u, planeCurve (α i) u ∉ R.slit → planeVel (α i) u 0 ≠ 0 := by
  choose x hx hxbad hreg using fun k =>
    exists_regular_abscissa α (hbad.image fun p : EuclideanSpace ℝ (Fin 2) => p 0) (hlh k)
  obtain ⟨R, φ, hfoot, hR, hcomp, hkeep⟩ := hrays x hx
  refine ⟨R, φ, hR, hcomp, hkeep, fun p hp k hk => ?_, fun i u hu => ?_⟩
  · exact absurd (hfoot k ▸ hk ▸ mem_image_of_mem (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hp)
      (hxbad k)
  · obtain ⟨k, hk, -⟩ : ∃ k, planeCurve (α i) u 0 = R.foot k 0 ∧
        R.foot k 1 ≤ planeCurve (α i) u 1 := by simpa [Rays.slit] using hu
    exact hreg k i u (hk.trans (hfoot k))

end GoldmanTuraev

end
