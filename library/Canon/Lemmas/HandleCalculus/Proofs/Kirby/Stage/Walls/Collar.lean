/-
The collars of spun fans.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Sphere
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Fan

/-!
# Collars of fans

A fan valid near the angle zero gives a collared sphere in a copy of the level, the angle being a
multiple of the arctangent of the height in the collar.

## Main results

* `HandleCalculus.Calculus.Fan.exists_collar`
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A multiple of the arctangent, other than zero, is a local diffeomorphism of the line. -/
theorem isLocalDiffeomorph_mul_arctan {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => a * Real.arctan t := fun t => by
  have hs : ContDiff ℝ ∞ fun t => a * Real.arctan t := contDiff_const.mul Real.contDiff_arctan
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hs.contMDiff z) ?_
  rw [mfderiv_eq_fderiv, (((Real.hasDerivAt_arctan t).const_mul a).hasFDerivAt).fderiv]
  have hne : a * (1 / (1 + t ^ 2)) ≠ 0 := mul_ne_zero ha (by positivity)
  have hb : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (a * (1 / (1 + t ^ 2))) : ℝ →L[ℝ] ℝ) :=
    ⟨fun (x y : ℝ) h => mul_right_cancel₀ hne
      (show x * (a * (1 / (1 + t ^ 2))) = y * (a * (1 / (1 + t ^ 2))) from h),
    fun (y : ℝ) => ⟨y / (a * (1 / (1 + t ^ 2))), show _ * (a * (1 / (1 + t ^ 2))) = y from
      div_mul_cancel₀ y hne⟩⟩
  exact hb

/-- The multiples of the arctangent by at most one stay within less than half a turn of zero. -/
theorem abs_mul_arctan_le (a t : ℝ) : |a * Real.arctan t| ≤ |a| * (Real.pi / 2) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan t).le,
    (Real.arctan_lt_pi_div_two t).le⟩) (abs_nonneg a)

variable {k n : ℕ} {c : Fin n → ℂ} {F : Fan} {Θ : Set ℝ} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → E4}

/-- **Collars of fans.** -/
theorem Fan.exists_collar (hF : F.IsValid k c Θ) (hN : (columnNode k c).IsRegular)
    (hj : IsLevelCopy (columnNode k c) (Manifold.Orientation.euclidean 4) Y j) {a : ℝ}
    (ha : a ≠ 0) (ha1 : |a| ≤ 1) (hΘ : ∀ t, a * Real.arctan t ∈ Θ) :
    ∃ φ : S2 × ℝ → Y.carrier, IsSphereChart φ ∧
      (∀ v t, j (φ (v, t)) = F.point ((v : E3), a * Real.arctan t)) ∧
      ∀ y, y ∈ core φ ↔ ∃ v : S2, j y = F.point ((v : E3), 0) := by
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have h0 : (0 : ℝ) ∈ Θ := by simpa using hΘ 0
  obtain ⟨y₀, -⟩ : F.point ((v₀ : E3), 0) ∈ range j :=
    hj.2.2.1.symm ▸ Fan.columnCut_point hF v₀ h0
  have : Nonempty Y.carrier := ⟨y₀⟩
  obtain ⟨φ, hφ⟩ := Fan.exists_chart hF hN hj
  refine ⟨fun z => φ (z.1, a * Real.arctan z.2), ⟨fun z => ?_, fun z z' h => ?_⟩,
    fun v t => (hφ (v, a * Real.arctan t) (hΘ t)).1, fun y => ⟨?_, ?_⟩⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph.prodMap
        (isLocalDiffeomorph_mul_arctan ha)) z) (hφ _ (hΘ z.2)).2
  · have he := congrArg j h
    rw [(hφ _ (hΘ z.2)).1, (hφ _ (hΘ z'.2)).1] at he
    have hlt : |a * Real.arctan z.2 - a * Real.arctan z'.2| < 2 * Real.pi := by
      refine (abs_sub _ _).trans_lt ?_
      have h1 := abs_mul_arctan_le a z.2
      have h2 := abs_mul_arctan_le a z'.2
      nlinarith [Real.pi_pos]
    obtain ⟨h1, h2⟩ := Fan.eq_of_point_eq hF (hΘ z.2) (hΘ z'.2) hlt he
    exact Prod.ext h1 (Real.arctan_injective (mul_left_cancel₀ ha h2))
  · rintro ⟨v, rfl⟩
    exact ⟨v, by simpa using (hφ (v, a * Real.arctan 0) (hΘ 0)).1⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, hj.2.1.injective (Eq.trans ?_ hv.symm)⟩
    simpa using (hφ (v, a * Real.arctan 0) (hΘ 0)).1

end HandleCalculus.Calculus

end
