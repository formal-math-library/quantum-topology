/-
Vectors along the fibres of a band.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum

/-!
# Rising vectors

Along a curve in the edge that runs with the suture function let the angle of the second map of a
lifted pair fall and that of the first one climb.  Then no level falls along the curve.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_rising_vector`
-/

noncomputable section

open Set Filter Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

/-- **A rising vector.**  Its values are the derivatives along the curve. -/
theorem exists_rising_vector (hd : P.IsLiftedPair φ ψ v V) {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hedge : ∀ s ∈ I, γ s ∈ P.edge ∧ P.sign (γ s) = s) {B : ℝ → ℝ} (hB : AntitoneOn B I)
    (hψ : ∀ s ∈ I, ψ (γ s) = (Circle.exp (2 * π * B s) : ℂ))
    (hA : MonotoneOn (fun s => B s + v (γ s)) I) :
    ∃ z : TangentSpace (𝓡 3) (γ t),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (γ t) z) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign (γ t) z) = 1 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v (γ t) z) = deriv (fun s => v (γ s)) t ∧
      ∀ w ∈ Ioc (0 : ℝ) (1 / 4),
        0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFun w v φ ψ) (γ t) z) := by
  have key {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ))) =
        deriv (fun s => f (γ s)) t := by
    have h : HasFDerivAt (fun s => f (γ s))
        ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t)).comp
          (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t)) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        ((hγ t).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact h.hasDerivAt.deriv.symm
  have hIt := hI.mem_nhds ht
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ), ?_, ?_, key hd.contMDiff, fun w hw => ?_⟩
  · rw [key P.isCompactSide.contMDiff, EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
    filter_upwards [hIt] with s hs using (hedge s hs).1
  · rw [key P.contMDiff_sign, EventuallyEq.deriv_eq (f := fun s => s), deriv_id'']
    filter_upwards [hIt] with s hs using (hedge s hs).2
  · rw [key (hd.contMDiff_levelFun hw.1 hw.2), ← derivWithin_of_isOpen hI ht]
    refine MonotoneOn.derivWithin_nonneg fun a ha b hb hab => ?_
    have hlevel : ∀ s ∈ I, levelFun w v φ ψ (γ s) = stair w (B s + v (γ s)) - stair w (B s) :=
      fun s hs => by
        have hside : γ s ∈ P.side := (hedge s hs).1.ge
        exact hd.levelFun_eq (hd.side_subset hside) (by
          rw [hd.isSheet_right.norm_eq_one _ hside, Complex.ofReal_one, one_mul, hψ s hs])
    have hm := monotone_stair hw.1 hw.2
    rw [hlevel a ha, hlevel b hb]
    exact sub_le_sub (hm (hA ha hb hab)) (hm (hB ha hb hab))

end FurtherTheorems.ZeroSurgery

end
