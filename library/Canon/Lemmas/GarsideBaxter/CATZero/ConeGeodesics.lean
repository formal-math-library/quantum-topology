import Canon.Lemmas.GarsideBaxter.CATZero.ConeCriterion
import Canon.Lemmas.GarsideBaxter.CATZero.Geodesic

/-!
# The cone criterion on a proper cone

On a proper geodesic cone with the midpoint inequality near every point but the apex, unique
geodesics from a point give the midpoint inequality near every point that is short from it, so
the cone criterion becomes a statement about geodesics alone.

* `GarsideBaxter.CATZero.IsCone.isMidpointCN`: the cone criterion on a proper cone.
-/

open Set EMetric

namespace GarsideBaxter.CATZero

variable {C : Type*} [MetricSpace C] [ProperSpace C] {o : C} {sm : ℝ → C → C}

/-- **The cone criterion on a proper cone.** Let geodesics exist, let every point but the apex
have a ball with the midpoint inequality, and let geodesics be unique from poles to short points
and between short points with no pole inside. Then the cone satisfies the midpoint
inequality. -/
theorem IsCone.isMidpointCN (hc : IsCone o sm)
    (hgeo : ∀ p q : C, ∃ (γ : ℝ → C) (L : ℝ), IsGeodesic γ L p q)
    (hball : ∀ q : C, q ≠ o → ∃ ρ > 0, IsCNBall q ρ) (pole : C → Prop)
    (hpole : ∀ z y, pole z → IsShort o z y → HasUniqueGeodesic z y)
    (hfree : ∀ (x y : C) (γ γ' : ℝ → C) (L : ℝ), IsShort o x y → IsGeodesic γ L x y →
      IsGeodesic γ' L x y → (∀ s ∈ Ioo 0 L, ¬ pole (γ s)) → (∀ s ∈ Ioo 0 L, ¬ pole (γ' s)) →
        EqOn γ γ' (Icc 0 L)) :
    IsMidpointCN C := by
  refine hc.isMidpointCN_of_pole pole hpole hfree fun p x y γ L hγ hu c hcL hsh => ?_
  have hcont := continuousOn_geodesic hγ
  have hd : Continuous fun q => dist o p + dist o q - dist p q := by fun_prop
  obtain ⟨η, hη, hnear⟩ := Metric.continuousOn_iff.1 (hd.comp_continuousOn hcont) c
    ⟨hcL.1.le, hcL.2.le⟩ _ (show 0 < dist o p + dist o (γ c) - dist p (γ c) from sub_pos.2 hsh)
  have hshort : ∀ t ∈ Icc 0 L, |t - c| < η → IsShort o p (γ t) := fun t ht htc => by
    have h := hnear t ht (by rwa [Real.dist_eq])
    simp only [Function.comp_apply, Real.dist_eq, abs_lt] at h
    rw [IsShort]
    linarith [h.1]
  refine exists_local_midpoint hgeo (U := {o}ᶜ) (fun q hq => hball q hq) hγ hcL hη
    (fun t ht htc => hu _ (hshort t ht htc)) fun t ht htc g L' hg s hs =>
      ((hshort t ht htc).of_between ?_).1
  rw [dist_left_geodesic hg hs, dist_geodesic_right hg hs, ← length_eq_dist hg]
  ring

end GarsideBaxter.CATZero
