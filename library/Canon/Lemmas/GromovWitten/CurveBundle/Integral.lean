/-
The integral of the atlas of curves is the integral over the Deligne–Mumford space.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral
import Canon.Lemmas.GromovWitten.CurveBundle.Orbibundle

/-!
# Integration over the atlas of curves

## Main results

* `GromovWitten.integral_curveAtlas`: the integral of the atlas of curves is
  `DeligneMumford.integral`.
-/

open Set Metric StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- **The integral of the atlas of curves** is that over the Deligne–Mumford space. -/
theorem integral_curveAtlas [T2Space (StableNodalCurve.Moduli g n)]
    [CompactSpace (StableNodalCurve.Moduli g n)] (hg : 2 < 2 * g + n) :
    (isOrbifoldAtlas_curveAtlas hg).integral = FurtherTheory.DeligneMumford.integral g n := by
  have hatlas := isOrbifoldAtlas_curveAtlas hg
  obtain ⟨-, hweight, hlift⟩ := (exists_curveAtlas hg).choose_spec.choose_spec
  refine (FurtherTheory.DeligneMumford.existsUnique_integral g n).unique
    ⟨fun k a hk => hatlas.integral_of_ne hk a, fun φ B hφ => ?_⟩
    (FurtherTheory.DeligneMumford.existsUnique_integral g n).choose_spec.1
  obtain ⟨U, ψ, hU, hUo, h0, hd, hmaps, heq⟩ := hatlas.exists_lift (fun x => (hlift x).1) φ B hφ
  have hw : curveWeight hg (φ ⟨0, mem_ball_self one_pos⟩) =
      (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
    rw [hφ.2.1]
    exact hweight _ (hφ.2.2.1 _)
  exact hw ▸ hatlas.countsPoint_integral hφ.1 hUo h0 hU hd hmaps heq

end GromovWitten
