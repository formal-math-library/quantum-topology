import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The open solid torus

Some proofs take the open solid torus to be the product of the circle and the open unit disc, inside
the closed solid torus `S¹ × D²`. It is the official open solid torus `S¹ × ℝ²`, after the plane is
contracted onto the open disc along its rays.

## Main results

* `Published3.Links.OpenSolidTorus.openPart_eq_compl_boundary`
* `Published3.Links.OpenSolidTorus.exists_homeomorph_openPart`
-/

noncomputable section

namespace Published3.Links.OpenSolidTorus

/-- The open solid torus is the closed one without its boundary torus. -/
theorem openPart_eq_compl_boundary :
    Port.SolidTorus.openPart = Port.SolidTorus.boundaryᶜ := by
  ext ⟨z, w, hw⟩
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  constructor
  · rintro h ⟨p, hp⟩
    exact Port.SolidTorus.boundaryMap_notMem_openPart p (hp ▸ h)
  · intro h
    refine lt_of_le_of_ne hw' fun h1 => h ⟨(z, ⟨w, ?_⟩), rfl⟩
    simpa [Submonoid.unitSphere] using h1

/-- **The open solid torus.** A homeomorphism of the official open solid torus `S¹ × ℝ²` onto the
open part of the closed solid torus keeps the circle factor and the directions in the plane; in
particular it keeps the core circle. -/
theorem exists_homeomorph_openPart :
    ∃ h : SolidTorus ≃ₜ Port.SolidTorus.openPart, ∀ p : SolidTorus,
      (h p : Port.SolidTorus).1 = p.1 ∧
        ∃ r > 0, ((h p : Port.SolidTorus).2 : ℂ) = (r : ℝ) • (⟨p.2.1, p.2.2⟩ : ℂ) := by
  let c : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let b : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall
  have hb : ∀ w, ‖(b w : ℂ)‖ < 1 := fun w => mem_ball_zero_iff.1 (b w).2
  let h : SolidTorus ≃ₜ Port.SolidTorus.openPart :=
    { toFun := fun p => ⟨(p.1, ⟨b (c p.2), by simpa using (hb (c p.2)).le⟩), hb (c p.2)⟩
      invFun := fun q => (q.1.1, c.symm (b.symm ⟨q.1.2, mem_ball_zero_iff.2 q.2⟩))
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨h, fun p => ⟨rfl, (√(1 + ‖c p.2‖ ^ 2))⁻¹, by positivity, rfl⟩⟩

end Published3.Links.OpenSolidTorus

end
