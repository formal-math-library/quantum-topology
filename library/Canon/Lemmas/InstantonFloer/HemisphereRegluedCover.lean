/-
The cover of sheet labellings of the plane cut along the unit circle.
-/
import Canon.Lemmas.InstantonFloer.HemisphereComplex
import Canon.Lemmas.InstantonFloer.RegluedCover
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The unit circle has two sides in the plane

The unit circle of the plane, and so the circle `∂ω` of the hemisphere in the coordinate plane of
`ℝ⁴`, is closed and has two sides: near a point `c` it is the image of the imaginary axis under
`w ↦ c exp w`.
-/

open Set Topology

noncomputable section

namespace SingularInstanton

/-- Having two sides is carried over by a homeomorphism. -/
theorem HasTwoSides.preimage {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {C : Set T}
    (hC : HasTwoSides C) (φ : S ≃ₜ T) : HasTwoSides (φ ⁻¹' C) := by
  intro c hc N hN
  obtain ⟨U, hU, hUo, hcU, A, B, hA, hB, hpA, hpB, hd, hAB, hcl⟩ := hC (φ c) hc
    (φ.symm ⁻¹' N) (φ.symm.continuous.continuousAt.preimage_mem_nhds
      (by rwa [φ.symm_apply_apply]))
  refine ⟨φ ⁻¹' U, fun x hx => by simpa using hU hx, hUo.preimage φ.continuous, hcU,
    φ ⁻¹' A, φ ⁻¹' B, hA.preimage φ.continuous, hB.preimage φ.continuous,
    φ.isPreconnected_preimage.2 hpA, φ.isPreconnected_preimage.2 hpB, hd.preimage _, ?_, ?_⟩
  · rw [← preimage_sdiff, hAB, preimage_union]
  · rw [← φ.preimage_closure, ← φ.preimage_closure, ← preimage_inter, ← preimage_inter]
    exact preimage_mono hcl

/-- The unit circle of `ℂ` has two sides. -/
theorem hasTwoSides_unitCircle : HasTwoSides {z : ℂ | ‖z‖ = 1} := by
  intro c hc N hN
  have hc1 : ‖c‖ = 1 := hc
  have hc0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc1; exact zero_ne_one hc1
  set m : ℂ → ℂ := fun w => c * Complex.exp w with hmdef
  have hm : Continuous m := continuous_const.mul Complex.continuous_exp
  have hopen : IsOpenMap m := (Homeomorph.mulLeft₀ c hc0).isOpenMap.comp Complex.isOpenMap_exp
  have hnorm : ∀ w : ℂ, ‖m w‖ = Real.exp w.re := fun w => by
    rw [hmdef, norm_mul, hc1, one_mul, Complex.norm_exp]
  have h0 : m ⁻¹' N ∈ 𝓝 (0 : ℂ) := hm.continuousAt.preimage_mem_nhds (by simpa [hmdef] using hN)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  set L : Set ℂ := Metric.ball 0 ε ∩ {w | w.re < 0}
  set R : Set ℂ := Metric.ball 0 ε ∩ {w | 0 < w.re}
  refine ⟨m '' Metric.ball 0 ε, image_subset_iff.2 hball, hopen _ Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self hε, by simp [hmdef]⟩, m '' L, m '' R,
    hopen _ (Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)),
    hopen _ (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)),
    (((convex_ball (0 : ℂ) ε).inter (convex_halfSpace_re_lt 0)).isPreconnected).image _
      hm.continuousOn,
    (((convex_ball (0 : ℂ) ε).inter (convex_halfSpace_re_gt 0)).isPreconnected).image _
      hm.continuousOn, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩ ⟨v, ⟨-, hv⟩, hvw⟩
    have h := (hnorm v).symm.trans ((congrArg norm hvw).trans (hnorm w))
    rw [Real.exp_eq_exp] at h
    exact (hw.trans hv).ne' h
  · ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hre : w.re ≠ 0 := fun h0 => hz (by
        show ‖m w‖ = 1
        rw [hnorm, h0, Real.exp_zero])
      rcases lt_or_gt_of_ne hre with h | h
      · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
      · exact Or.inr ⟨w, ⟨hw, h⟩, rfl⟩
    · rintro (⟨w, ⟨hw, h⟩, rfl⟩ | ⟨w, ⟨hw, h⟩, rfl⟩)
      all_goals
        refine ⟨⟨w, hw, rfl⟩, fun hz => ?_⟩
        have hz' : ‖m w‖ = 1 := hz
        rw [hnorm, Real.exp_eq_one_iff] at hz'
      · exact (show w.re < 0 from h).ne hz'
      · exact (show 0 < w.re from h).ne' hz'
  · rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
    have hw0 : w.re = 0 := by
      have hz' : ‖m w‖ = 1 := hz
      rwa [hnorm, Real.exp_eq_one_iff] at hz'
    have hball : Metric.ball (0 : ℂ) ε ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hL : w ∈ closure {v : ℂ | v.re < 0} := by
      rw [Complex.closure_setOfPred_re_lt]; exact hw0.le
    have hR : w ∈ closure {v : ℂ | 0 < v.re} := by
      rw [Complex.closure_setOfPred_lt_re]; exact hw0.ge
    exact ⟨image_closure_subset_closure_image hm
        ⟨w, Metric.isOpen_ball.inter_closure ⟨hw, hL⟩, rfl⟩,
      image_closure_subset_closure_image hm
        ⟨w, Metric.isOpen_ball.inter_closure ⟨hw, hR⟩, rfl⟩⟩

namespace HemisphereComplex

open SeifertSurface.Hemisphere

/-- The circle `∂ω` of the hemisphere as the preimage of the unit circle of `ℂ`. -/
theorem circles_eq_preimage : circles = (planeHomeo.symm.trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph) ⁻¹' {z : ℂ | ‖z‖ = 1} := by
  ext s
  rw [mem_preimage, mem_ofPred_eq, Homeomorph.trans_apply,
    LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.norm_map,
    ← mem_boundaryCircles_iff, Homeomorph.apply_symm_apply]

/-- The circle `∂ω` is closed in the plane. -/
theorem isClosed_circles : IsClosed circles := by
  rw [circles_eq_preimage]
  exact (isClosed_eq continuous_norm continuous_const).preimage (Homeomorph.continuous _)

/-- The circle `∂ω` has two sides in the plane. -/
theorem hasTwoSides_circles : HasTwoSides circles := by
  rw [circles_eq_preimage]
  exact hasTwoSides_unitCircle.preimage _

end HemisphereComplex

end SingularInstanton
