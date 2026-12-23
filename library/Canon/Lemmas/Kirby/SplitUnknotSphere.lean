/-
A component of a link in `ℝ³` bounds a disc in the 3-sphere exactly when it bounds one in `ℝ³`.
-/
import Canon.Kirby.BlowUp
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Knot.SpanningDisc
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spanning discs in the 3-sphere and in `ℝ³`

The first Kirby move inserts or eliminates a component that bounds a smoothly embedded disc
missing the other components (`Kirby.IsSplitUnknot`).  For a link of `ℝ³`, seen in the 3-sphere
`S³ = ℝ³ ∪ {∞}` through the inverse stereographic projection, such a disc in the sphere may pass
through the point at infinity.  Here it is shown that this does not matter: the disc can be pushed
off the point at infinity without moving the link, so the component bounds a disc in the sphere
if and only if it bounds one in `ℝ³`.

The push is a diffeomorphism of the sphere supported in a small ball about the pole which moves
a point off the disc to the pole; such a point exists because the disc is a null set in a chart.

The same push shows that a component of any link in the sphere that bounds such a disc is
unknotted: pushed off the pole, the disc is a disc of `ℝ³`, along which the component shrinks to
a small ellipse.  So the trefoil bounds no disc in the sphere either.

## Main results

* `Manifold.exists_diffeomorph_push_zero`: a point near the origin of a finite-dimensional space
  is carried to the origin by a diffeomorphism supported in a given ball.
* `Kirby.volume_image_complex_eq_zero`: a differentiable image of a plane region in `ℝ³` is a
  null set.
* `Kirby.exists_diffeomorph_sphere_forall_ne_pole`: a smooth disc in the 3-sphere is pushed off
  the pole by a diffeomorphism which fixes a given closed set away from the pole.
* `Kirby.exists_diffeomorph_sphere_stereoInv_disc`: after such a push, an embedded disc in the
  sphere is the image of an embedded disc of `ℝ³` under the inverse stereographic projection.
* `Kirby.isSplitUnknot_toSphere_iff`: a component of a link of `ℝ³` bounds a disc missing the
  other components in the sphere if and only if it does so in `ℝ³`.
* `Kirby.isBlowUp_toSphere_iff`, `Kirby.isStabilization_toSphere_iff`: the first Kirby move
  between framed links of `ℝ³` seen in the sphere is the first Kirby move in `ℝ³`.
* `Kirby.IsSplitUnknot.exists_homeomorph_image_range_eq_greatCircle`: a component of a link in
  the 3-sphere that bounds a disc missing the other components is unknotted, that is, mapped onto
  a great circle by a homeomorphism of the sphere.
* `Kirby.not_isSplitUnknot_torusKnot_three_two`, `Kirby.not_isSplitUnknot_toSphere_leftTrefoil`:
  the trefoil, as the torus knot `T(3, 2)` of the sphere and as the left trefoil of `ℝ³` seen in
  the sphere, bounds no embedded disc.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pushing a point to the origin.**  For every radius `r > 0` there is a `δ > 0` such that
every point `a` of the finite-dimensional space `E` with `‖a‖ < δ` is carried to the origin by a
diffeomorphism of `E` which is the identity outside the closed ball of radius `r` about the
origin.  (The diffeomorphism is `x ↦ x - β x • a` for a bump function `β` which is `1` near the
origin and vanishes outside the ball; it is a bijection with bijective differential as soon as
`a` is small against the Lipschitz constant of `β`.) -/
theorem exists_diffeomorph_push_zero {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : E, ‖a‖ < δ →
      ∃ φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, φ a = 0 ∧ ∀ x ∉ closedBall (0 : E) r, φ x = x := by
  let β : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  have hβs : ContDiff ℝ ∞ (β : E → ℝ) := β.contDiff
  obtain ⟨C, hC⟩ := hβs.lipschitzWith_of_hasCompactSupport β.hasCompactSupport (by simp)
  refine ⟨min (r / 2) (1 / (C + 1)), by positivity, fun a ha => ?_⟩
  have ha1 : ‖a‖ < r / 2 := lt_of_lt_of_le ha (min_le_left _ _)
  have ha2 : (C : ℝ) * ‖a‖ < 1 := by
    have h1 : ‖a‖ < 1 / ((C : ℝ) + 1) := lt_of_lt_of_le ha (min_le_right _ _)
    have h2 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ h2] at h1
    nlinarith [norm_nonneg a, C.coe_nonneg]
  set h : E → E := fun x => x - β x • a with hh
  have hsm : ContDiff ℝ ∞ h := contDiff_id.sub (hβs.smul contDiff_const)
  have hinj : Injective h := by
    intro x y hxy
    have h1 : x - y = (β x - β y) • a := by
      have h2 : x - β x • a = y - β y • a := hxy
      rw [sub_smul]
      linear_combination (norm := module) h2
    have h3 : ‖x - y‖ ≤ C * ‖x - y‖ * ‖a‖ := by
      calc ‖x - y‖ = |β x - β y| * ‖a‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
        _ ≤ C * ‖x - y‖ * ‖a‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
          have := hC.dist_le_mul x y
          rwa [Real.dist_eq, dist_eq_norm] at this
    have h4 : ‖x - y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hsurj : Surjective h := by
    intro y
    have hc : ContinuousOn (fun s : ℝ => β (y + s • a) - s) (Icc (0 : ℝ) 1) := by
      have : Continuous fun s : ℝ => β (y + s • a) - s := by
        have := hβs.continuous
        fun_prop
      exact this.continuousOn
    have h0 : (0 : ℝ) ∈ Icc (β (y + (1 : ℝ) • a) - 1) (β (y + (0 : ℝ) • a) - 0) :=
      ⟨by linarith [β.le_one (x := y + (1 : ℝ) • a)], by linarith [β.nonneg (x := y + (0 : ℝ) • a)]⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc h0
    refine ⟨y + s • a, ?_⟩
    have hs' : β (y + s • a) = s := by linarith
    simp only [hh, hs']
    abel
  have hder : ∀ x, HasFDerivAt h
      (ContinuousLinearMap.id ℝ E - (fderiv ℝ (β : E → ℝ) x).smulRight a) x := fun x => by
    have h1 : HasFDerivAt (β : E → ℝ) (fderiv ℝ (β : E → ℝ) x) x :=
      (hβs.differentiable (by simp) x).hasFDerivAt
    exact (hasFDerivAt_id x).sub (h1.smul_const a)
  have hbij : ∀ x, Bijective (fderiv ℝ h x) := fun x => by
    rw [(hder x).fderiv]
    have hi : Injective (ContinuousLinearMap.id ℝ E - (fderiv ℝ (β : E → ℝ) x).smulRight a) := by
      rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 : u = (fderiv ℝ (β : E → ℝ) x u) • a := by
        have h2 : u - (fderiv ℝ (β : E → ℝ) x u) • a = 0 := by simpa using hu
        exact sub_eq_zero.1 h2
      have h3 : ‖u‖ ≤ C * ‖u‖ * ‖a‖ := by
        calc ‖u‖ = ‖fderiv ℝ (β : E → ℝ) x u‖ * ‖a‖ := by
              conv_lhs => rw [h1]
              rw [norm_smul]
          _ ≤ C * ‖u‖ * ‖a‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
            exact ((fderiv ℝ (β : E → ℝ) x).le_opNorm u).trans
              (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg u))
      by_contra hne
      have hpos : 0 < ‖u‖ := norm_pos_iff.2 hne
      nlinarith
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.2 hsm) ⟨hinj, hsurj⟩ fun x => by
      rw [mfderiv_eq_fderiv]
      exact hbij x
  refine ⟨φ, ?_, fun x hx => ?_⟩
  · rw [hφ]
    have h1 : β a = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact ha1.le)
    simp [hh, h1]
  · rw [hφ]
    have h1 : β x = 0 := β.zero_of_le_dist (by
      rw [mem_closedBall, not_le] at hx
      exact hx.le)
    simp [hh, h1]

end Manifold

namespace Kirby

/-- The image of a subset of the plane under a map into `ℝ³` which is differentiable on the
subset is a null set. -/
theorem volume_image_complex_eq_zero {f : ℂ → EuclideanSpace ℝ (Fin 3)} {s : Set ℂ}
    (hf : DifferentiableOn ℝ f s) : MeasureTheory.volume (f '' s) = 0 := by
  -- the projection of `ℝ³` to the plane of the first two coordinates
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))
  -- the plane itself
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  have hW : W ≠ ⊤ := by
    intro h
    have h1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ W := by
      rw [h]
      exact Submodule.mem_top
    simp [W] at h1
  have hW0 : MeasureTheory.volume (W : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule _ W hW
  have hsub : f '' s ⊆ (f ∘ P) '' ((W : Set (EuclideanSpace ℝ (Fin 3))) ∩ P ⁻¹' s) := by
    rintro _ ⟨w, hw, rfl⟩
    have hP : P !₂[w.re, w.im, 0] = w := by
      apply Complex.ext <;> simp [P]
    refine ⟨!₂[w.re, w.im, 0], ⟨?_, ?_⟩, ?_⟩
    · simp [W]
    · rw [mem_preimage, hP]
      exact hw
    · simp only [comp_apply, hP]
  have hd : DifferentiableOn ℝ (f ∘ P) ((W : Set (EuclideanSpace ℝ (Fin 3))) ∩ P ⁻¹' s) :=
    hf.comp P.differentiableOn fun y hy => hy.2
  exact MeasureTheory.measure_mono_null hsub
    (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hd
      (MeasureTheory.measure_mono_null inter_subset_left hW0))

/-- The stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)` is smooth at every point of `ℝ⁴`
with `y₃ ≠ 1`. -/
theorem contDiffAt_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ≠ 1) :
    ContDiffAt ℝ ∞ Knot.stereoProj y := by
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z j) y :=
    fun j => contDiffAt_euclidean.1 contDiffAt_id j
  have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => (1 - z 3)⁻¹) y :=
    (contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hy))
  have h2 : ContDiffAt ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 4) => (!₂[z 0, z 1, z 2] : EuclideanSpace ℝ (Fin 3))) y := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact h1.smul h2

/-- The stereographic projection from the pole `(0, 0, 0, 1)` is smooth on the 3-sphere away
from the pole. -/
theorem contMDiffAt_stereoProj_coe {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))) y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contDiffAt_stereoProj hy).contMDiffAt.comp y contMDiff_coe_sphere.contMDiffAt

/-- The only point of the 3-sphere with last coordinate `1` is the pole, the antipode of the
image of the origin under the inverse stereographic projection. -/
theorem eq_neg_stereoInv_zero {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1) : y = -Knot.stereoInv 0 := by
  have hn : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have h2 : (y : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (y : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (y : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    rw [← Knot.norm_sq_eq_sum_four, hn, one_pow]
  rw [hy] at h2
  have hs0 := sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 0)
  have hs1 := sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 1)
  have hs2 := sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) 2)
  have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by nlinarith
  have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by nlinarith
  have h2' : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by nlinarith
  apply Subtype.ext
  rw [coe_neg_sphere, Knot.stereoInv_zero]
  ext i
  fin_cases i <;> simp [h0, h1, h2', hy]

/-- **Pushing a disc off the pole.**  Let `d` be a smooth map of the plane into the 3-sphere and
`K` a closed subset of the sphere which does not contain the pole `(0, 0, 0, 1)`.  Then there is
a diffeomorphism of the sphere which fixes every point of `K` and after which the image of `d`
misses the pole.  (The image of `d` is a null set in a chart about the pole, so some point `p`
near the pole is not in it; a diffeomorphism supported in a small ball about the pole, away from
`K`, moves `p` to the pole.) -/
theorem exists_diffeomorph_sphere_forall_ne_pole {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d) {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsClosed K)
    (hKp : ∀ y ∈ K, (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ y ∈ K, Φ y = y) ∧
      ∀ w, (Φ (d w) : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the chart about the pole and its left inverse
  set ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => -Knot.stereoInv x with hψdef
  set g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun y => Knot.stereoProj (-(y : EuclideanSpace ℝ (Fin 4))) with hgdef
  have hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := contMDiff_neg_sphere.comp Knot.contMDiff_stereoInv
  have hg : ∀ q, g (ψ q) = q := fun q => by
    simp only [hgdef, hψdef, coe_neg_sphere, neg_neg]
    exact Knot.stereoProj_stereoInv q
  have hrange : range ψ =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := Knot.stereoInv_apply_three_ne_one x
      change ((-Knot.stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) 3 ≠ -1
      rw [coe_neg_sphere, PiLp.neg_apply, ne_eq, neg_inj]
      exact h1
    · intro hy
      have h1 : (-y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range Knot.stereoInv := by
        rw [Knot.range_stereoInv]
        change ((-y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1
        rw [coe_neg_sphere, PiLp.neg_apply]
        intro h2
        exact hy (by linarith)
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, by simp only [hψdef, hx, neg_neg]⟩
  have hc3 : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 3 :=
    (EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_subtype_val
  have hr : IsOpen (range ψ) := by
    rw [hrange]
    exact isOpen_ne_fun hc3 continuous_const
  have hgs : ∀ x ∈ range ψ, ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g x := by
    intro x hx
    rw [hrange] at hx
    have h1 : ((-x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
      simp only [coe_neg_sphere, PiLp.neg_apply, ne_eq]
      intro h2
      exact hx (by linarith)
    have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        ((fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))) ∘
            fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => -z) x :=
      (contMDiffAt_stereoProj_coe h1).comp x contMDiff_neg_sphere.contMDiffAt
    exact h2
  -- a ball about the origin of the chart whose image misses `K`
  have h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ψ ⁻¹' Kᶜ := by
    intro h0
    refine hKp _ h0 ?_
    simp only [hψdef, coe_neg_sphere, Knot.stereoInv_zero]
    simp
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hψ.continuous) 0 h0K
  have hrK : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ε / 2), ψ q ∉ K := fun q hq =>
    hεK (closedBall_subset_ball (by linarith) hq)
  obtain ⟨δ, hδ, hpush⟩ :=
    Manifold.exists_diffeomorph_push_zero (E := EuclideanSpace ℝ (Fin 3)) (half_pos hε)
  -- a point of the chart near the origin which is not on the image of `d`
  have hnull : MeasureTheory.volume {a : EuclideanSpace ℝ (Fin 3) | ψ a ∈ range d} = 0 := by
    have hdiff : DifferentiableOn ℝ (g ∘ d) (d ⁻¹' range ψ) := by
      intro w hw
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (g ∘ d) w :=
        (hgs (d w) hw).comp w hd.contMDiffAt
      exact ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)).differentiableWithinAt
    refine MeasureTheory.measure_mono_null ?_ (volume_image_complex_eq_zero hdiff)
    rintro a ⟨w, hw⟩
    exact ⟨w, ⟨a, hw.symm⟩, by simp only [comp_apply, hw, hg]⟩
  obtain ⟨a, haδ, had⟩ : ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, ψ a ∉ range d := by
    by_contra hcon
    push Not at hcon
    have h1 : MeasureTheory.volume (ball (0 : EuclideanSpace ℝ (Fin 3)) δ) = 0 :=
      MeasureTheory.measure_mono_null (fun a ha => hcon a ha) hnull
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin 3)) hδ).ne' h1
  obtain ⟨φ, hφa, hφid⟩ := hpush a (by simpa using haδ)
  -- the push, implanted into the sphere
  obtain ⟨Φ, -, hΦ⟩ := Manifold.exists_diffeomorph_implant (I := 𝓡 3) (V := ℝ) hψ hr hg hgs
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ε / 2))
    (h := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => φ p.2)
    ((contMDiff_iff_contDiff.1 φ.contMDiff).comp contDiff_snd) (fun _ q hq => hφid q hq)
    (fun _ => ⟨φ.symm, contMDiff_iff_contDiff.1 φ.symm.contMDiff, φ.symm_apply_apply,
      φ.apply_symm_apply⟩)
  refine ⟨Φ 0, fun y hy => ?_, fun w hw => ?_⟩
  · rw [hΦ]
    refine Manifold.implant_of_notMem_image hg (fun q hq => hφid q hq) ?_
    rintro ⟨q, hq, rfl⟩
    exact hrK q hq hy
  · have h1 : Φ 0 (d w) = ψ 0 := eq_neg_stereoInv_zero hw
    have h2 : Φ 0 (ψ a) = ψ 0 := by
      rw [hΦ, Manifold.implant_apply hg, hφa]
    exact had ⟨w, (Φ 0).injective (h1.trans h2.symm)⟩

/-- **A disc in the 3-sphere is a disc of `ℝ³`, after a push.**  Let `d` be a smooth map of the
plane into the 3-sphere which is injective with injective differential on the closed unit disc,
and `K` a closed subset of the sphere which does not contain the pole `(0, 0, 0, 1)`.  Then there
are a diffeomorphism `Φ` of the sphere which fixes every point of `K` and a smooth map `d₀` of the
plane into `ℝ³`, injective with injective differential on the closed unit disc, such that `Φ ∘ d`
is `d₀` followed by the inverse stereographic projection. -/
theorem exists_diffeomorph_sphere_stereoInv_disc
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (hinj : InjOn d (closedBall 0 1))
    (himm : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w))
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsClosed K)
    (hKp : ∀ y ∈ K, (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1) :
    ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (d₀ : ℂ → EuclideanSpace ℝ (Fin 3)),
      (∀ y ∈ K, Φ y = y) ∧ ContDiff ℝ ∞ d₀ ∧ InjOn d₀ (closedBall 0 1) ∧
        (∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d₀ w)) ∧
        ∀ w, Knot.stereoInv (d₀ w) = Φ (d w) := by
  obtain ⟨Φ, hΦK, hΦd⟩ := exists_diffeomorph_sphere_forall_ne_pole hd hK hKp
  set d₀ : ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun w => Knot.stereoProj (Φ (d w) : EuclideanSpace ℝ (Fin 4)) with hd₀
  have hkey : ∀ w, Knot.stereoInv (d₀ w) = Φ (d w) := fun w =>
    Subtype.ext (Knot.stereoInv_stereoProj (by simp) (hΦd w))
  have hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d₀ := fun w => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞
        ((fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))) ∘ (Φ ∘ d)) w :=
      (contMDiffAt_stereoProj_coe (hΦd w)).comp w (Φ.contMDiff.comp hd).contMDiffAt
    exact h1
  refine ⟨Φ, d₀, hΦK, contMDiff_iff_contDiff.1 hsm, fun w hw w' hw' h => ?_, fun w hw => ?_, hkey⟩
  · have h1 : Φ (d w) = Φ (d w') := by rw [← hkey w, ← hkey w', h]
    exact hinj hw hw' (Φ.injective h1)
  · -- `d` is the disc in `ℝ³` followed by a smooth map, so the disc in `ℝ³` is immersed
    have hcomp : d = (fun x => Φ.symm (Knot.stereoInv x)) ∘ d₀ := by
      funext w
      simp only [comp_apply, hkey, Diffeomorph.symm_apply_apply]
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x => Φ.symm (Knot.stereoInv x)) (d₀ w) :=
      (Φ.symm.contMDiff.comp Knot.contMDiff_stereoInv).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) d₀ w := hsm.mdifferentiableAt (by simp)
    have h3 := himm w hw
    rw [hcomp, mfderiv_comp w h1 h2] at h3
    rw [← mfderiv_eq_fderiv]
    exact Injective.of_comp h3

variable {n : ℕ}

/-- **Spanning discs in the 3-sphere and in `ℝ³`.**  A component of a link in `ℝ³` bounds a
smoothly embedded disc missing the other components in the 3-sphere `S³ = ℝ³ ∪ {∞}` if and only
if it bounds such a disc in `ℝ³`: a disc in the sphere through the point at infinity is first
pushed off that point, by a diffeomorphism of the sphere which fixes the link. -/
theorem isSplitUnknot_toSphere_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (k : Fin n) : IsSplitUnknot L.toSphere k ↔ IsSplitUnknot L k := by
  constructor
  · rintro ⟨d, hd, hinj, himm, hb, hmiss⟩
    have hKp : ∀ y ∈ L.toSphere.carrier, (y : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
      intro y hy
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact Knot.stereoInv_apply_three_ne_one _
    obtain ⟨Φ, d₀, hΦK, hd₀, hinj₀, himm₀, hkey⟩ :=
      exists_diffeomorph_sphere_stereoInv_disc hd hinj himm L.toSphere.isClosed_carrier hKp
    have hfix : ∀ i t, Φ (Knot.stereoInv (L i t)) = Knot.stereoInv (L i t) := fun i t =>
      hΦK _ (mem_iUnion.2 ⟨i, t, rfl⟩)
    refine ⟨d₀, contMDiff_iff_contDiff.2 hd₀, hinj₀, fun w hw => ?_, fun t => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv]
      exact himm₀ w hw
    · apply Knot.stereoInv_injective
      rw [hkey, hb t, Knot.Link.toSphere_apply, hfix]
    · rintro j hj t ⟨w, hw, hwt⟩
      have h1 : Φ (d w) = Φ (Knot.stereoInv (L j t)) := by rw [hfix, ← hwt, hkey]
      exact hmiss j hj t ⟨w, hw, Φ.injective h1⟩
  · rintro ⟨d, hd, hinj, himm, hb, hmiss⟩
    refine ⟨Knot.stereoInv ∘ d, Knot.contMDiff_stereoInv.comp hd,
      Knot.stereoInv_injective.comp_injOn hinj, fun w hw => ?_,
      fun t => congrArg Knot.stereoInv (hb t), ?_⟩
    · have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (d w) :=
        Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) d w := hd.mdifferentiableAt (by simp)
      rw [mfderiv_comp w h1 h2]
      exact (Knot.mfderiv_stereoInv_injective (d w)).comp (himm w hw)
    · rintro j hj t ⟨w, hw, hwt⟩
      exact hmiss j hj t ⟨w, hw, Knot.stereoInv_injective hwt⟩

variable {m : ℕ}

/-- **The insertion of a split unknot in the 3-sphere and in `ℝ³`.**  For framed links of `ℝ³`
seen in the 3-sphere, the insertion of a component with framing `±1` that bounds a disc missing
the other components is the same relation as in `ℝ³`. -/
theorem isBlowUp_toSphere_iff (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsBlowUp L.toSphere L'.toSphere ↔ IsBlowUp L L' := by
  constructor
  · rintro ⟨k, ι, hι, hsub, hfr, hk, hs⟩
    refine ⟨k, ι, hι, Knot.Link.ext fun i t => Knot.stereoInv_injective ?_, hfr, hk,
      (isSplitUnknot_toSphere_iff _ k).1 hs⟩
    exact congrArg
      (fun K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m => K i t) hsub
  · rintro ⟨k, ι, hι, hsub, hfr, hk, hs⟩
    refine ⟨k, ι, hι, ?_, hfr, hk, (isSplitUnknot_toSphere_iff _ k).2 hs⟩
    change L'.toLink.toSphere.sublink ι = L.toLink.toSphere
    rw [← hsub]
    exact Knot.Link.ext fun i t => rfl

/-- **The first Kirby move in the 3-sphere and in `ℝ³`.**  Two framed links of `ℝ³`, seen in the
3-sphere, are related by the insertion or the elimination of a component with framing `±1` that
bounds a disc missing the other components if and only if they are so related in `ℝ³`. -/
theorem isStabilization_toSphere_iff (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsStabilization L.toSphere L'.toSphere ↔ IsStabilization L L' :=
  or_congr (isBlowUp_toSphere_iff L L') (isBlowUp_toSphere_iff L' L)

/-! ### Unknottedness in the 3-sphere -/

/-- **A component of a link in the 3-sphere that bounds a disc is unknotted.**  If a component
of a link in the 3-sphere bounds a smoothly embedded disc missing the other components, then a
homeomorphism of the sphere maps its image onto the great circle `x₂ = x₃ = 0`.  (The disc is
pushed off the pole and projected to `ℝ³`, where the component shrinks along the disc to a small
ellipse.) -/
theorem IsSplitUnknot.exists_homeomorph_image_range_eq_greatCircle
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {k : Fin n}
    (h : IsSplitUnknot L k) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' range (L k) = Sphere3.greatCircle := by
  obtain ⟨d, hd, hinj, himm, hb, -⟩ := h
  obtain ⟨Φ, d₀, -, hd₀, hinj₀, himm₀, hkey⟩ :=
    exists_diffeomorph_sphere_stereoInv_disc hd hinj himm isClosed_empty (fun y hy => hy.elim)
  -- the component, pushed by `Φ`, is a knot of `ℝ³` seen in the sphere
  have hΦd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hmiss : ∀ i t,
      ((L.component k).map Φ Φ.contMDiff Φ.injective hΦd) i t ≠ Knot.spherePole := by
    intro i t
    rw [Knot.Link.map_apply, Knot.Link.component_apply, ← hb t, ← hkey]
    exact Knot.stereoInv_ne_spherePole _
  obtain ⟨K₀, -, hK₀⟩ := Knot.Link.exists_toSphere_eq _ hmiss
  have hK₀d : ∀ t : ℝ, d₀ (Complex.exp (t * Complex.I)) = K₀ 0 t := by
    intro t
    rw [hK₀, Knot.Link.map_apply, Knot.Link.component_apply, ← hb t, ← hkey,
      Knot.stereoProj_stereoInv]
  -- in `ℝ³` the knot bounds the disc `d₀`, so it is unknotted
  obtain ⟨φ, hφ⟩ := Knot.SpanningDisc.coarseEquivalent_range_unknot K₀ 0 hd₀ hinj₀ himm₀ hK₀d
  rw [Knot.carrier_unknot_eq_range] at hφ
  obtain ⟨ψ, hψ⟩ := Knot.exists_homeomorph_sphere_image_stereoInv φ hφ
  rw [Knot.stereoInv_image_range_unknotCurve] at hψ
  refine ⟨Φ.toHomeomorph.trans ψ, ?_⟩
  rw [← hψ]
  ext x
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ?_⟩
    rw [← hK₀d, hkey, hb]
    rfl
  · rintro ⟨y, ⟨z, ⟨t, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    rw [← hK₀d, hkey, hb]
    rfl

/-- The torus knot `T(3, 2)` of the 3-sphere, a trefoil, bounds no smoothly embedded disc: it
is knotted. -/
theorem not_isSplitUnknot_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    ¬ IsSplitUnknot (Knot.torusKnot 3 2 h) 0 := fun hs =>
  not_exists_homeomorph_image_range_torusKnot_three_two h
    hs.exists_homeomorph_image_range_eq_greatCircle

/-- The left trefoil of `ℝ³`, seen in the 3-sphere, bounds no smoothly embedded disc there. -/
theorem not_isSplitUnknot_toSphere_leftTrefoil :
    ¬ IsSplitUnknot Knot.leftTrefoil.toSphere 0 := by
  intro h
  obtain ⟨d, hd, hinj, himm, hb, -⟩ := (isSplitUnknot_toSphere_iff _ 0).1 h
  refine Knot.not_coarseEquivalent_leftTrefoil_unknot ?_
  rw [Knot.carrier_leftTrefoil_eq_range]
  refine Knot.SpanningDisc.coarseEquivalent_range_unknot Knot.leftTrefoil 0
    (contMDiff_iff_contDiff.1 hd) hinj (fun w hw => ?_) hb
  have h1 := himm w hw
  rwa [mfderiv_eq_fderiv] at h1

end Kirby
