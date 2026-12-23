/-
The metric and the unit field of auxiliary data are smooth on the complement of the link and the
arc.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Covariance
import Canon.InstantonFloer.Natural
import Canon.Lemmas.InstantonFloer.TangentField
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The metric and the unit field of auxiliary data

The Gram matrix of an orbifold metric is smooth and positive definite on the complement of the
link and the arc, since near each of its points the defining function of the link has a smooth
square root.  So the vector field divided by its length is smooth there.

## Main results

* `GaugeAnalysis.InstantonChain.smoothOn_metric`: the metric is smooth on the complement.
* `GaugeAnalysis.InstantonChain.smoothOn_unitField`: so is the vector field divided by its length.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric SingularInstanton Filter

noncomputable section

namespace GaugeAnalysis.InstantonChain

variable {U V : Set ℍ[ℝ]} {n : ℕ}
  {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- An orbifold metric is positive definite on the complement of the link and the arc. -/
theorem posDef_of_isOrbifoldMetric {G : Gram} (h : IsOrbifoldMetric Γ G) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) : (G x).PosDef := by
  obtain ⟨ζ, hζ, hsym, Q, -, -, hQ, hpos⟩ := h
  have hz : ζ x ≠ 0 := fun h => hx.2 (Or.inl ((hζ.2.1 x hx.1).1 h))
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = ζ x :=
    ⟨ζ x ^ (((2 : ℕ) : ℂ)⁻¹), Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hw
    exact hz hw.symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hsym x hx.1 hz) fun c hc => ?_
  have e : star c ⬝ᵥ (G x).mulVec c = ∑ i, ∑ j, G x i j * c i * c j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, hQ x w hx.1 hw hw0 c]
  refine hpos x w hx.1 hw c _ ?_ (Or.inl hc)
  field_simp

/-- An orbifold metric is smooth on the complement of the link and the arc. -/
theorem smoothOn_of_isOrbifoldMetric {G : Gram} (h : IsOrbifoldMetric Γ G) (i j : Fin 3) :
    SmoothOn (fun x => G x i j) Γ.complement := by
  obtain ⟨ζ, hζ, hsym, Q, hQs, -, hQ, -⟩ := h
  set V := Γ.complement
  intro y hy
  set r : ℍ[ℝ] → ℍ[ℝ] := fun z => ‖z‖⁻¹ • z with hr
  have hx : r y ∈ V := hy
  have hy0 : y ≠ 0 := by
    intro e
    have h1 : ‖r y‖ = 1 := hx.1
    simp [hr, e] at h1
  have hrs : ContDiffWithinAt ℝ ∞ r {z | r z ∈ V} y :=
    (contDiffAt_inv_norm_smul hy0).contDiffWithinAt
  have hζs : ContDiffWithinAt ℝ ∞ (fun z => ζ (r z)) {z | r z ∈ V} y :=
    (hζ.1 y (mem_sphere_zero_iff_norm.2 hx.1)).mono fun z hz => mem_sphere_zero_iff_norm.2 hz.1
  have hz0 : ∀ z, r z ∈ V → ζ (r z) ≠ 0 := fun z hz h =>
    hz.2 (Or.inl ((hζ.2.1 _ hz.1).1 h))
  have hζ0 : ζ (r y) ≠ 0 := hz0 y hx
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℂ, w ^ 2 = ζ (r y) :=
    ⟨ζ (r y) ^ (((2 : ℕ) : ℂ)⁻¹), Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  set w : ℍ[ℝ] → ℂ := fun z => w₀ * Complex.exp (Complex.log (ζ (r z) / ζ (r y)) / 2) with hw
  have hsl : ζ (r y) / ζ (r y) ∈ Complex.slitPlane := by
    rw [div_self hζ0]
    exact Complex.one_mem_slitPlane
  have hws : ContDiffWithinAt ℝ ∞ w {z | r z ∈ V} y := by
    have hl : ContDiffWithinAt ℝ ∞ (fun z => Complex.log (ζ (r z) / ζ (r y))) {z | r z ∈ V} y :=
      ((Complex.contDiffAt_log hsl).restrict_scalars ℝ).comp_contDiffWithinAt
        (f := fun z => ζ (r z) / ζ (r y)) y (hζs.div_const _)
    exact contDiffWithinAt_const.mul ((hl.div_const _).cexp)
  have hwne : ∀ z, w z ≠ 0 := fun z => mul_ne_zero
    (fun e => hζ0 (by rw [← hw₀, e, zero_pow two_ne_zero])) (Complex.exp_ne_zero _)
  have hwsq : ∀ z, r z ∈ V → w z ^ 2 = ζ (r z) := fun z hz => by
    rw [hw, mul_pow, hw₀, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), Complex.exp_log (div_ne_zero (hz0 z hz) hζ0),
      mul_div_cancel₀ _ hζ0]
  have hfix : ∀ z, r z ∈ V → ‖r z‖⁻¹ • r z = r z := fun z hz => by
    rw [show ‖r z‖ = 1 from hz.1, inv_one, one_smul]
  have hrad : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] => ζ (‖q‖⁻¹ • q)) (r y) :=
    hζ.1.contDiffAt_radial isOpen_univ (Set.univ_inter _).symm (mem_sphere_zero_iff_norm.2 hx.1)
  have hdζ : ∀ b, ContDiffWithinAt ℝ ∞ (fun z => frameDeriv b ζ (r z)) {z | r z ∈ V} y := by
    intro b
    have h1 : ContDiffWithinAt ℝ ∞
        (fun z => fderiv ℝ (fun q : ℍ[ℝ] => ζ (‖q‖⁻¹ • q)) (r z) (r z * imUnit b))
        {z | r z ∈ V} y :=
      (((hrad.fderiv_right (m := ∞) (by simp)).comp_contDiffWithinAt y hrs)).clm_apply
        (hrs.mul contDiffWithinAt_const)
    have e : ∀ z ∈ {z | r z ∈ V}, frameDeriv b ζ (r z) =
        fderiv ℝ (fun q : ℍ[ℝ] => ζ (‖q‖⁻¹ • q)) (r z) (r z * imUnit b) := fun z hz => by
      rw [← frameDeriv_radial b ζ hz.1]
      exact frameDeriv_eq_of_hasFDerivAt b ((hζ.1.contDiffAt_radial isOpen_univ
        (Set.univ_inter _).symm (mem_sphere_zero_iff_norm.2 hz.1)).differentiableAt
          (by simp)).hasFDerivAt
    exact h1.congr e (e y hx)
  set L : (Fin 3 → ℝ) → ℍ[ℝ] → ℝ := fun c z => Q ((r z, w z),
    (∑ b, c b • (r z * imUnit b), (∑ b, c b • frameDeriv b ζ (r z)) / (2 * w z))) with hL
  have hLs : ∀ c, ContDiffWithinAt ℝ ∞ (L c) {z | r z ∈ V} y := fun c => by
    have h2 : ContDiffWithinAt ℝ ∞ (fun z => (2 * w z)⁻¹) {z | r z ∈ V} y :=
      (contDiffWithinAt_const.mul hws).inv (mul_ne_zero two_ne_zero (hwne y))
    refine hQs.contDiffAt.comp_contDiffWithinAt y ((hrs.prodMk hws).prodMk
      ((ContDiffWithinAt.sum fun b _ => (hrs.mul contDiffWithinAt_const).const_smul (c b)).prodMk
        ?_))
    simp only [div_eq_mul_inv]
    exact (ContDiffWithinAt.sum fun b _ => (hdζ b).const_smul (c b)).mul h2
  have e : ∀ z ∈ {z | r z ∈ V}, G (r z) i j =
      (L (Pi.single i 1 + Pi.single j 1) z - L (Pi.single i 1) z - L (Pi.single j 1) z) / 2 := by
    intro z hz
    simp only [hL, ← hQ (r z) (w z) hz.1 (hwsq z hz) (hwne z)]
    have hs := (hsym _ hz.1 (hz0 z hz)).apply i j
    simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hs]
    ring
  exact ((((hLs _).sub (hLs _)).sub (hLs _)).div_const _).congr e (e y hx)

/-- A vector field divided by its length for an orbifold metric is smooth on the complement of the
link and the arc. -/
theorem smoothOn_unitField_of_isOrbifoldMetric {G : Gram} (h : IsOrbifoldMetric Γ G)
    (J : TangentField Γ.link) (b : Fin 3) :
    SmoothOn (unitField G J.toFun b) Γ.complement := by
  intro y hy
  have hJ : ∀ c, ContDiffWithinAt ℝ ∞ (fun z => J.toFun c (‖z‖⁻¹ • z))
      {z | ‖z‖⁻¹ • z ∈ Γ.complement} y := fun c =>
    (J.smoothOn c y (mem_sphere_zero_iff_norm.2 hy.1)).mono fun z hz =>
      mem_sphere_zero_iff_norm.2 hz.1
  have hlen : 0 < ∑ c, ∑ d, G (‖y‖⁻¹ • y) c d * J.toFun c (‖y‖⁻¹ • y) *
      J.toFun d (‖y‖⁻¹ • y) := by
    obtain ⟨c, hc⟩ := J.exists_ne_zero _ hy.1
    have h := (posDef_of_isOrbifoldMetric h hy).dotProduct_mulVec_pos
      (x := fun d => J.toFun d (‖y‖⁻¹ • y)) fun e => hc (congrFun e c)
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h
    refine h.trans_eq (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_)
    ring
  exact (hJ b).div ((ContDiffWithinAt.sum fun c _ => ContDiffWithinAt.sum fun d _ =>
    ((smoothOn_of_isOrbifoldMetric h c d y hy).mul (hJ c)).mul (hJ d)).sqrt hlen.ne')
    (Real.sqrt_ne_zero'.2 hlen)

/-- The metric of auxiliary data is positive definite on the complement of the link and the
arc. -/
theorem posDef_metric (a : AuxData Γ A₀) {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    (a.metric x).PosDef :=
  posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1 hx

/-- The Gram matrix of the metric of auxiliary data is smooth on the complement of the link and
the arc. -/
theorem smoothOn_metric (a : AuxData Γ A₀) (i j : Fin 3) :
    SmoothOn (fun x => a.metric x i j) Γ.complement :=
  smoothOn_of_isOrbifoldMetric a.isAdmissible.2.2.1 i j

/-- The vector field divided by its length is smooth on the complement of the link and the arc. -/
theorem smoothOn_unitField (a : AuxData Γ A₀) (J : TangentField Γ.link) (b : Fin 3) :
    SmoothOn (unitField a.metric J.toFun b) Γ.complement :=
  smoothOn_unitField_of_isOrbifoldMetric a.isAdmissible.2.2.1 J b

end GaugeAnalysis.InstantonChain
