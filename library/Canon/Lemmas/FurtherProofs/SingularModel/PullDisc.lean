/-
Discs that a map carries to discs of the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.InstantonFloer.HopfModel.Pullback
import Canon.Lemmas.InstantonFloer.SplitLink.Model
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.Gauge
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Holonomies of a pullback of the Hopf model

The Hopf link has a flat model connection with holonomies of order four around the link and `-1`
around the arc.  Here its pullback along a smooth map `Ψ` of the quaternions to `ℂ × ℂ` is followed
around small discs of the sphere: if the image of a disc meets the Hopf link or its arc at the
centre alone and is transverse there, the pullback has the same holonomies.

## Main definitions

* `FurtherProofs.SingularModel.IsPullDisc`: discs with image in the domain off the centre.
* `FurtherProofs.SingularModel.imPair`: the two imaginary parts of a pair of complex numbers.

## Main results

* `FurtherProofs.SingularModel.IsPullDisc.re_holonomyAround_eq_zero`: discs across the link.
* `FurtherProofs.SingularModel.IsPullDisc.holonomyAround_eq_neg_one`: discs across the arc.
-/

open scoped Quaternion ContDiff Topology Real Manifold
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

variable {Ψ : ℍ[ℝ] → ℂ × ℂ} {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}

/-- The quaternion of a pair of complex numbers that is not zero is not zero. -/
theorem ofCoordPair_ne_zero {p : ℂ × ℂ} (hp : p ≠ 0) : ofCoordPair p ≠ 0 := fun h => hp <| by
  rw [← coordPair_ofCoordPair p, h, map_zero]

/-- The quaternion of a pair of complex numbers depends smoothly on the pair. -/
theorem contDiff_ofCoordPair : ContDiff ℝ ∞ ofCoordPair := by
  unfold ofCoordPair
  exact ((((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).smul contDiff_const)).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const)).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)

/-- The map `Ψ` sends the disc `δ` of the sphere, off its centre, to the domain of the Hopf
model. -/
structure IsPullDisc (Ψ : ℍ[ℝ] → ℂ × ℂ) (δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) : Prop where
  /-- The disc is smooth. -/
  contDiff : ContDiff ℝ ∞ δ
  /-- The disc lies on the unit sphere. -/
  norm_eq : ∀ y, ‖y‖ ≤ 1 → ‖δ y‖ = 1
  /-- The image of the centre is not zero. -/
  ne_zero : Ψ (δ 0) ≠ 0
  /-- Off its centre the disc is mapped to the domain. -/
  mem : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → Ψ (δ y) ∈ twoCone

/-- The projected image of a disc extends to a disc of the Hopf link, with the same holonomy around
its boundary. -/
theorem IsPullDisc.exists_hopfDisc (hΨ : ContDiff ℝ ∞ Ψ) (hδ : IsPullDisc Ψ δ) :
    ∃ δ', IsHopfDisc δ' ∧
      (δ' =ᶠ[𝓝 0] fun y => ‖ofCoordPair (Ψ (δ y))‖⁻¹ • ofCoordPair (Ψ (δ y))) ∧
      holonomyAround (pullModel Ψ) (fun τ => δ !₂[Real.cos τ, Real.sin τ]) =
        holonomyAround hopfModel fun τ => δ' !₂[Real.cos τ, Real.sin τ] := by
  set q : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => ofCoordPair (Ψ (δ y))
  have hq : ContDiff ℝ ∞ q := contDiff_ofCoordPair.comp (hΨ.comp hδ.contDiff)
  have hne (y) (hy : ‖y‖ ≤ 1) : q y ≠ 0 := ofCoordPair_ne_zero <| by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact hδ.ne_zero
    · exact fun h => (hδ.mem y hy hy0).1 (by rw [h]; rfl)
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (n := (⊤ : ℕ∞)) (isClosed_eq hq.continuous continuous_const)
    (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1))
    (Set.disjoint_left.2 fun y hy hy' => hne y (mem_closedBall_zero_iff.1 hy') hy)
  set δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => φ y • (‖q y‖⁻¹ • q y)
  have hφ1 (y) (hy : ‖y‖ ≤ 1) : δ' y = ‖q y‖⁻¹ • q y := by
    simp [δ', show φ y = 1 from h1.self_of_nhdsSet y (mem_closedBall_zero_iff.2 hy)]
  refine ⟨δ', ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_, fun y hy hy0 => ?_⟩, ?_, ?_⟩
  · by_cases hy : q y = 0
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 y hy] with z hz
      simp [δ', hz]
    · exact φ.contMDiff.contDiff.contDiffAt.smul
        (((hq.contDiffAt.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul hq.contDiffAt)
  · rw [hφ1 y hy]
    exact norm_smul_inv_norm (hne y hy)
  · rw [hφ1 y hy]
    exact (normalize_mem_complement (by rw [coordPair_ofCoordPair]; exact hδ.mem y hy hy0)).2
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 0 (by simp)] with z hz
    simp [δ', hz, q]
  · refine holonomyAround_eq_of_alongCurve fun τ => ?_
    have hc (t) : ‖circlePoint t‖ ≤ 1 ∧ circlePoint t ≠ 0 :=
      ⟨(norm_circlePoint t).le, fun h => by simpa [h] using norm_circlePoint t⟩
    have e : (fun τ => δ' !₂[Real.cos τ, Real.sin τ]) =
        pullLoop Ψ fun τ => δ (circlePoint τ) := funext fun t => hφ1 _ (hc t).1
    rw [e, ← alongCurve_pullModel (c := fun t => δ (circlePoint t))
      (hΨ.differentiable (by simp) _)
      ((hδ.contDiff.comp contDiff_circlePoint).differentiable (by simp) τ)
      (Eventually.of_forall fun t => hδ.norm_eq _ (hc t).1)
      (Eventually.of_forall fun t => hδ.mem _ (hc t).1 (hc t).2)]
    rfl

/-- Where a linear function of the image vanishes at the centre, its derivative along the projected
image is a multiple of that along the image. -/
theorem IsPullDisc.eq_zero_of_fderiv (hΨ : ContDiff ℝ ∞ Ψ) (hδ : IsPullDisc Ψ δ)
    {δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (hδ' : ContDiff ℝ ∞ δ')
    (he : δ' =ᶠ[𝓝 0] fun y => ‖ofCoordPair (Ψ (δ y))‖⁻¹ • ofCoordPair (Ψ (δ y)))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℂ × ℂ →L[ℝ] F}
    (h0 : T (Ψ (δ 0)) = 0) {y : EuclideanSpace ℝ (Fin 2)}
    (hz : T (coordPair (fderiv ℝ δ' 0 y)) = 0) :
    T (fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 y)) = 0 := by
  have hq0 : ofCoordPair (Ψ (δ 0)) ≠ 0 := ofCoordPair_ne_zero hδ.ne_zero
  have hg : HasFDerivAt (fun y => T (Ψ (δ y)))
      (T.comp ((fderiv ℝ Ψ (δ 0)).comp (fderiv ℝ δ 0))) 0 :=
    T.hasFDerivAt.comp 0 ((hΨ.differentiable (by simp) _).hasFDerivAt.comp 0
      (hδ.contDiff.differentiable (by simp) _).hasFDerivAt)
  have hk : DifferentiableAt ℝ (fun y => ‖ofCoordPair (Ψ (δ y))‖⁻¹) 0 :=
    DifferentiableAt.inv (DifferentiableAt.norm ℝ ((contDiff_ofCoordPair.comp
      (hΨ.comp hδ.contDiff)).differentiable (by simp) 0) hq0) (norm_ne_zero_iff.2 hq0)
  have h1 : HasFDerivAt (fun y => T (coordPair (δ' y)))
      (T.comp (coordPair.comp (fderiv ℝ δ' 0))) 0 :=
    T.hasFDerivAt.comp 0 (coordPair.hasFDerivAt.comp 0
      (hδ'.differentiable (by simp) _).hasFDerivAt)
  have h2 := (hk.hasFDerivAt.smul hg).congr_of_eventuallyEq
    (f₁ := fun y => T (coordPair (δ' y))) (by
      filter_upwards [he] with z hz
      rw [hz, map_smul, coordPair_ofCoordPair, map_smul]
      rfl)
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] F => L y) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, hz, h0] at h3
  simpa [h0, hq0] using h3.symm

/-- Around a disc on which one of the two numbers has a simple zero at the centre, the holonomy has
real part zero. -/
theorem IsPullDisc.re_holonomyAround_eq_zero (hΨ : ContDiff ℝ ∞ Ψ) (hδ : IsPullDisc Ψ δ)
    {T : ℂ × ℂ →L[ℝ] ℂ} (hT : T = ContinuousLinearMap.snd ℝ ℂ ℂ ∨ T = ContinuousLinearMap.fst ℝ ℂ ℂ)
    (h0 : T (Ψ (δ 0)) = 0) (hinj : ∀ y, T (fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 y)) = 0 → y = 0) :
    (holonomyAround (pullModel Ψ) fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  obtain ⟨δ', hδ', he, hhol⟩ := hδ.exists_hopfDisc hΨ
  rw [hhol]
  have h1 : T (coordPair (δ' 0)) = 0 := by
    rw [he.self_of_nhds, map_smul, coordPair_ofCoordPair, map_smul, h0, smul_zero]
  have h2 (y) (hy : T (coordPair (fderiv ℝ δ' 0 y)) = 0) : y = 0 :=
    hinj y (hδ.eq_zero_of_fderiv hΨ hδ'.contDiff he h0 hy)
  rcases hT with rfl | rfl
  · exact hδ'.re_eq_zero_of_simple_zero (Or.inl rfl) h1 h2
  · exact hδ'.re_eq_zero_of_simple_zero (Or.inr rfl) h1 h2

/-- The two imaginary parts of a pair of complex numbers. -/
def imPair : ℂ × ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prodMap Complex.imCLM

/-- The imaginary parts of a pair. -/
theorem imPair_apply (p : ℂ × ℂ) : imPair p = (p.1.im, p.2.im) := rfl

/-- The points of the great arc. -/
theorem exists_eq_greatArc {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hI : x.imI = 0) (hK : x.imK = 0)
    (hR : 0 < x.re) (hJ : 0 < x.imJ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, x = toQuaternion (greatHopf.arcCoe s) := by
  have h1 : x.re ^ 2 + x.imJ ^ 2 = 1 := by
    have h := inner_eq_components x x
    rw [real_inner_self_eq_norm_sq, hx, hI, hK] at h
    linarith
  have hlt : x.re < 1 := by nlinarith
  have hpi : (0 : ℝ) < π / 2 := by positivity
  set t := Real.arccos x.re / (π / 2) with ht
  have hang : π / 2 * t = Real.arccos x.re := by rw [ht, mul_div_cancel₀ _ hpi.ne']
  refine ⟨t, ⟨div_pos (Real.arccos_pos.2 hlt) hpi,
    (div_lt_one hpi).2 (Real.arccos_lt_pi_div_two.2 hR)⟩, ?_⟩
  have hcos : Real.cos (π / 2 * t) = x.re := by rw [hang, Real.cos_arccos (by linarith) hlt.le]
  have hsin : Real.sin (π / 2 * t) = x.imJ := by
    rw [hang, Real.sin_arccos, show 1 - x.re ^ 2 = x.imJ ^ 2 by linarith, Real.sqrt_sq hJ.le]
  rw [greatHopf_arcCoe, greatArc, hcos, hsin]
  ext <;> simp [toQuaternion_coords, hI, hK]

/-- Around a disc whose centre is mapped to positive reals and on which the two imaginary parts are
coordinates at the centre, the holonomy is `-1`. -/
theorem IsPullDisc.holonomyAround_eq_neg_one (hΨ : ContDiff ℝ ∞ Ψ) (hδ : IsPullDisc Ψ δ)
    (hre : 0 < (Ψ (δ 0)).1.re ∧ 0 < (Ψ (δ 0)).2.re) (h0 : imPair (Ψ (δ 0)) = 0)
    (hinj : ∀ y, imPair (fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 y)) = 0 → y = 0) :
    holonomyAround (pullModel Ψ) (fun τ => δ !₂[Real.cos τ, Real.sin τ]) = -1 := by
  obtain ⟨δ', hδ', he, hhol⟩ := hδ.exists_hopfDisc hΨ
  rw [hhol]
  have h2 (y) (hy : imPair (coordPair (fderiv ℝ δ' 0 y)) = 0) : y = 0 :=
    hinj y (hδ.eq_zero_of_fderiv hΨ hδ'.contDiff he h0 hy)
  have hk : 0 < ‖ofCoordPair (Ψ (δ 0))‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (ofCoordPair_ne_zero hδ.ne_zero))
  have hc : coordPair (δ' 0) = ‖ofCoordPair (Ψ (δ 0))‖⁻¹ • Ψ (δ 0) := by
    rw [he.self_of_nhds, map_smul, coordPair_ofCoordPair]
  simp only [coordPair_apply, Prod.ext_iff, Complex.ext_iff, Prod.smul_fst, Prod.smul_snd,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hc
  simp only [imPair_apply, Prod.mk_eq_zero] at h0
  rw [h0.1, h0.2, mul_zero] at hc
  obtain ⟨⟨hR, hI⟩, hJ, hK⟩ := hc
  obtain ⟨s, hs, hpt⟩ := exists_eq_greatArc (hδ'.norm_eq 0 (by simp)) hI hK
    ((mul_pos hk hre.1).trans_eq hR.symm) ((mul_pos hk hre.2).trans_eq hJ.symm)
  refine eq_neg_one_of_re_eq (norm_holonomyAround_of_re_eq_zero fun τ _ => ?_)
    (hδ'.re_holonomyAround_arc hs hpt ?_)
  · simp [alongCurve, re_hopfModel]
  rw [show deriv greatHopf.arcCoe s = _ from (hasDerivAt_greatArc s).deriv,
    Fintype.linearIndependent_iff]
  intro g hg
  set y := g 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    g 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with hy
  have hg' : fderiv ℝ δ' 0 y + g 2 • toQuaternion
      (!₂[-Real.sin (π / 2 * s) * (π / 2), 0, Real.cos (π / 2 * s) * (π / 2), 0] :
        EuclideanSpace ℝ (Fin 4)) = 0 := by
    rw [← hg, hy, map_add, map_smul, map_smul, Fin.sum_univ_three]
    simp
  have hI' := congrArg (fun q : ℍ[ℝ] => q.imI) hg'
  have hK' := congrArg (fun q : ℍ[ℝ] => q.imK) hg'
  have hy0 : y = 0 := h2 y <| by
    rw [imPair_apply, coordPair_apply]
    exact Prod.ext (by simpa [toQuaternion_coords, coordOne_apply] using hI')
      (by simpa [toQuaternion_coords, coordTwo_apply] using hK')
  have g0 : g 0 = 0 := by simpa [hy] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hy0
  have g1 : g 1 = 0 := by simpa [hy] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hy0
  rw [hy0, map_zero, zero_add] at hg'
  have hJ' := congrArg (fun q : ℍ[ℝ] => q.imJ) hg'
  have hC : 0 < Real.cos (π / 2 * s) := (greatArc_pos hs).1
  simp [toQuaternion_coords, hC.ne', Real.pi_pos.ne'] at hJ'
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact hJ'

end FurtherProofs.SingularModel
