/-
The flow of a right multiplication on spinors is minus its degree.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.LeftFlowDegree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Summand
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# The flow of a right multiplication on spinors

Spinors on a framed three-manifold are functions with values in the quaternions, and Clifford
multiplication is left multiplication by the imaginary units.  So right multiplication by a
function `h` with values in the unit quaternions commutes with it.  Four copies of the spinors make
up the functions and one-forms with values in the quaternions, and there `h` acts as left
multiplication by its conjugate.  So the spectral flow from the operator to its transform by `h` is
minus the degree of `h`.

## Main definitions

* `FurtherProofs.MonopoleKnot.sliceClifford`: Clifford multiplication on spinors.

## Main results

* `FurtherProofs.MonopoleKnot.gaugeFlow_rightMul`: the flow.
-/

open Set MeasureTheory Manifold ContinuousLinearMap
open scoped Manifold ContDiff ENNReal RealInnerProductSpace Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open FarTopology.InstantonClosed InstantonFloer.Closed
open SeibergWitten (imQ imQ_re imQ_imI imQ_imJ imQ_imK)

/-- Clifford multiplication by the fields of the frame on spinors: left multiplication by the
imaginary units. -/
def sliceClifford (a : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single a 1))

/-- The value of Clifford multiplication. -/
theorem sliceClifford_apply (a : Fin 3) (ψ : ℍ[ℝ]) :
    sliceClifford a ψ = imQ (Pi.single a 1) * ψ :=
  rfl

/-- Clifford multiplication is a Clifford system. -/
theorem isCliffordSystem_sliceClifford : IsCliffordSystem sliceClifford := by
  refine ⟨fun a p q => ?_, fun a b p => ?_⟩
  · simp only [sliceClifford_apply, Quaternion.inner_def]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · simp only [sliceClifford_apply, ← mul_assoc, ← add_mul]
    fin_cases a <;> fin_cases b <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- Two spinors. -/
abbrev SpinorPair : Type := WithLp 2 (ℍ[ℝ] × ℍ[ℝ])

/-- Clifford multiplication on two spinors. -/
def doubleClifford (a : Fin 3) : SpinorPair →L[ℝ] SpinorPair :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    (sliceClifford a).prodMap (sliceClifford a) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])

/-- Clifford multiplication on two spinors is a Clifford system. -/
theorem isCliffordSystem_doubleClifford : IsCliffordSystem doubleClifford := by
  have h := isCliffordSystem_sliceClifford
  refine ⟨fun a p q => ?_, fun a b p => ?_⟩
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, neg_add]
    exact congrArg₂ (· + ·) (h.skew a _ _) (h.skew a _ _)
  · exact (WithLp.ofLp_injective 2) (Prod.ext (h.clifford a b _) (h.clifford a b _))

/-- The unit quaternions `1, i, j, k`. -/
def unitBasis : Fin 4 → ℍ[ℝ] := ![1, imQ (Pi.single 0 1), imQ (Pi.single 1 1), imQ (Pi.single 2 1)]

/-- The map `w ↦ (q₀* w + q₁* w i + q₂* w j + q₃* w k) / 2` of four spinors. -/
def fourPart (q : WithLp 2 (SpinorPair × SpinorPair)) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun w := (1 / 2 : ℝ) • (star q.ofLp.1.ofLp.1 * w * unitBasis 0 +
    star q.ofLp.1.ofLp.2 * w * unitBasis 1 + star q.ofLp.2.ofLp.1 * w * unitBasis 2 +
      star q.ofLp.2.ofLp.2 * w * unitBasis 3)
  map_add' v w := by
    simp only [mul_add, add_mul, smul_add]
    abel
  map_smul' c w := by
    simp [smul_comm c, ← smul_add]

/-- The functions and one-forms with values in the quaternions which four spinors make up. -/
def fourMap : WithLp 2 (SpinorPair × SpinorPair) →ₗ[ℝ] PairSpace where
  toFun q := WithLp.toLp 2 fun k => fourPart q (unitBasis k)
  map_add' p q := by
    ext k : 1
    simp [fourPart, add_mul, ← smul_add]
    abel
  map_smul' c q := by
    ext k : 1
    simp [fourPart, smul_comm c, ← smul_add]

/-- Four spinors have the norm of the functions and one-forms which they make up. -/
theorem norm_fourMap (q : WithLp 2 (SpinorPair × SpinorPair)) : ‖fourMap q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def']
  obtain ⟨⟨a, b⟩, c, d⟩ := q
  simp [fourMap, fourPart, unitBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- Clifford multiplication on four spinors. -/
theorem fourPart_doubleClifford (a : Fin 3) (p q : SpinorPair) (w : ℍ[ℝ]) :
    fourPart (WithLp.toLp 2 (doubleClifford a p, doubleClifford a q)) w =
      fourPart (WithLp.toLp 2 (p, q)) (-(imQ (Pi.single a 1) * w)) := by
  have hs : ∀ ψ : ℍ[ℝ], star (imQ (Pi.single a 1) * ψ) * w = star ψ * -(imQ (Pi.single a 1) * w) :=
    fun ψ => by
      have h : star (imQ (Pi.single a 1)) = -imQ (Pi.single a 1) := by
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [star_mul, h, mul_neg, mul_neg, neg_mul, mul_assoc]
  show (1 / 2 : ℝ) • (star (imQ (Pi.single a 1) * p.ofLp.1) * w * unitBasis 0 +
    star (imQ (Pi.single a 1) * p.ofLp.2) * w * unitBasis 1 +
    star (imQ (Pi.single a 1) * q.ofLp.1) * w * unitBasis 2 +
      star (imQ (Pi.single a 1) * q.ofLp.2) * w * unitBasis 3) = _
  rw [hs, hs, hs, hs]
  rfl

/-- The symbol on the unit quaternions. -/
theorem hessianSymbol_unitBasis (a : Fin 3) (k : Fin 4) :
    (hessianSymbol a (WithLp.toLp 2 unitBasis)) k = -(imQ (Pi.single a 1) * unitBasis k) := by
  fin_cases a <;> fin_cases k <;> ext <;>
    simp [hessianSymbol, unitBasis, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- Clifford multiplication on four spinors is the symbol on functions and one-forms. -/
theorem hessianSymbol_fourMap (a : Fin 3) (p q : SpinorPair) :
    hessianSymbol a (fourMap (WithLp.toLp 2 (p, q))) =
      fourMap (WithLp.toLp 2 (doubleClifford a p, doubleClifford a q)) := by
  have h := componentMap_hessianSymbol
    (fourPart (WithLp.toLp 2 (p, q))).toContinuousLinearMap a (WithLp.toLp 2 unitBasis)
  refine h.symm.trans ?_
  ext k : 1
  refine (congrArg (fourPart (WithLp.toLp 2 (p, q))) (hessianSymbol_unitBasis a k)).trans ?_
  exact (fourPart_doubleClifford a p q _).symm

/-- Left multiplication of functions and one-forms is right multiplication of spinors. -/
theorem componentMap_fourMap (g : ℍ[ℝ]) (a b c d : ℍ[ℝ]) :
    componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star g))
        (fourMap (WithLp.toLp 2 (WithLp.toLp 2 (a, b), WithLp.toLp 2 (c, d)))) =
      fourMap (WithLp.toLp 2 (WithLp.toLp 2 (a * g, b * g), WithLp.toLp 2 (c * g, d * g))) := by
  ext k : 1
  show star g * ((1 / 2 : ℝ) • (star a * unitBasis k * unitBasis 0 +
    star b * unitBasis k * unitBasis 1 + star c * unitBasis k * unitBasis 2 +
      star d * unitBasis k * unitBasis 3)) =
    (1 / 2 : ℝ) • (star (a * g) * unitBasis k * unitBasis 0 +
      star (b * g) * unitBasis k * unitBasis 1 + star (c * g) * unitBasis k * unitBasis 2 +
        star (d * g) * unitBasis k * unitBasis 3)
  simp only [mul_smul_comm, mul_add, star_mul, mul_assoc]

/-- The functions and one-forms with values in the quaternions as four spinors. -/
def fourEquiv : WithLp 2 (SpinorPair × SpinorPair) ≃ₗᵢ[ℝ] PairSpace :=
  LinearIsometry.toLinearIsometryEquiv ⟨fourMap, norm_fourMap⟩ (by
    have h4 : Module.finrank ℝ ℍ[ℝ] = 4 := Quaternion.finrank_eq_four
    rw [(WithLp.linearEquiv 2 ℝ (SpinorPair × SpinorPair)).finrank_eq, Module.finrank_prod,
      (WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℍ[ℝ])).finrank_eq, Module.finrank_prod, h4,
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℍ[ℝ])).finrank_eq, Module.finrank_pi_fintype]
    simp [h4])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Right multiplication by a function with values in the unit quaternions commutes with Clifford
multiplication. -/
theorem isGaugeField_rightMul {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) :
    IsGaugeField (I := 𝓡 3) sliceClifford (fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (h x))
      (fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (star (h x))) := by
  refine ⟨(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hh.1,
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp (star_mem_gaugeGroup hh).1,
    fun x q => by simp [hh.2 x], fun x q => ?_, fun x a q => ?_⟩
  · have h1 := mul_star_of_mem_gaugeGroup (star_mem_gaugeGroup hh) x
    rw [star_star] at h1
    show q * star (h x) * h x = q
    rw [mul_assoc, h1, mul_one]
  · exact (mul_assoc _ _ _)

/-- Right multiplication on two spinors commutes with Clifford multiplication. -/
theorem isGaugeField_pair_rightMul {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) :
    ∃ G G' : M → SpinorPair →L[ℝ] SpinorPair, IsGaugeField (I := 𝓡 3) doubleClifford G G' ∧
      ∀ x v w, G x (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (v * h x, w * h x) := by
  have h₁ := isGaugeField_rightMul hh
  let W := LinearIsometryEquiv.refl ℝ SpinorPair
  let W' := LinearIsometryEquiv.withLpProdComm 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have i₁ := isGaugeField_onLeft (W := W) (σ := doubleClifford) (σ₂ := sliceClifford)
    (fun a v w => rfl) h₁
  have i₂ := isGaugeField_onLeft (W := W') (σ := doubleClifford) (σ₂ := sliceClifford)
    (fun a v w => rfl) h₁
  refine ⟨_, _, i₁.comp i₂, fun x v w => ?_⟩
  have e₂ : onLeft W' ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (h x)) (WithLp.toLp 2 (v, w)) =
      WithLp.toLp 2 (v, w * h x) := onLeft_apply W' _ w v
  have e₁ : onLeft W ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (h x)) (WithLp.toLp 2 (v, w * h x)) =
      WithLp.toLp 2 (v * h x, w * h x) := onLeft_apply W _ v _
  rw [ContinuousLinearMap.comp_apply, e₂, e₁]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The flow of a right multiplication on spinors** is minus the degree. -/
theorem gaugeFlow_rightMul (e : OrientedFrame o) {h : M → ℍ[ℝ]} (hh : h ∈ gaugeGroup M) :
    (gaugeFlow e.isFrame isFrameChange_one (isGaugeField_rightMul hh) : ℝ) = -gaugeDegree e h := by
  have hc := isCliffordSystem_sliceClifford
  have hp := isCliffordSystem_doubleClifford
  obtain ⟨G, G', hG, hGh⟩ := isGaugeField_pair_rightMul hh
  have h1 := gaugeFlow_pair (W := .refl ℝ SpinorPair) (fun a v w => rfl) e.isFrame hc hc hp
    isFrameChange_one (isGaugeField_rightMul hh) (isGaugeField_rightMul hh) hG hGh
  have h2 := gaugeFlow_pair (W := fourEquiv) hessianSymbol_fourMap e.isFrame hp hp
    isCliffordSystem_hessianSymbol isFrameChange_one hG hG
    (isGaugeField_leftMul (star_mem_gaugeGroup hh)) fun x p q => ?_
  · have h3 := leftFlow_star e isFrameChange_one hh
    have h4 := leftFlow_eq_mul_gaugeDegree e hh
    rw [leftFlow, h2, h1] at h3
    have h5 : (4 : ℝ) * (gaugeFlow e.isFrame isFrameChange_one (isGaugeField_rightMul hh) : ℝ) =
        -(leftFlow e isFrameChange_one hh : ℝ) := by
      exact_mod_cast (by linarith : (4 : ℤ) * gaugeFlow e.isFrame isFrameChange_one
        (isGaugeField_rightMul hh) = -leftFlow e isFrameChange_one hh)
    linarith
  · obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    rw [hGh, hGh]
    exact componentMap_fourMap (h x) a b c d

end FurtherProofs.MonopoleKnot

end
