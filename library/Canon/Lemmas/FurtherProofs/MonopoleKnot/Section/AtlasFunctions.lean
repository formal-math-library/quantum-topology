/-
Equivariant functions of the pairs on a slice from a phase atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseInvariants
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.EquivariantDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.EquivariantOperations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth

/-!
# Equivariant functions from a phase atlas

The integrals of the spinors of a phase atlas are equivariant functions of the pairs, and the factor
between them and the sections of the line bundle of a basepoint comes from the phases at this point.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isEquivariantFunction_spinors`: the functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isBasepointFactor_inv_factor`: the factor.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_deriv_ne_zero`: invariant functions tell
  directions apart.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The Hermitian product is complex linear in the first entry. -/
theorem spinorInner_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z : ℂ)
    (φ ψ : ℍ[ℝ]) : spinorInner n (spinorSMul n z φ) ψ = z * spinorInner n φ ψ := by
  refine Complex.ext ?_ ?_ <;>
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · ring
  · linear_combination z.im * (φ.re * ψ.re + φ.imI * ψ.imI + φ.imJ * ψ.imJ + φ.imK * ψ.imK) * hn

namespace SliceDatum

variable {D : SliceDatum} (P : PhaseAtlas D.frame)

/-- The integrals of the spinors are of class `C²` in the norm of `L²`. -/
private theorem exists_contDiff_spinor (k : Fin P.card) {U : D.Slice → ℍ[ℝ]} (hU : Continuous U) :
    ∃ c : Lp SlicePair 2 D.metric.volume → ℝ, ContDiff ℝ 2 c ∧ ∀ x, IsSmoothField x →
      ∀ w : Lp SlicePair 2 D.metric.volume, w =ᵐ[D.metric.volume] D.toSection (0, x) →
        P.spinor D.isLocalFrameOn D.field k U x = c w := by
  have hn := (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero).continuous
  have hζ := (P.contMDiff_weight k).continuous
  have hV : Continuous fun y => P.weight k y • U y * imQ (direction D.isLocalFrameOn D.field y) :=
    (hζ.smul hU).mul (imQCLM.continuous.comp hn)
  obtain ⟨F, hF, h⟩ := exists_contDiff_affine (P.isSmoothing_phase k)
    (isBoundedSmooth_cos (1 / 2) 0) (U := fun _ : Unit => fun y => P.weight k y • U y)
      (β := fun _ _ => 0) ((hζ.smul hU).comp continuous_snd) continuous_const
  obtain ⟨F', hF', h'⟩ := exists_contDiff_affine (P.isSmoothing_phase k)
    (isBoundedSmooth_cos (1 / 2) (-(Real.pi / 2))) (U := fun _ : Unit => fun y =>
      P.weight k y • U y * imQ (direction D.isLocalFrameOn D.field y)) (β := fun _ _ => 0)
        (hV.comp continuous_snd) continuous_const
  let E : C(Unit, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ()
  refine ⟨fun w => F w () + F' w (), (E.contDiff.comp hF).add (E.contDiff.comp hF'),
    fun x hx w hw => ?_⟩
  have hA := ((P.isSmoothing_phase k).contMDiff D.isLocalFrameOn hx.1).continuous
  have hi {a : ℝ} {V : D.Slice → ℍ[ℝ]} (hV : Continuous V) : Integrable (fun y =>
      Real.cos (1 / 2 * P.phase k x.1 y + a) * (⟪V y, x.2 y⟫ + 0)) (frameVolume D.frame) :=
    integrable_frameVolume D.isLocalFrameOn ((Real.continuous_cos.comp ((continuous_const.mul
      hA).add continuous_const)).mul ((hV.inner hx.2.continuous).add continuous_const))
  refine Eq.trans ?_ (congrArg₂ (· + ·) (h x hx w hw ()) (h' x hx w hw ()))
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    (integral_add (hi (hζ.smul hU)) (hi hV))
  simp only [add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, one_div_mul_eq_div,
    PhaseAtlas.factor, inner_spinorSMul_exp, smul_mul_assoc, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The integrals of the spinors are smooth along smooth families. -/
private theorem contDiff_spinor (k : Fin P.card) {U : D.Slice → ℍ[ℝ]} (hU : Continuous U) {n : ℕ}
    {z : (Fin n → ℝ) → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
    ContDiff ℝ ∞ fun t => P.spinor D.isLocalFrameOn D.field k U (z t) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have : IsFiniteMeasure (frameVolume D.frame) := isFiniteMeasure_frameVolume D.isLocalFrameOn
  let v : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  let f (t : Fin n → ℝ) (y : D.Slice) : ℍ[ℝ] := P.weight k y •
    spinorSMul (direction D.isLocalFrameOn D.field y) (P.factor k (z t).1 y) ((z t).2 y)
  have hf : IsSmoothFunctionFamily f := (isSmoothFunctionFamily_const (P.contMDiff_weight k)).smul
    (P.isSmoothFunctionFamily_spinorSMul D.isLocalFrameOn hn k (a := fun t => (z t).1) hz.1
      (Φ := fun t => (z t).2) hz.2)
  have h1 (j : Fin 4) : ContDiff ℝ ∞ fun t => ∫ y, ⟪v j, U y⟫ • ⟪v j, f t y⟫ ∂frameVolume D.frame :=
    contDiffOn_univ.1 (ParametricManifoldIntegral.contDiffOn_integral isOpen_univ
      (continuous_const.inner hU) (hf.clm_comp (innerSL ℝ (v j))).contMDiffOn)
  have h2 (t : Fin n → ℝ) : P.spinor D.isLocalFrameOn D.field k U (z t) =
      ∑ j, ∫ y, ⟪v j, U y⟫ • ⟪v j, f t y⟫ ∂frameVolume D.frame := by
    have h3 := (hf.contMDiff t).continuous
    rw [← integral_finsetSum _ fun j _ => integrable_frameVolume D.isLocalFrameOn (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y => (real_inner_smul_right _ _ _).symm.trans ?_)
    simp [f, v, Quaternion.inner_def, Fin.sum_univ_four]
    ring
  simp only [h2]
  exact ContDiff.sum fun j _ => h1 j

/-- **The integrals of the spinors are equivariant functions.** -/
theorem isEquivariantFunction_spinors (U : C(D.Slice, Fin P.card → ℍ[ℝ])) :
    D.IsEquivariantFunction P.character (P.spinors D.isLocalFrameOn D.field U) where
  apply_gaugeField hx hg :=
    P.spinors_gaugeField ⟨D.contMDiff_field, D.field_ne_zero⟩ U.continuous hx hg
  exists_contDiff := by
    have hU (k : Fin P.card) : Continuous fun y => U y k := by fun_prop
    choose c hc h using fun k => exists_contDiff_spinor P k (hU k)
    choose c' hc' h' using fun k => exists_contDiff_spinor P k
      (PhaseAtlas.continuous_spinorSMul (he := D.isLocalFrameOn)
        ⟨D.contMDiff_field, D.field_ne_zero⟩ (hU k) Complex.I)
    refine ⟨fun w => ⟨∑ k, c k w, ∑ k, c' k w⟩, Complex.equivRealProdCLM.symm.contDiff.comp
      ((ContDiff.sum fun k _ => hc k).prodMk (ContDiff.sum fun k _ => hc' k)), fun x hx w hw => ?_⟩
    simp only [PhaseAtlas.spinors, h _ x hx w hw, h' _ x hx w hw]
  contDiff hz := by
    have hU (k : Fin P.card) : Continuous fun y => U y k := by fun_prop
    have h := (ContDiff.sum (s := Finset.univ) fun k _ => contDiff_spinor P k (hU k) hz).prodMk
      (ContDiff.sum (s := Finset.univ) fun k _ => contDiff_spinor P k
        (PhaseAtlas.continuous_spinorSMul (he := D.isLocalFrameOn) ⟨D.contMDiff_field,
          D.field_ne_zero⟩ (hU k) Complex.I) hz)
    exact Complex.equivRealProdCLM.symm.contDiff.comp h

/-- The integrals of the forms and of the quotients of the factors are invariant functions. -/
theorem isEquivariantFunction_total {v : D.Slice → P.Test}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) : D.IsEquivariantFunction (fun _ => 1)
      fun x => (P.total D.isLocalFrameOn D.field v 0 x : ℂ) where
  apply_gaugeField hx hg := by
    rw [P.total_gaugeField D.isLocalFrameOn ⟨D.contMDiff_field, D.field_ne_zero⟩ hg
      (P.hasConstant_character hg) v 0 hx, zero_mul, one_mul]
  exists_contDiff := by
    obtain ⟨G, hG⟩ := P.exists_isPhaseFunction D.isLocalFrameOn (L := ℝ)
      ⟨D.contMDiff_field, D.field_ne_zero⟩ (isSmoothFunctionFamily_const hv)
      (contDiff_const (c := (0 : ℂ)))
    obtain ⟨F, hF, h⟩ := hG.exists_contDiff {0}
    let E : C(({0} : Set ℝ), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨0, rfl⟩
    exact ⟨_, Complex.ofRealCLM.contDiff.comp (E.contDiff.comp hF), fun x hx w hw =>
      congrArg Complex.ofReal (h x hx w hw ⟨0, rfl⟩)⟩
  contDiff hz := Complex.ofRealCLM.contDiff.comp (P.contDiff_total D.isLocalFrameOn
    ⟨D.contMDiff_field, D.field_ne_zero⟩ (isSmoothFunctionFamily_const hv) contDiff_const hz)

/-- **The inverse of the factor of a set** of the atlas is one between the character of the spinors
and the values at the points of the set. -/
theorem isBasepointFactor_inv_factor {k : Fin P.card} {p : D.Slice} (hk : P.weight k p ≠ 0) :
    D.IsBasepointFactor p P.character fun x => (P.factor k x.1 p)⁻¹ := by
  refine ⟨fun x => ?_, fun {x g} hx hg => ?_, fun {n z} hz => ?_⟩
  · rw [norm_inv, PhaseAtlas.factor, Complex.norm_exp_ofReal_mul_I, inv_one]
  · set b : D.Slice → Fin 3 → ℝ := fun y i => ((g y)⁻¹ * frameDeriv D.frame i g y).im
    have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_pi_space.2 fun i =>
      Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
        (inv_mem_gaugeGroup hg).1 (contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn D.isLocalFrameOn i) hg.1))
    have h1 : P.phase k (gaugeField D.isLocalFrameOn D.field g x).1 p =
        P.phase k x.1 p + -2 * P.phase k b p := by
      rw [← congrFun ((P.isSmoothing_phase k).map_add_smul D.isLocalFrameOn hx.1 hb (-2)) p]
      refine congrArg (P.phase k · p) (funext fun y => funext fun i => ?_)
      simp only [gaugeField, Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      ring
    have h2 : g p = P.character g * Complex.exp (P.phase k b p * Complex.I) :=
      P.hasConstant_character hg k p hk
    rw [h2, mul_comm _ (P.character g), mul_assoc, PhaseAtlas.factor, PhaseAtlas.factor, h1,
      ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  · have h1 : ContDiff ℝ ∞ fun t => P.phase k (z t).1 p :=
      (((P.isSmoothing_phase k).isSmoothFunctionFamily D.isLocalFrameOn (u := fun t => (z t).1)
        hz.1).comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    simp only [PhaseAtlas.factor, ← Complex.exp_neg]
    exact (((Complex.ofRealCLM.contDiff.comp (h1.div_const 2)).mul contDiff_const).neg).cexp

/-- The factor between the character of the spinors and the values at a point. -/
theorem exists_isBasepointFactor (p : D.Slice) : ∃ τ, D.IsBasepointFactor p P.character τ :=
  (P.exists_weight_ne_zero p).imp' _ fun _ hk => isBasepointFactor_inv_factor P hk

/-- **Invariant functions tell directions apart** from those of the gauge orbit. -/
theorem exists_deriv_ne_zero {x h : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (h0 : x.2 ≠ 0) (hn : ∀ f : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
      h ≠ orbitDirection D.isLocalFrameOn D.field x f) :
    ∃ F, D.IsEquivariantFunction (fun _ => 1) F ∧ deriv (fun r : ℝ => F (x + r • h)) 0 ≠ 0 := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, D.field x⟩ : TangentBundle (𝓡 3) D.Slice)) ∧ ∀ x, D.field x ≠ 0 :=
    ⟨D.contMDiff_field, D.field_ne_zero⟩
  obtain ⟨P⟩ := nonempty_phaseAtlas D.isLocalFrameOn
  obtain ⟨V⟩ := nonempty_denseCurve D.Slice P.Test
  by_contra! hF
  have hl := isSmoothFamily_add_smul hx hh
  have hV (n : ℕ) : Continuous fun y => (V.seq n y).2.1 := by
    have := (V.contMDiff_seq n).continuous
    fun_prop
  let N (n : ℕ) : MonopoleFloer.Field D.Slice → ℂ :=
    P.spinors D.isLocalFrameOn D.field fun y => (V.seq n y).2.1
  have hN (n : ℕ) : D.IsEquivariantFunction P.character (N n) :=
    isEquivariantFunction_spinors P ⟨_, hV n⟩
  have hd {χ : (D.Slice → ℂ) → ℂ} {F} (hF : D.IsEquivariantFunction χ F) :
      HasDerivAt (fun r : ℝ => F (x + r • h)) (deriv (fun r : ℝ => F (x + r • h)) 0) 0 :=
    (hasDerivAt_comp_of_contDiff hF.contDiff hl).differentiableAt.hasDerivAt
  have hx0 : x + (0 : ℝ) • h = x := by rw [zero_smul, add_zero]
  obtain ⟨m, hm⟩ := P.exists_spinors_ne_zero (he := D.isLocalFrameOn) hu V hx h0
  let d (n : ℕ) : ℂ := deriv (fun r : ℝ => N n (x + r • h)) 0
  have h1 (n : ℕ) : d n * conj (N m x) + N n x * conj (d m) = 0 := by
    have h2 := ((hN n).mul (hN m).star).congr (χ' := fun _ => 1) fun g hg => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, P.norm_character hg]
      simp
    have h3 := ((hd (hN n)).mul (hd (hN m)).star).deriv
    rw [hx0] at h3
    exact h3.symm.trans (hF _ h2)
  -- the values turn with the same speed
  have hm' : conj (N m x) ≠ 0 := (map_ne_zero _).2 hm
  let b : ℝ := (d m / N m x).im
  have h2 : d m = b * Complex.I * N m x := by
    have h3 : d m = d m / N m x * N m x := (div_mul_cancel₀ _ hm).symm
    have h4 := h1 m
    rw [h3, map_mul] at h4
    have h5 : d m / N m x + conj (d m / N m x) = 0 :=
      mul_right_cancel₀ (mul_ne_zero hm hm') (by linear_combination h4)
    rw [Complex.add_conj] at h5
    have h6 : (d m / N m x).re = 0 := by simpa using h5
    rw [h3]
    exact congrArg (· * N m x) (Complex.ext (by simp [h6]) (by simp [b]))
  have h3 (n : ℕ) : d n = b * Complex.I * N n x := by
    have h4 := h1 n
    rw [h2] at h4
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at h4
    refine mul_right_cancel₀ hm' ?_
    linear_combination h4
  refine (P.exists_eq_orbitDirection_of_seq D.isLocalFrameOn hu V hx hh b fun n => ?_).1.elim
    fun f hf => hn f hf.1 hf.2
  have h4 (r : ℝ) := P.total_eq (he := D.isLocalFrameOn) hu (V.contMDiff_seq n).continuous
    (Complex.exp ((b * r : ℝ) * Complex.I)) (isSmoothField_add_smul hx hh r)
  simp only [h4]
  have hI := isEquivariantFunction_total P (V.contMDiff_seq n)
  have h5 := hd hI
  rw [hF _ hI] at h5
  have h6 := (((hasDerivAt_id (0 : ℝ)).const_mul b).ofReal_comp.mul_const Complex.I).cexp.star.mul
    (hd (hN n))
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h5.add h6)).congr_of_eventuallyEq
    (.of_forall fun r => ?_)).deriv.trans ?_
  · simp [N]
  · change (_ + (_ + _ * d n) : ℂ).re = 0
    rw [h3, hx0]
    simp

end SliceDatum

end FurtherProofs.MonopoleKnot
