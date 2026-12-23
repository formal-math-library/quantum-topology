/-
One elliptic estimate for a sequence of connections which converges in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The elliptic estimate for convergent sequences of connections

The constant of the elliptic estimate for the deformation operator at a connection depends on a
bound of the connection.  If a sequence of bounded connections converges in `L⁴`, then the norm in
`L⁴` of forms of class `L²_1` is bounded by their image under the operators with one constant: the
limit is bounded up to a form which is small in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_four_le_of_tendsto`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norm of the bracket with a form which is the sum of one in `L⁴` and a bounded one. -/
theorem eLpNorm_formBracket_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → FormSpace} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) {R : ℝ≥0} (hR : ∀ x, ‖b x‖ₑ ≤ R) :
    eLpNorm (fun x => formBracket (a x) (c x)) 2 μ ≤
      32 * (eLpNorm (a - b) 4 μ * eLpNorm c 4 μ) + 32 * R * eLpNorm c 2 μ := by
  have hcont : Continuous fun p : FormSpace × FormSpace => formBracket p.1 p.2 :=
    (formBracket.continuous.comp continuous_fst).clm_apply continuous_snd
  have hfm : ∀ {a : X → FormSpace}, AEStronglyMeasurable a μ →
      AEStronglyMeasurable (fun x => formBracket (a x) (c x)) μ := fun ha => by
    have h1 := hcont.comp_aestronglyMeasurable (ha.prodMk hc)
    exact h1
  have h1 : (fun x => formBracket (a x) (c x)) =
      (fun x => formBracket ((a - b) x) (c x)) + fun x => formBracket (b x) (c x) := by
    funext x
    rw [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply, sub_add_cancel]
  rw [h1]
  refine (eLpNorm_add_le (hfm (ha.sub hb)) (hfm hb) one_le_two).trans
    (add_le_add (eLpNorm_formBracket_le (ha.sub hb) hc) ?_)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := c) (c := 32 * R)
    (ae_of_all _ fun x => (enorm_formBracket_le _ _).trans ?_) 2).trans_eq rfl
  push_cast
  rw [mul_assoc]
  gcongr
  exact hR x

/-- A small multiple of the left side can be absorbed. -/
theorem le_mul_add_of_absorb {x y d z : ℝ≥0∞} {K S θ : ℝ≥0} (hx : x ≠ ⊤) (h0 : x ≤ K * (z + y))
    (h1 : z ≤ d + (32 * (2 * θ * x) + 32 * S * y)) (hθ : K * (64 * θ) ≤ 1 / 2) :
    x ≤ (2 * K * (1 + 32 * S) : ℝ≥0) * (d + y) := by
  have h5 : x ≤ K * (1 + 32 * S) * (d + y) + x / 2 := by
    calc x ≤ K * (z + y) := h0
      _ ≤ K * ((d + (32 * (2 * θ * x) + 32 * S * y)) + y) := by gcongr
      _ = K * (d + (1 + 32 * S) * y) + (K * (64 * θ) : ℝ≥0) * x := by
          push_cast
          ring
      _ ≤ K * ((1 + 32 * S) * d + (1 + 32 * S) * y) + (1 / 2 : ℝ≥0) * x := by
          gcongr
          exact le_mul_of_one_le_left' le_self_add
      _ = _ := by
          rw [← mul_add, ← mul_assoc, ENNReal.div_eq_inv_mul]
          simp
  have h6 : x / 2 ≤ K * (1 + 32 * S) * (d + y) := by
    rw [← ENNReal.sub_half hx]
    exact tsub_le_iff_right.2 h5
  calc x = 2 * (x / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (K * (1 + 32 * S) * (d + y)) := by gcongr
    _ = _ := by
        push_cast
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {C : ℝ≥0}

/-- **The elliptic estimate for convergent sequences of connections.** -/
theorem exists_eLpNorm_four_le_of_tendsto (ht : IsTwist e q) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC : IsEmbedded he q C)
    {B : ℕ → Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, IsConnection I q (B i))
    (hm : ∀ i, MemLp (deformationPotential he (B i)) ∞ (frameVolume e)) {b : M → FormSpace}
    (hb : MemLp b 4 (frameVolume e))
    (hlim : Tendsto (fun i => eLpNorm (toForm (B i - B 0) - b) 4 (frameVolume e)) atTop (𝓝 0)) :
    ∃ K : ℝ≥0, ∀ᶠ i in atTop, ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      eLpNorm (fun x => (J.1.1 x).1) 4 (frameVolume e) ≤
        K * (‖deformationOperator ht (hB i) (hm i) J‖ₑ + ‖jetValue he FormSpace J.1‖ₑ) := by
  set μ := frameVolume e
  let D := fun i => deformationOperator ht (hB i) (hm i)
  -- the estimate at the first connection
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      eLpNorm (fun x => (J.1.1 x).1) 4 μ ≤ K * (‖D 0 J‖ₑ + ‖jetValue he FormSpace J.1‖ₑ) := by
    let B₀ := fieldMulL μ _ (hm 0)
    have h0 := diracConstant_pos deformationSymbol N
    let K₁ : ℝ≥0 := ⟨diracConstant deformationSymbol N * (1 + ‖B₀‖), by positivity⟩
    refine ⟨C * K₁, fun J => (hC J).trans ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have h1 : (D 0 J).1 = diracOperator he deformationSymbol 0 J.1 +
        B₀ (jetValue he FormSpace J.1) :=
      coe_twistedOperator ht ht.isTwistedSymbol_deformationSymbol J
    have h2 : ‖J‖ ≤ K₁ * (‖D 0 J‖ + ‖jetValue he FormSpace J.1‖) := by
      rw [norm_eq_norm_coe (D 0 J), h1, ← diracOperator_eq_add]
      exact norm_le_diracOperator hτ isDiracSymbol_deformationSymbol hN B₀ J.1
    simp only [← coe_nnnorm] at h2
    simp only [enorm_eq_nnnorm]
    exact_mod_cast h2
  -- the limit is bounded up to a small form
  have hθ : 0 < 1 / (128 * (K + 1)) := by positivity
  set θ : ℝ≥0 := 1 / (128 * (K + 1)) with hθdef
  obtain ⟨g, hg, -⟩ := hb.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.coe_ne_zero.2 hθ.ne')
  obtain ⟨R, hR⟩ := g.exists_forall_norm_le
  refine ⟨2 * K * (1 + 32 * R.toNNReal), ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hθ))] with i hi J
  let v : M → FormSpace := fun x => (J.1.1 x).1
  let β := toForm (B i - B 0)
  have hvm : AEStronglyMeasurable v μ := (Lp.aestronglyMeasurable J.1.1).fst
  have hβm : AEStronglyMeasurable β μ := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    ((hB i).sub (hB 0) j).1.continuous)).aestronglyMeasurable
  have hx : eLpNorm v 4 μ ≠ ⊤ := ((hC J).trans_lt (by finiteness)).ne
  have hy : ‖jetValue he FormSpace J.1‖ₑ = eLpNorm v 2 μ :=
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (coeFn_jetValue he J.1))
  -- the operators at the two connections
  have h1 : ‖D 0 J‖ₑ ≤ ‖D i J‖ₑ + eLpNorm (fun x => formBracket (β x) (v x)) 2 μ := by
    have h2 : ((D 0 J).1 : M → FormSpace) =ᵐ[μ]
        ((D i J).1 : M → FormSpace) - fun x => formBracket (β x) (v x) := by
      filter_upwards [coeFn_deformationOperator ht (hB 0) (hm 0) J,
        coeFn_deformationOperator ht (hB i) (hm i) J] with x h3 h4
      have h5 : (WithLp.toLp 2 fun j => B i j x : FormSpace) =
          (WithLp.toLp 2 fun j => B 0 j x) + β x := by
        ext j : 1
        exact (add_sub_cancel (B 0 j x) (B i j x)).symm
      have h6 : deformationPotential he (B i) x =
          deformationPotential he (B 0) x + formBracket (β x) := by
        rw [deformationPotential_eq he (B i), deformationPotential_eq he (B 0), h5, map_add,
          ← add_assoc]
      refine (h3.trans ?_).trans (congrArg (· - formBracket (β x) (v x)) h4).symm
      rw [h6, add_apply, ← add_assoc, add_sub_cancel_right]
    refine (Lp.enorm_def (D 0 J).1).trans_le ((eLpNorm_congr_ae h2).trans_le
      ((eLpNorm_sub_le (Lp.aestronglyMeasurable _) ?_ one_le_two).trans_eq ?_))
    · have hcont : Continuous fun p : FormSpace × FormSpace => formBracket p.1 p.2 :=
        (formBracket.continuous.comp continuous_fst).clm_apply continuous_snd
      have h3 := hcont.comp_aestronglyMeasurable (hβm.prodMk hvm)
      exact h3
    · exact congrArg (· + _) (Lp.enorm_def (D i J).1).symm
  have h2 : eLpNorm (β - ⇑g) 4 μ ≤ 2 * θ := by
    have h3 := eLpNorm_add_le (p := 4) (hβm.sub hb.1) (hb.1.sub g.aestronglyMeasurable)
      (by norm_num)
    rw [sub_add_sub_cancel] at h3
    exact h3.trans ((add_le_add hi.le hg.le).trans_eq (two_mul _).symm)
  have h3 := eLpNorm_formBracket_le_add (R := R.toNNReal) hβm g.aestronglyMeasurable hvm fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hR x)
  have h4 : K * (64 * θ) ≤ 1 / 2 := by
    rw [hθdef, ← mul_assoc, mul_one_div, div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
    push_cast
    linarith
  refine le_mul_add_of_absorb hx (hK J) (h1.trans (add_le_add le_rfl (h3.trans ?_))) h4
  rw [← hy]
  gcongr

end FurtherProofs.PropertyP
