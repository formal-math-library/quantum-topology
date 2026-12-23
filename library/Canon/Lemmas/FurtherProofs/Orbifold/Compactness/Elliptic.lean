/-
One elliptic estimate for a sequence of connections which converges in `L⁴`, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SliceSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Elliptic

/-!
# The elliptic estimate for convergent sequences of connections over orbifolds

The constant of the elliptic estimate for the deformation operator at a connection depends on a
bound of the connection.  If a sequence of bounded connections converges in `L⁴`, then weak
solutions of the deformation equations are bounded in `L⁴` with one constant: the limit is bounded
up to a form which is small in `L⁴`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_eLpNorm_four_le_of_tendsto`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot (convergesInMean_top_bilin toForm valueSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The elliptic estimate for convergent sequences of connections.** -/
theorem exists_eLpNorm_four_le_of_tendsto [T2Space M] [I.Boundaryless] {τ : M → ℝ}
    (hτ : T.IsExhaustion τ)
    {N C : ℝ≥0}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hC : F.imaginaryForms.IsEmbedded C)
    {B : ℕ → M → FormSpace} (hB : ∀ i, F.IsConnection (B i) ∧ ∃ R : ℝ, ∀ x, ‖B i x‖ ≤ R)
    {b : M → FormSpace} (hb : MemLp b 4 T.volume)
    (hlim : Tendsto (fun i => eLpNorm (B i - B 0 - b) 4 T.volume) atTop (𝓝 0)) :
    ∃ K : ℝ≥0, ∀ᶠ i in atTop, ∀ a g, MemLp a 2 T.volume → (∀ x i, (a x i).re = 0) →
      MemLp g 2 T.volume → F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) a
        (fun x => g x - formBracket (B i x) (a x)) →
          eLpNorm a 4 T.volume ≤ K * (eLpNorm g 2 T.volume + eLpNorm a 2 T.volume) := by
  set K : ℝ≥0 := C * (1 + 16 * N)
  have hm (i : ℕ) : AEStronglyMeasurable (B i) T.volume :=
    (hB i).1.1.stronglyMeasurable.aestronglyMeasurable
  -- the limit is bounded up to a small form
  obtain ⟨θ, hθ, hθK⟩ : ∃ θ : ℝ≥0, 0 < θ ∧ K * (64 * θ) ≤ 1 / 2 := by
    refine ⟨1 / (128 * (K + 1)), by positivity, ?_⟩
    rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
    push_cast
    linarith
  obtain ⟨s, hs, -⟩ := hb.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.coe_ne_zero.2 hθ.ne')
  obtain ⟨R, hR⟩ := s.exists_forall_norm_le
  obtain ⟨R₀, hR₀⟩ := (hB 0).2
  refine ⟨2 * K * (1 + 32 * (R₀ + R).toNNReal), ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hθ))] with i hi a g ha ha0 hg hw
  have hr : MemLp (fun x => g x - formBracket (B i x) (a x)) 2 T.volume := by
    obtain ⟨R, hR⟩ := (hB i).2
    exact hg.sub (convergesInMean_top_bilin formBracket
      (memLp_top_of_bound (hm i) R (ae_of_all _ hR)) (.const ha)).2.1
  obtain ⟨J, hJ, -, hJ1⟩ := exists_jet_of_isWeakSolution hτ hN isConnection_zero (R := 0) (by simp)
    ha ha0 hr (by simpa using hw)
  have h4 : eLpNorm a 4 T.volume ≤ C * ‖J‖ₑ := by
    rw [← eLpNorm_congr_ae hJ]
    exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map _)).trans_le (hC J)
  have hx : eLpNorm a 4 T.volume ≠ ⊤ :=
    (h4.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)).ne
  have h1 : eLpNorm a 4 T.volume ≤ K *
      (eLpNorm (fun x => g x - formBracket (B i x) (a x)) 2 T.volume + eLpNorm a 2 T.volume) := by
    refine (h4.trans (mul_le_mul' le_rfl hJ1)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, mul_add ((1 + 16 * N : ℝ≥0) : ℝ≥0∞)]
    refine mul_le_mul' le_rfl (add_le_add (le_mul_of_one_le_left' ?_) (by simp))
    exact_mod_cast le_self_add
  refine le_mul_add_of_absorb hx h1 ?_ hθK
  have h2 : eLpNorm (B i - (B 0 + ⇑s)) 4 T.volume ≤ 2 * θ := by
    have h3 := eLpNorm_add_le (p := 4) (((hm i).sub (hm 0)).sub hb.1)
      (hb.1.sub s.aestronglyMeasurable) (by norm_num)
    rw [sub_add_sub_cancel, sub_sub] at h3
    exact h3.trans ((add_le_add hi.le hs.le).trans_eq (two_mul _).symm)
  have h3 := eLpNorm_formBracket_le_add (R := (R₀ + R).toNNReal) (hm i)
    ((hm 0).add s.aestronglyMeasurable) ha.1 fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_add_le_of_le (hR₀ x) (hR x))
  refine (eLpNorm_sub_le hg.1 (hg.1.sub hr.1 |>.congr (ae_of_all _ fun x => ?_))
    one_le_two).trans (add_le_add le_rfl (h3.trans ?_))
  · exact sub_sub_cancel _ _
  · gcongr

end FurtherProofs.Orbifold.QuaternionBundle
