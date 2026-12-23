/-
The orthogonal projection of forms to the covariant derivatives of twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakCurvature

/-!
# Projection to the covariant derivatives

Let the covariant derivative of a connection `A` bound twisted test functions in `L²`.  Then the
closure of the covariant derivatives `d_A φ` of these functions consists of covariant derivatives of
square integrable functions of local class `L²_1`.  So a square integrable form `b` is the sum of a
covariant derivative and a form which is orthogonal to all covariant derivatives.

## Main definitions

* `FurtherProofs.PropertyP.HasGap e q A C`: the estimate for test functions.
* `FurtherProofs.PropertyP.IsCovariantJet he q A η ζ`: the covariant derivative of `η` is `ζ`.

## Main result

* `FurtherProofs.PropertyP.exists_covariantProjection`: the decomposition.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0}

/-- The covariant derivative bounds the twisted test functions with imaginary values in `L²`. -/
def HasGap (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ])
    (C : ℝ≥0) : Prop :=
  ∀ φ : M → ℍ[ℝ], IsTwistedTest I q φ →
    eLpNorm φ 2 (frameVolume e) ≤ C * eLpNorm (covForm e A φ) 2 (frameVolume e)

/-- The square integrable twisted function `η` with imaginary values has the square integrable
covariant derivative `ζ`, and both are limits of test functions and their derivatives. -/
structure IsCovariantJet (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ])
    (η : M → ℍ[ℝ]) (ζ : M → FormSpace) : Prop where
  re_eq_zero (x : M) : (η x).re = 0
  isTwisted : IsTwisted q η
  isCarried : IsCarried (twistForm q) imaginaryForms ζ
  isLocalJet : IsLocalJet he η fun i x => ζ x i - ⁅A i x, η x⁆
  exists_seq : ∃ φ : ℕ → M → ℍ[ℝ], (∀ n, IsTwistedTest I q (φ n)) ∧
    ConvergesInMean 2 (frameVolume e) φ η ∧
    ConvergesInMean 2 (frameVolume e) (fun n => covForm e A (φ n)) ζ

theorem IsCovariantJet.memLp {η : M → ℍ[ℝ]} {ζ : M → FormSpace} (h : IsCovariantJet he q A η ζ) :
    MemLp η 2 (frameVolume e) := by
  obtain ⟨φ, -, h1, -⟩ := h.exists_seq
  exact h1.2.1

theorem IsCovariantJet.memLp_deriv {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (h : IsCovariantJet he q A η ζ) : MemLp ζ 2 (frameVolume e) := by
  obtain ⟨φ, -, -, h2⟩ := h.exists_seq
  exact h2.2.1

variable [T2Space M] [SigmaCompactSpace M]

/-- **The orthogonal projection to the covariant derivatives.** -/
theorem exists_covariantProjection [Fintype G] (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) (hC : HasGap (I := I) e q A C) {b : M → FormSpace}
    (hb : MemLp b 2 (frameVolume e)) :
    ∃ (η : M → ℍ[ℝ]) (ζ : M → FormSpace), IsCovariantJet he q A η ζ ∧
      eLpNorm η 2 (frameVolume e) ≤ C * eLpNorm ζ 2 (frameVolume e) ∧
      (∀ φ, IsTwistedTest I q φ → ∫ x, ⟪b x - ζ x, covForm e A φ x⟫ ∂frameVolume e = 0) ∧
      eLpNorm b 2 (frameVolume e) ^ 2 =
        eLpNorm (fun x => b x - ζ x) 2 (frameVolume e) ^ 2 + eLpNorm ζ 2 (frameVolume e) ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hAc : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
  set μ := frameVolume e
  have hmem : ∀ {φ : M → ℍ[ℝ]}, IsTwistedTest I q φ → MemLp (covForm e A φ) 2 μ := fun hφ =>
    memLp_covForm he hAc hφ.contMDiff hφ.hasCompactSupport 2
  have hmem' : ∀ {φ : M → ℍ[ℝ]}, IsTwistedTest I q φ → MemLp φ 2 μ := fun hφ =>
    hφ.contMDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport
  -- the subspace of the covariant derivatives
  let S : Submodule ℝ (Lp FormSpace 2 μ) :=
    { carrier := {f | ∃ φ, IsTwistedTest I q φ ∧ f =ᵐ[μ] covForm e A φ}
      add_mem' := by
        rintro f g ⟨φ, hφ, hf⟩ ⟨ψ, hψ, hg⟩
        refine ⟨φ + ψ, hφ.add hψ, ?_⟩
        rw [covForm_add A hφ.contMDiff hψ.contMDiff]
        exact (Lp.coeFn_add f g).trans (hf.add hg)
      zero_mem' := ⟨0, ⟨contMDiff_const, HasCompactSupport.zero, fun _ => rfl, isTwisted_zero⟩, by
        have h := covForm_smul (e := e) A (φ := 0) (I := I) contMDiff_const 0
        rw [zero_smul, zero_smul] at h
        exact h ▸ Lp.coeFn_zero FormSpace 2 μ⟩
      smul_mem' := by
        rintro c f ⟨φ, hφ, hf⟩
        refine ⟨c • φ, hφ.smul c, ?_⟩
        rw [covForm_smul A hφ.contMDiff c]
        exact (Lp.coeFn_smul c f).trans (hf.const_smul c) }
  have hZ : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  set z := S.topologicalClosure.starProjection (hb.toLp b)
  have hz : z ∈ S.topologicalClosure := S.topologicalClosure.starProjection_apply_mem _
  obtain ⟨f, hf, hfz⟩ := mem_closure_iff_seq_limit.1 hz
  choose φ hφ hfφ using hf
  -- the functions converge
  have hnorm : ∀ {φ : M → ℍ[ℝ]} {f : Lp FormSpace 2 μ} {Φ : Lp ℍ[ℝ] 2 μ}, IsTwistedTest I q φ →
      f =ᵐ[μ] covForm e A φ → Φ =ᵐ[μ] φ → ‖Φ‖ ≤ C * ‖f‖ := fun {φ f Φ} hφ hf hΦ => by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf, eLpNorm_congr_ae hΦ, ← ENNReal.coe_toReal,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hmem hφ).eLpNorm_ne_top)
      (hC φ hφ)
  set Φ : ℕ → Lp ℍ[ℝ] 2 μ := fun n => (hmem' (hφ n)).toLp (φ n)
  have hΦ : CauchySeq Φ := by
    obtain ⟨B, hB0, hB, hBlim⟩ := cauchySeq_iff_le_tendsto_0.1 hfz.cauchySeq
    refine cauchySeq_iff_le_tendsto_0.2 ⟨fun n => C * B n, fun n => by positivity [hB0 n],
      fun n m N hn hm => ?_, by simpa using hBlim.const_mul (C : ℝ)⟩
    rw [dist_eq_norm]
    refine (hnorm (f := f n - f m) ((hφ n).add ((hφ m).smul (-1))) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left ((dist_eq_norm _ _).symm.trans_le (hB n m N hn hm)) C.2)
    · rw [covForm_add A (hφ n).contMDiff ((hφ m).smul (-1)).contMDiff,
        covForm_smul A (hφ m).contMDiff]
      filter_upwards [Lp.coeFn_sub (f n) (f m), hfφ n, hfφ m] with x h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, h2, h3, neg_one_smul, sub_eq_add_neg]
    · filter_upwards [Lp.coeFn_sub (Φ n) (Φ m), (hmem' (hφ n)).coeFn_toLp,
        (hmem' (hφ m)).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, h2, h3, neg_one_smul, sub_eq_add_neg]
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hΦ
  -- twisted representatives
  obtain ⟨η, hη, hηc⟩ : h ∈ twistedLp (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ 2 μ :=
    (isClosed_twistedLp (Submodule.isClosed_orthogonal _)).mem_of_tendsto hh
      (Eventually.of_forall fun n => ⟨φ n, (hmem' (hφ n)).coeFn_toLp,
        fun x => mem_orthogonal_one.2 ((hφ n).re_eq_zero x), (hφ n).isTwisted⟩)
  obtain ⟨ζ, hζ, hζc⟩ : z ∈ twistedLp (twistForm q) imaginaryForms 2 μ :=
    (isClosed_twistedLp imaginaryForms.closed_of_finiteDimensional).mem_of_tendsto hfz
      (Eventually.of_forall fun n => ⟨_, hfφ n, (hφ n).isCarried_covForm ht fun i => (hA i).2.2⟩)
  have hη2 : MemLp η 2 μ := (Lp.memLp h).ae_eq hη
  have hζ2 : MemLp ζ 2 μ := (Lp.memLp z).ae_eq hζ
  have c1 : ConvergesInMean 2 μ φ η := ⟨fun n => hmem' (hφ n), hη2,
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hh).congr fun n =>
      eLpNorm_congr_ae ((hmem' (hφ n)).coeFn_toLp.sub hη)⟩
  have c2 : ConvergesInMean 2 μ (fun n => covForm e A (φ n)) ζ := ⟨fun n => hmem (hφ n), hζ2,
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hfz).congr fun n =>
      eLpNorm_congr_ae ((hfφ n).sub hζ)⟩
  have c3 : ∀ i, ConvergesLocally 2 μ (fun n => frameDeriv e i (φ n))
      fun x => ζ x i - ⁅A i x, η x⁆ := fun i K hK => by
    refine ((c2.convergesLocally K hK).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)).add
      ((convergesInMean_lie (hAc i) hK ENNReal.ofNat_ne_top (c1.convergesLocally K hK)).clm
        (-ContinuousLinearMap.id ℝ ℍ[ℝ])) |>.congr (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
    · show covForm e A (φ n) x i + -⁅A i x, φ n x⁆ = _
      rw [covForm_apply, add_neg_cancel_right]
    · exact (sub_eq_add_neg _ _).symm
  have hofReal : ∀ {V : Type} [NormedAddCommGroup V] {F : Lp V 2 μ} {F' : M → V}, F =ᵐ[μ] F' →
      eLpNorm F' 2 μ = ENNReal.ofReal ‖F‖ := fun {V _ F F'} hF => by
    rw [← eLpNorm_congr_ae hF, ofReal_norm, Lp.enorm_def]
  refine ⟨η, ζ, ⟨fun x => mem_orthogonal_one.1 (hηc.mem x), hηc.smul, hζc,
    ⟨fun K hK => hη2.restrict K, fun i K hK => (c3 i K hK).2.1, fun i =>
      isWeakFrameDeriv_of_convergesLocally (fun n => isWeakFrameDeriv_frameDeriv he i
        ((hφ n).contMDiff.of_le (by simp))) (ConvergesLocally.of_two c1.convergesLocally)
          (ConvergesLocally.of_two (c3 i))⟩, φ, hφ, c1, c2⟩, ?_, fun ψ hψ => ?_, ?_⟩
  · rw [hofReal hη, hofReal hζ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' hh.norm (hfz.norm.const_mul (C : ℝ))
      fun n => hnorm (hφ n) (hfφ n) (hmem' (hφ n)).coeFn_toLp)
  · have h1 := (Submodule.mem_orthogonal' _ _).1
      (S.topologicalClosure.sub_starProjection_mem_orthogonal (hb.toLp b)) ((hmem hψ).toLp _)
      (S.le_topologicalClosure ⟨ψ, hψ, (hmem hψ).coeFn_toLp⟩)
    rw [← h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hb.toLp b) z, hb.coeFn_toLp, hζ, (hmem hψ).coeFn_toLp]
      with x h2 h3 h4 h5
    rw [h2, Pi.sub_apply, h3, h4, h5]
  · have h1 := (Submodule.mem_orthogonal' _ _).1
      (S.topologicalClosure.sub_starProjection_mem_orthogonal (hb.toLp b)) z hz
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    have h3 : (hb.toLp b - z : Lp FormSpace 2 μ) =ᵐ[μ] fun x => b x - ζ x := by
      filter_upwards [Lp.coeFn_sub (hb.toLp b) z, hb.coeFn_toLp, hζ] with x h4 h5 h6
      rw [h4, Pi.sub_apply, h5, h6]
    rw [sub_add_cancel] at h2
    rw [hofReal hb.coeFn_toLp, hofReal h3, hofReal hζ, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), sq, sq, sq, h2]

end FurtherProofs.PropertyP
