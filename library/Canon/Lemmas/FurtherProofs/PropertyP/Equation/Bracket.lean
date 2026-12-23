/-
The bracket of forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# The bracket of forms of class `L²_1`

If the values of twisted forms of class `L²_1` lie in `L⁴`, their bracket, the contraction and the
self-dual part of `[a, b]`, lies in `L²` and is a bounded bilinear map.

## Main definitions

* `FurtherProofs.PropertyP.bracketMap`: the bracket.

## Main results

* `FurtherProofs.PropertyP.coeFn_bracketMap`: its values.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}

/-- A twisted jet has values which are twisted. -/
theorem exists_isCarried_value {V ι : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {e : ι → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} (J : TwistedJets r V₀ he) :
    ∃ a : M → V, (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] a ∧ IsCarried r V₀ a := by
  obtain ⟨J', hJ, hJ'⟩ := J.2
  refine ⟨fun x => (J' x).1, ?_, fun x => (mem_jetSubspace.1 (hJ'.mem x)).1, fun g x => ?_⟩
  · filter_upwards [hJ] with x hx
    exact congrArg Prod.fst hx
  · rw [hJ'.smul]
    rfl

variable {C : ℝ≥0} (hC : IsEmbedded he q C)

include hC in
private theorem memLp_value (J : TwistedJets (twistForm q) imaginaryForms he) :
    MemLp (fun x => (J.1.1 x).1) 4 (frameVolume e) :=
  ⟨((ContinuousLinearMap.fst ℝ FormSpace (Fin 4 → FormSpace)).comp_memLp' (Lp.memLp J.1.1)).1,
    (hC J).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩

include hC in
private theorem memLp_bracket (J K : TwistedJets (twistForm q) imaginaryForms he) :
    MemLp (fun x => formBracket (J.1.1 x).1 (K.1.1 x).1) 2 (frameVolume e) :=
  memLp_formBracket (memLp_value hC J) (memLp_value hC K)

private theorem toLp_bracket_mem (ht : IsTwist e q)
    (J K : TwistedJets (twistForm q) imaginaryForms he) : (memLp_bracket hC J K).toLp _ ∈
      twistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := by
  obtain ⟨a, ha, ha'⟩ := exists_isCarried_value J
  obtain ⟨b, hb, hb'⟩ := exists_isCarried_value K
  refine ⟨fun x => formBracket (a x) (b x), ?_, fun x => formBracket_mem_imaginaryForms _ _,
    fun g x => ?_⟩
  · filter_upwards [(memLp_bracket hC J K).coeFn_toLp, ha, hb] with x h1 h2 h3
    rw [h1, h2, h3]
  · rw [ha'.smul, hb'.smul, formBracket_twistForm (ht.ne_zero g)]

private theorem norm_toLp_bracket_le (J K : TwistedJets (twistForm q) imaginaryForms he) :
    ‖(memLp_bracket hC J K).toLp _‖ ≤ (32 * C ^ 2 : ℝ≥0) * ‖J‖ * ‖K‖ := by
  refine norm_toLp_le_mul (memLp_bracket hC J K) ((eLpNorm_formBracket_le (memLp_value hC J).1
    (memLp_value hC K).1).trans ((mul_le_mul_right (mul_le_mul' (hC J) (hC K)) _).trans_eq ?_))
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  ring

/-- **The bracket of twisted forms of class `L²_1`**, as a form of class `L²`. -/
def bracketMap (ht : IsTwist e q) : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  have hadd : ∀ J J' : TwistedJets (twistForm q) imaginaryForms he,
      ∀ᵐ x ∂frameVolume e, ((J + J').1.1 x).1 = (J.1.1 x).1 + (J'.1.1 x).1 := fun J J' => by
    filter_upwards [Lp.coeFn_add J.1.1 J'.1.1] with x hx
    exact congrArg Prod.fst hx
  have hsmul : ∀ (c : ℝ) (J : TwistedJets (twistForm q) imaginaryForms he),
      ∀ᵐ x ∂frameVolume e, ((c • J).1.1 x).1 = c • (J.1.1 x).1 := fun c J => by
    filter_upwards [Lp.coeFn_smul c J.1.1] with x hx
    exact congrArg Prod.fst hx
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun J K => (⟨(memLp_bracket hC J K).toLp _, toLp_bracket_mem hC ht J K⟩ :
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)))
    (fun J J' K => Subtype.ext (Lp.ext (by
      filter_upwards [(memLp_bracket hC (J + J') K).coeFn_toLp, hadd J J',
        (memLp_bracket hC J K).coeFn_toLp, (memLp_bracket hC J' K).coeFn_toLp,
        Lp.coeFn_add ((memLp_bracket hC J K).toLp _) ((memLp_bracket hC J' K).toLp _)]
        with x h1 h2 h3 h4 h5
      refine h1.trans (Eq.trans ?_ h5.symm)
      rw [Pi.add_apply, h2, h3, h4, map_add, add_apply])))
    (fun c J K => Subtype.ext (Lp.ext (by
      filter_upwards [(memLp_bracket hC (c • J) K).coeFn_toLp, hsmul c J,
        (memLp_bracket hC J K).coeFn_toLp, Lp.coeFn_smul c ((memLp_bracket hC J K).toLp _)]
        with x h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h4.symm)
      rw [Pi.smul_apply, h2, h3, map_smul, smul_apply])))
    (fun J K K' => Subtype.ext (Lp.ext (by
      filter_upwards [(memLp_bracket hC J (K + K')).coeFn_toLp, hadd K K',
        (memLp_bracket hC J K).coeFn_toLp, (memLp_bracket hC J K').coeFn_toLp,
        Lp.coeFn_add ((memLp_bracket hC J K).toLp _) ((memLp_bracket hC J K').toLp _)]
        with x h1 h2 h3 h4 h5
      refine h1.trans (Eq.trans ?_ h5.symm)
      rw [Pi.add_apply, h2, h3, h4, map_add])))
    (fun c J K => Subtype.ext (Lp.ext (by
      filter_upwards [(memLp_bracket hC J (c • K)).coeFn_toLp, hsmul c K,
        (memLp_bracket hC J K).coeFn_toLp, Lp.coeFn_smul c ((memLp_bracket hC J K).toLp _)]
        with x h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ h4.symm)
      rw [Pi.smul_apply, h2, h3, map_smul])))) (32 * C ^ 2 : ℝ≥0)
    (norm_toLp_bracket_le hC)

/-- The values of the bracket. -/
theorem coeFn_bracketMap (ht : IsTwist e q) (J K : TwistedJets (twistForm q) imaginaryForms he) :
    (bracketMap hC ht J K).1 =ᵐ[frameVolume e] fun x => formBracket (J.1.1 x).1 (K.1.1 x).1 :=
  (memLp_bracket hC J K).coeFn_toLp

/-- The bracket is bounded by the constant of the embedding. -/
theorem norm_bracketMap_le (ht : IsTwist e q) : ‖bracketMap hC ht‖ ≤ 32 * C ^ 2 :=
  (LinearMap.mkContinuous₂_norm_le _ (NNReal.coe_nonneg (32 * C ^ 2))
    (norm_toLp_bracket_le hC)).trans_eq (by simp)

end FurtherProofs.PropertyP
