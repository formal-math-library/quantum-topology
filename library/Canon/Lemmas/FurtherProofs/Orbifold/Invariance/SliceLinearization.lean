/-
The linearised problems along a slice, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Embedding

/-!
# Linearised problems along a slice over orbifolds

The linearised problem at a connection near a given one differs from the derivative of the slice map
by the gauge fixing, which belongs to another metric and another connection.  So the linearised
problems are continuous along the slice.

## Main result

* `FurtherProofs.Orbifold.Problem.IsSliceMap.eventually_linearization_mem`.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm ae_eq_of_hasDerivAt norm_scalarPart_le scalarPart toForm)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Continuous families of operators. -/
private theorem eventually_enorm_sub_le {Λ X Y : Type*} [TopologicalSpace Λ] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Λ → X →L[ℝ] Y}
    (hB : Continuous B) (l₀ : Λ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ l in 𝓝 l₀, ∀ x, ‖B l x - B l₀ x‖ₑ ≤ ε * ‖x‖ₑ := by
  filter_upwards [(hB.tendsto l₀).eventually (Metric.ball_mem_nhds _ (NNReal.coe_pos.2 hε))]
    with l hl x
  have h := (B l - B l₀).le_of_opNorm_le ((dist_eq_norm _ _).symm.trans_le (le_of_lt hl)) x
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact_mod_cast h

/-- Operators which are close to the members of a continuous family. -/
private theorem exists_eventually_mem {Z X Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Z → X →L[ℝ] Y}
    (hD : Continuous D) {z₀ : Z} {N : Set (X →L[ℝ] Y)} (hN : N ∈ 𝓝 (D z₀)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ᶠ z in 𝓝 z₀, ∀ L : X →L[ℝ] Y, (∀ x, ‖L x - D z x‖ ≤ ε * ‖x‖) → L ∈ N := by
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhds_iff.1 hN
  lift ε to ℝ≥0 using hε.le
  refine ⟨ε / 2, half_pos (NNReal.coe_pos.1 hε), ?_⟩
  filter_upwards [(hD.tendsto z₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with z hz L hL
  refine hN (Metric.mem_ball.2 ((dist_triangle L (D z) (D z₀)).trans_lt ?_))
  have h := (dist_eq_norm L (D z)).trans_le ((L - D z).opNorm_le_bound (NNReal.coe_nonneg _) hL)
  push_cast at h
  linarith [show dist (D z) (D z₀) < ε / 2 from hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {A : M → FormSpace} {K : Set M} {C : ℝ≥0}

namespace QuaternionBundle

/-- The gauge fixing near a sum of connections. -/
private theorem fixing_sub [I.Boundaryless] (G G' : T.Stretch) (A a b : M → FormSpace) (x : M) :
    F.theory.fixing G (A + a) b x - F.theory.fixing G' A b x =
      scalarPart (formBracket (G.components a x) (G.components b x) +
        (((F.stretch G).deformation (G.components A) (G.components b) x - F.deformation A b x) -
          ((F.stretch G').deformation (G'.components A) (G'.components b) x -
            F.deformation A b x))) := by
  rw [fixing_eq, fixing_eq, ← map_sub, deformation_eq, deformation_eq _ (G.components b),
    G.components_add, Pi.add_apply, map_add]
  congr 1
  simp only [_root_.add_apply]
  abel

/-- The gauge fixing is homogeneous. -/
private theorem fixing_smul [I.Boundaryless] (G : T.Stretch) (A : M → FormSpace) {a : M → FormSpace}
    (ha : F.forms.IsSmooth a) (s : ℝ) (x : M) :
    F.theory.fixing G A (s • a) x = s • F.theory.fixing G A a x := by
  have h1 : (F.stretch G).forms.IsDiffAt (G.components a) x :=
    ((F.isSmooth_components G).2 ha).isDiffAt x
  rw [fixing_eq, fixing_eq, G.components_smul, deformation_const_smul _ _ h1, map_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The components of a form of class `L²_1`. -/
private theorem eLpNorm_components_le {G : T.Stretch} {D : ℝ≥0}
    (hD : ∀ x, ‖G.componentMap ℍ[ℝ] x‖ ≤ D) (hC : F.imaginaryForms.IsEmbedded C)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w) :
    eLpNorm (G.components fun x => toForm (w x)) 4 T.volume ≤ (D * C : ℝ≥0) * ‖J‖ₑ := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F.imaginaryForms.jetValue J) (c := D)
    (hw.fst_ae_eq.mono fun x hx => ?_) 4).trans ?_
  · rw [← G.componentMap_apply, show F.imaginaryForms.jetValue J x = w x from hx]
    exact ((G.componentMap ℍ[ℝ] x).le_of_opNorm_le (hD x) _).trans_eq
      (congrArg _ (toForm.norm_map (w x)))
  · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC J) _

/-- The bracket of two forms of class `L²_1`. -/
private theorem eLpNorm_bracket_le [I.Boundaryless] {G : T.Stretch} {D : ℝ≥0}
    (hD : ∀ x, ‖G.componentMap ℍ[ℝ] x‖ ≤ D) (hC : F.imaginaryForms.IsEmbedded C)
    {J J' : F.imaginaryForms.jets} {w v : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w)
    (hv : F.imaginaryForms.IsJet J'.1 v) :
    let f := fun x => formBracket (G.components (fun x => toForm (w x)) x)
      (G.components (fun x => toForm (v x)) x)
    AEStronglyMeasurable f T.volume ∧
      eLpNorm f 2 T.volume ≤ (32 * (D * C) ^ 2 * ‖J‖₊ : ℝ≥0) * ‖J'‖ₑ := by
  have h1 {J : F.imaginaryForms.jets} {w} (hw : F.imaginaryForms.IsJet J.1 w) :
      AEStronglyMeasurable (G.components fun x => toForm (w x)) T.volume :=
    ((F.isConnection_components (G := G)).2
      (isConnection_toForm hw.isSmooth)).1.stronglyMeasurable.aestronglyMeasurable
  refine ⟨formBracket.aestronglyMeasurable_comp₂ (h1 hw) (h1 hv),
    (PropertyP.eLpNorm_formBracket_le (h1 hw) (h1 hv)).trans ((mul_le_mul_right (mul_le_mul'
      (eLpNorm_components_le hD hC hw) (eLpNorm_components_le hD hC hv)) _).trans_eq ?_)⟩
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  push_cast
  ring

variable [FiniteDimensional ℝ Λ]

/-- **The gauge fixing is continuous** in the parameter and in the connection. -/
private theorem eventually_eLpNorm_fixing_sub_le [T2Space M] [I.Boundaryless] {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)
    (hA : F.forms.IsSmooth A) (hC : F.imaginaryForms.IsEmbedded C) (l₀ : Λ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ y : Λ × F.imaginaryForms.jets in 𝓝 (l₀, 0), ∀ w, F.imaginaryForms.IsJet y.2.1 w →
      ∀ (J : F.imaginaryForms.jets) v, F.imaginaryForms.IsJet J.1 v →
        eLpNorm (fun x => F.theory.fixing (G y.1) (A + fun x => toForm (w x))
          (fun x => toForm (v x)) x - F.theory.fixing (G l₀) A (fun x => toForm (v x)) x) 2
            T.volume ≤ ε * ‖J‖ₑ := by
  obtain ⟨B, hB, hBw⟩ := hG.exists_contDiff_deformation hK h1 hA
  obtain ⟨D, hD⟩ := MetricBundle.exists_eventually_isJetField_forms hG hK h1 l₀ F.toMetricBundle
  have h2 : ∀ᶠ J : F.imaginaryForms.jets in 𝓝 0, 32 * (D * C) ^ 2 * ‖J‖₊ < ε / 2 :=
    (continuous_const.mul continuous_nnnorm).continuousAt.eventually_lt_const (by simpa using hε)
  filter_upwards [continuousAt_fst.eventually (eventually_enorm_sub_le hB.continuous l₀
    (half_pos hε)), continuousAt_snd.eventually h2, continuousAt_fst.eventually hD]
      with y h3 h4 h5 w hw J v hv
  obtain ⟨h6, h7⟩ := eLpNorm_bracket_le h5.1.norm_le hC hw hv
  refine (eLpNorm_mono_ae ?_).trans (((eLpNorm_add_le h6
    (Lp.aestronglyMeasurable (B y.1 J - B l₀ J)) one_le_two).trans
      (add_le_add (h7.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h4.le) _))
        ((Lp.enorm_def _).symm.trans_le (h3 J)))).trans_eq ?_)
  · filter_upwards [hBw y.1 J v hv, hBw l₀ J v hv, Lp.coeFn_sub (B y.1 J) (B l₀ J)] with x h8 h9 h10
    rw [fixing_sub, ← h8, ← h9, Pi.add_apply, h10]
    exact norm_scalarPart_le _
  · rw [← add_mul, ← ENNReal.coe_add, add_halves]

end QuaternionBundle

namespace Problem

variable [I.Boundaryless] {P : Problem F.theory Λ Φ} {l₀ : Λ}

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The equation with gauge fixing near two connections. -/
private theorem sliceEquation_add_smul (l m : Λ) {a b : M → FormSpace} (ha : F.forms.IsSmooth a)
    (hb : F.forms.IsSmooth b) (s : ℝ) (x : M) :
    P.sliceEquation (l₀, A) (l + s • m, a + s • b) x =
      P.sliceEquation (l₀ + l, A + a) (s • (m, b)) x -
        s • (F.theory.fixing (P.metric (l₀ + l)) (A + a) b x -
          F.theory.fixing (P.metric l₀) A b x) + F.theory.fixing (P.metric l₀) A a x := by
  have h1 : (l₀, A) + (l + s • m, a + s • b) = (l₀ + l, A + a) + s • (m, b) :=
    Prod.ext (add_assoc _ _ _).symm (add_assoc _ _ _).symm
  have hb' : F.forms.IsSmoothAt (s • b) x := (hb.const_smul s).isSmoothAt x
  have h2 := QuaternionBundle.fixing_add (P.metric l₀) A (ha.isSmoothAt x) hb'
  rw [Problem.sliceEquation, Problem.sliceEquation, h1]
  dsimp only [Prod.smul_mk]
  rw [h2, QuaternionBundle.fixing_smul _ _ hb, QuaternionBundle.fixing_smul _ _ hb, smul_sub]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- The linearised problem at a connection near the centre of the slice. -/
private theorem IsSliceMap.linearization_sub_fderiv (hΨ : P.IsSliceMap (l₀, A) Ψ)
    {y : Λ × F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet y.2.1 w) (hd : DifferentiableAt ℝ Ψ y)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l₀ + y.1, A + fun x => toForm (w x)) L) (m : Λ)
    {J : F.imaginaryForms.jets} {v : M → ImaginaryForm 4} (hv : F.imaginaryForms.IsJet J.1 v) :
    (∀ᵐ x ∂T.volume, toForm ((L (m, J)).1 x) - toForm ((fderiv ℝ Ψ y (m, J)).1 x) =
      F.theory.fixing (P.metric (l₀ + y.1)) (A + fun x => toForm (w x)) (fun x => toForm (v x)) x -
        F.theory.fixing (P.metric l₀) A (fun x => toForm (v x)) x) ∧
      (L (m, J)).2 = (fderiv ℝ Ψ y (m, J)).2 := by
  have h1 : HasDerivAt (fun s : ℝ => Ψ (y + s • (m, J))) (fderiv ℝ Ψ y (m, J)) 0 := by
    simpa [HasLineDerivAt] using hd.hasFDerivAt.hasLineDerivAt (m, J)
  obtain ⟨h2, h3⟩ := hL m J v hv
  have h4 (s : ℝ) : (fun x => toForm (w x + s • v x)) =
      (fun x => toForm (w x)) + s • fun x => toForm (v x) := funext fun x => by simp
  have h5 (s : ℝ) := hΨ.apply_eq (y.1 + s • m) (J := y.2 + s • J) (hw.add (hv.smul s))
  have hw' := (QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth).1
  have hv' := (QuaternionBundle.isConnection_toForm (F := F) hv.isSmooth).1
  constructor
  · have h6 := ae_eq_of_hasDerivAt h1.fst toForm.toContinuousLinearMap
      (f := fun s x => P.sliceEquation (l₀ + y.1, A + fun x => toForm (w x))
        (s • (m, fun x => toForm (v x))) x - s • (F.theory.fixing (P.metric (l₀ + y.1))
          (A + fun x => toForm (w x)) (fun x => toForm (v x)) x -
            F.theory.fixing (P.metric l₀) A (fun x => toForm (v x)) x) +
              F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) x)
      (f' := fun x => toForm ((L (m, J)).1 x) - (F.theory.fixing (P.metric (l₀ + y.1))
        (A + fun x => toForm (w x)) (fun x => toForm (v x)) x -
          F.theory.fixing (P.metric l₀) A (fun x => toForm (v x)) x)) (fun s => ?_) ?_
    · filter_upwards [h6] with x hx
      rw [show toForm ((fderiv ℝ Ψ y (m, J)).1 x) = _ from hx, sub_sub_cancel]
    · filter_upwards [(h5 s).1] with x hx
      rw [← sliceEquation_add_smul y.1 m hw' hv' s x, ← h4]
      exact hx
    · filter_upwards [h2] with x hx
      have h7 := (hasDerivAt_id (0 : ℝ)).smul_const (F.theory.fixing (P.metric (l₀ + y.1))
        (A + fun x => toForm (w x)) (fun x => toForm (v x)) x -
          F.theory.fixing (P.metric l₀) A (fun x => toForm (v x)) x)
      rw [one_smul] at h7
      exact (hx.sub h7).add_const _
  · have h7 : HasDerivAt (fun s : ℝ => (Ψ (y + s • (m, J))).2) (fderiv ℝ Ψ y (m, J)).2 0 :=
      h1.snd
    refine h3.unique (h7.congr_of_eventuallyEq (.of_forall fun s => ?_))
    have h6 : (l₀, A) + (y.1 + s • m, fun x => toForm (w x + s • v x)) =
        (l₀ + y.1, A + fun x => toForm (w x)) + s • (m, fun x => toForm (v x)) := by
      rw [h4]
      exact Prod.ext (add_assoc _ _ _).symm (add_assoc _ _ _).symm
    exact (congrArg (fun z : Λ × (M → FormSpace) => P.condition z.1 z.2) h6).symm.trans
      (h5 s).2.symm

/-- The distance of the linearised problem from the derivative of the slice map. -/
private theorem IsSliceMap.norm_linearization_sub_fderiv_le (hΨ : P.IsSliceMap (l₀, A) Ψ)
    {y : Λ × F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsJet y.2.1 w) (hd : DifferentiableAt ℝ Ψ y)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : P.IsLinearization (l₀ + y.1, A + fun x => toForm (w x)) L) {ε : ℝ≥0}
    (hε : ∀ (J : F.imaginaryForms.jets) v, F.imaginaryForms.IsJet J.1 v →
      eLpNorm (fun x => F.theory.fixing (P.metric (l₀ + y.1)) (A + fun x => toForm (w x))
        (fun x => toForm (v x)) x - F.theory.fixing (P.metric l₀) A (fun x => toForm (v x)) x) 2
          T.volume ≤ ε * ‖J‖ₑ) (m : Λ) (J : F.imaginaryForms.jets) :
    ‖L (m, J) - fderiv ℝ Ψ y (m, J)‖ ≤ ε * ‖J‖ := by
  refine MetricBundle.jets_induction (F := F.imaginaryForms)
    (P := fun J => ‖L (m, J) - fderiv ℝ Ψ y (m, J)‖ ≤ ε * ‖J‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J v _ hv => ?_) J
  obtain ⟨h1, h2⟩ := hΨ.linearization_sub_fderiv hw hd hL m hv
  have h3 : ‖(L (m, J)).1 - (fderiv ℝ Ψ y (m, J)).1‖ₑ ≤ ε * ‖J‖ₑ := by
    refine (Lp.enorm_def _).trans_le ((eLpNorm_congr_norm_ae ?_).trans_le (hε J v hv))
    filter_upwards [h1, Lp.coeFn_sub (L (m, J)).1 (fderiv ℝ Ψ y (m, J)).1] with x h4 h5
    rw [h5, Pi.sub_apply, ← toForm.norm_map, map_sub]
    exact congrArg norm h4
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h3
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h2, sub_self, norm_zero]
  exact max_le (by exact_mod_cast h3) (by positivity)

variable [FiniteDimensional ℝ Λ]

/-- **The linearised problems are continuous along the slice.** -/
theorem IsSliceMap.eventually_linearization_mem [T2Space M] (hΨ : P.IsSliceMap (l₀, A) Ψ)
    (hd : ContDiff ℝ 1 Ψ) (hG : MetricFrame.IsSmoothFamily P.metric) (hK : IsCompact K)
    (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) (hA : F.forms.IsSmooth A)
    (hC : F.imaginaryForms.IsEmbedded C)
    {N : Set (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ)}
    (hN : N ∈ 𝓝 (fderiv ℝ Ψ 0)) : ∀ᶠ y : Λ × F.imaginaryForms.jets in 𝓝 0, ∀ w
      (L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ),
      F.imaginaryForms.IsJet y.2.1 w → P.IsLinearization (l₀ + y.1, A + fun x => toForm (w x)) L →
        L ∈ N := by
  obtain ⟨ε, hε, h2⟩ := exists_eventually_mem (hd.continuous_fderiv one_ne_zero) hN
  have h3 : Tendsto (fun y : Λ × F.imaginaryForms.jets => (l₀ + y.1, y.2)) (𝓝 0) (𝓝 (l₀, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h2, h3.eventually (QuaternionBundle.eventually_eLpNorm_fixing_sub_le hG hK h1 hA
    hC l₀ hε)] with y h4 h5 w L hw hL
  exact h4 L fun x => (hΨ.norm_linearization_sub_fderiv_le hw (hd.differentiable one_ne_zero y) hL
    (h5 w hw) x.1 x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) ε.coe_nonneg)

end Problem

end FurtherProofs.Orbifold
