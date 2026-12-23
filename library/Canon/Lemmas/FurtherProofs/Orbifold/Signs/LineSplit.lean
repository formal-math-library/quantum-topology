/-
Operators over a cylinder with slice terms are cut in a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineOperators

/-!
# Operators with slice terms split

A path of operators on the sections over the slice commutes with cut-offs which depend on the time.
So an operator over a cylinder which is given by such a path splits, up to a small error, if two
other paths are near it on the two sides of a long neck.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.intertwines_sliceTerm`: slice terms
  commute with cutting off.
* `FurtherProofs.Orbifold.MetricBundle.isSplit_lineOperator`: operators split.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (neckSlope symbolMap translate)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ c ε : ℝ} {χ χ' : ℝ × N → ℝ} {θ : ℝ → ℝ}
  (h : T.cylinder.IsSharedCutoff T.cylinder j δ χ χ')
  (hj : F.cylinder.IsIdentification F.cylinder j) (hjc : ∀ p ∈ j.source, j p = (p.1 + c, p.2))
  (hθ : Continuous θ) (hθ1 : ∀ t, |θ t| ≤ 1) (hχ : ∀ p, χ p = θ p.1)

include hj hjc hθ hθ1 hχ

/-- **The slices of a section which is cut off** by a function of the time. -/
theorem MetricBundle.coeFn_sliceEquiv_cutLp (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (h.cutLp V f) =ᵐ[volume] fun t => θ t • F.sliceEquiv f (t + c) := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  let Θ : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Completion (SmoothSection F) →L[ℝ]
      Completion (SmoothSection F)).compLeftContinuousBounded ℝ (.ofNormedAddCommGroup θ hθ 1 hθ1)
  let R := FloerAnalysis.fibreMul volume 2 Θ ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (· + c) hm).toContinuousLinearMap
  have hR (g : Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ)) :
      R g =ᵐ[volume] fun t => θ t • g (t + c) := by
    filter_upwards [FloerAnalysis.coeFn_fibreMul Θ (Lp.compMeasurePreservingₗᵢ ℝ (· + c) hm g),
      Lp.coeFn_compMeasurePreserving g hm] with t h1 h2
    exact h1.trans (congrArg (θ t • ·) h2)
  suffices h1 : F.sliceEquiv (h.cutLp V f) = R (F.sliceEquiv f) by
    rw [h1]
    exact hR _
  refine ((denseRange_jetValue F.cylinder).comp denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (F.sliceEquiv.continuous.comp
      (h.cutLp V).continuous) (R.continuous.comp F.sliceEquiv.continuous)) fun w => ?_
  have hw := isJet_smoothJet w
  have h1 : h.cutLp V (F.cylinder.jetValue (F.cylinder.smoothJet w)) =ᵐ[T.cylinder.volume]
      fun p => χ p • w.1 (j p) := by
    filter_upwards [h.coeFn_cutLp (F.cylinder.jetValue (F.cylinder.smoothJet w)),
      h.toIsIdentification.ae_comp hw.fst_ae_eq] with p hp hp'
    rw [hp]
    by_cases hpj : p ∈ j.source
    · exact congrArg (χ p • ·) (hp' hpj)
    · rw [h.eq_zero hpj, zero_smul, zero_smul]
  refine Lp.ext ?_
  filter_upwards [(h.isSmooth_smul_comp hj hw.isSmooth).coeFn_sliceEquiv h1, hR _,
    hm.quasiMeasurePreserving.ae (hw.isSmooth.coeFn_sliceEquiv hw.fst_ae_eq)] with t h2 h3 h4
  refine h2.trans (Eq.trans ?_ (h3.trans (congrArg (θ t • ·) h4)).symm)
  rw [← Completion.coe_smul]
  refine congrArg _ (DFunLike.ext _ _ fun y => ?_)
  show χ (t, y) • w.1 (j (t, y)) = θ t • w.1 (t + c, y)
  by_cases hpj : (t, y) ∈ j.source
  · rw [hjc _ hpj, hχ]
  · rw [← hχ (t, y), h.eq_zero hpj, zero_smul, zero_smul]

variable {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} (hε : 0 ≤ ε)

include hε

private theorem MetricBundle.norm_sliceTerm_cutLp_sub_le
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) (f : Lp V 2 T.cylinder.volume) :
    ‖F.sliceTerm b' (h.cutLp V f) - h.cutLp V (F.sliceTerm b f)‖ ≤ ε * ‖f‖ := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  have hs := coeFn_sliceEquiv_cutLp h hj hjc hθ hθ1 hχ
  rw [← F.sliceEquiv.norm_map, ← F.sliceEquiv.norm_map f,
    ← Lp.norm_compMeasurePreserving (F.sliceEquiv f) hm, map_sub]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (F.sliceEquiv (F.sliceTerm b' (h.cutLp V f)))
      (F.sliceEquiv (h.cutLp V (F.sliceTerm b f))),
    F.coeFn_sliceEquiv_sliceTerm b' (h.cutLp V f), hs f, hs (F.sliceTerm b f),
    hm.quasiMeasurePreserving.ae (F.coeFn_sliceEquiv_sliceTerm b f),
    Lp.coeFn_compMeasurePreserving (F.sliceEquiv f) hm] with t h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6]
  rcases eq_or_ne (θ t) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul, map_zero, sub_zero, norm_zero]
    exact mul_nonneg hε (norm_nonneg _)
  · rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 t)).trans
      ((b' t - b (t + c)).le_of_opNorm_le (hb t h0) _)

variable {V' W : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)

private theorem MetricBundle.norm_sliceTerm_compLpL_cutLp_sub_le
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) (v : Lp V' 2 T.cylinder.volume) :
    ‖L'.compLpL 2 T.cylinder.volume (F.sliceTerm b' (L.compLpL 2 T.cylinder.volume
        (h.cutLp V' v))) - h.cutLp W (L'.compLpL 2 T.cylinder.volume (F.sliceTerm b
          (L.compLpL 2 T.cylinder.volume v)))‖ ≤ ‖L'‖ * ε * ‖L‖ * ‖v‖ := by
  have h1 := h.cutLp_compLpL L v
  have h2 := h.cutLp_compLpL L' (F.sliceTerm b (L.compLpL 2 T.cylinder.volume v))
  have h3 := ((L.compLpL 2 T.cylinder.volume).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg v))
  have h4 := MetricBundle.norm_sliceTerm_cutLp_sub_le h hj hjc hθ hθ1 hχ hε hb
    (L.compLpL 2 T.cylinder.volume v)
  rw [h1] at h4
  rw [h2, ← map_sub, mul_assoc, mul_assoc]
  exact ((L'.compLpL 2 T.cylinder.volume).le_opNorm _).trans (mul_le_mul L'.norm_compLpL_le
    (h4.trans (mul_le_mul_of_nonneg_left h3 hε)) (norm_nonneg _) L'.opNorm_nonneg)

variable [FiniteDimensional ℝ V'] {F' : MetricBundle T.cylinder V'} (hF' : F'.IsIdentification F' j)

private theorem MetricBundle.norm_sliceTerm_cutJets_sub_le
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) (J : F'.jets) :
    ‖L'.compLpL 2 T.cylinder.volume (F.sliceTerm b' (L.compLpL 2 T.cylinder.volume
        (F'.jetValue (h.cutJets hF' J)))) -
      h.cutLp W (L'.compLpL 2 T.cylinder.volume (F.sliceTerm b (L.compLpL 2 T.cylinder.volume
        (F'.jetValue J))))‖ ≤ ‖L'‖ * ε * ‖L‖ * ‖J‖ := by
  rw [h.jetValue_cutJets hF']
  refine (MetricBundle.norm_sliceTerm_compLpL_cutLp_sub_le h hj hjc hθ hθ1 hχ hε L L' hb
    (F'.jetValue J)).trans (mul_le_mul_of_nonneg_left (norm_jetValue_le J) ?_)
  exact mul_nonneg (mul_nonneg L'.opNorm_nonneg hε) L.opNorm_nonneg

/-- **Slice terms commute with cutting off** if they agree where the cut-off lives. -/
theorem MetricFrame.IsSharedCutoff.intertwines_sliceTerm
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) : h.Intertwines hF'
      ((L'.compLpL 2 _ ∘L F.sliceTerm b ∘L L.compLpL 2 _) ∘L F'.jetValue)
      ((L'.compLpL 2 _ ∘L F.sliceTerm b' ∘L L.compLpL 2 _) ∘L F'.jetValue) (‖L'‖ * ε * ‖L‖) where
  comm_cut := MetricBundle.norm_sliceTerm_cutJets_sub_le h hj hjc hθ hθ1 hχ hε L L' hF' hb
  comm_glue := by
    have h1 (p : ℝ × N) (hp : p ∈ j.target) : j.symm p = (p.1 + -c, p.2) := by
      have h2 := hjc _ (j.map_target hp)
      rw [j.right_inv hp] at h2
      exact Prod.ext (eq_add_neg_of_add_eq (congrArg Prod.fst h2).symm) (congrArg Prod.snd h2).symm
    refine MetricBundle.norm_sliceTerm_cutJets_sub_le h.symm hj.symm h1
      (hθ.comp (continuous_add_const (-c))) (fun t => hθ1 _) (fun p => ?_) hε L L' hF'.symm
        fun t ht => ?_
    · by_cases hp : p ∈ j.target
      · have h2 := h.apply_eq _ (j.map_target hp)
        rw [j.right_inv hp, hχ, h1 p hp] at h2
        exact h2
      · have h2 : (p.1 + -c, p.2) ∉ j.source := fun h2 => hp <| by
          simpa [hjc _ h2] using j.map_source h2
        exact (h.symm.eq_zero hp).trans ((h.eq_zero h2).symm.trans (hχ _))
    · have h2 := hb (t + -c) ht
      rw [neg_add_cancel_right] at h2
      exact (norm_sub_rev (b t) (b' (t + -c))).trans_le h2

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {Ψ : T.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {a : ℝ}

open MetricFrame.End (laterPieces)

/-- **Operators split** if the slice terms agree on the pieces up to `ε`. -/
theorem MetricBundle.isSplit_lineOperator {r : Ioi (0 : ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    {b b' b'' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h' : ∀ t, Ψ.sign * t + 2 * a < 3 / 2 * r → ‖b' t - b t‖ ≤ ε)
    (h'' : ∀ t, -Ψ.sign * t < 3 / 2 * r → ‖b'' t - b (t + Ψ.sign * (2 * r - 2 * a))‖ ≤ ε) :
    (laterPieces W hF' a r).IsSplit (F.lineOperator F' γ L L' b)
      ((F.lineOperator F' γ L L' b').prodMap (F.lineOperator F' γ L L' b''))
        (2 * (‖symbolMap γ‖ * (neckSlope / r) + ‖L'‖ * ε * ‖L‖)) := by
  have hr : (0 : ℝ) < r := r.2
  have hθ {t : ℝ} (ht : neckLeft (t / r - 1) ≠ 0) : t < 3 / 2 * r := by
    have h1 : t / r - 1 < 1 / 2 := not_le.1 fun h1 => ht (neckLeft_eq_zero h1)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hr] at h1
    linarith
  have hc (s : ℝ) (s' : ℝ) : Continuous fun t => neckLeft ((s * t + s') / r - 1) :=
    contDiff_neckLeft.continuous.comp (by fun_prop)
  refine LongNeck.isSplit (X := Ψ.laterNeck a r.2) ?_ ?_ ?_
  · refine (MetricFrame.IsSharedCutoff.intertwines_symbol _ _ (symbolMap γ)).add
      ((Ψ.laterNeck a r.2).isSharedCutoff.intertwines_sliceTerm (c := 0)
        (F.cylinder.isIdentification_ofSet _) (fun p _ => ?_) (hc Ψ.sign (2 * a))
          (fun _ => Real.abs_cos_le_one _) (fun _ => rfl) hε L L' _ fun t ht => ?_)
    · rw [add_zero]
      rfl
    · rw [add_zero]
      exact h' t (hθ ht)
  · refine (MetricFrame.IsSharedCutoff.intertwines_symbol _ _ (symbolMap γ)).add
      ((Ψ.laterNeck a r.2).swap.isSharedCutoff.intertwines_sliceTerm
        (c := Ψ.sign * (2 * r - 2 * a)) ((F.isIdentification_translate _).restrOpen
          (isOpen_lt (by fun_prop) continuous_const)) (fun p _ => rfl) (hc (-Ψ.sign) 0)
            (fun _ => Real.abs_cos_le_one _) (fun p => ?_) hε L L' _ fun t ht => ?_)
    · rw [add_zero]
    · rw [add_zero] at ht
      exact h'' t (hθ ht)
  · have h1 := (Ψ.laterNeck a r.2).isSharedCutoff.nonneg
    positivity

end FurtherProofs.Orbifold
