/-
The equation with gauge fixing on variations of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets

/-!
# Slice maps on sections of class `L²_2`

Some perturbations of an equation of gauge theory are differentiable on the variations of class
`L²_2` only, with values in the sections of class `L²_1`.  There the equation with gauge fixing and
the conditions form one map, whose derivative is the restriction of the linearised problem.

The gauge fixing belongs to the metric of the parameter, so that the equation for each parameter is
elliptic.  To first order it is the gauge fixing for the metric of the centre.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.HasContinuousFixing z`: near `z` the gauge fixing is
  homogeneous, and continuous in the parameter.
* `FurtherProofs.InstantonKnot.Problem.IsSecondEquation F' z Ψ`: the map `Ψ` is the equation with
  gauge fixing near `z`, with values in the bundle `F'`.
* `FurtherProofs.InstantonKnot.Problem.IsSecondSliceMap F' z S`: the map `S` is the equation with
  gauge fixing near `z`, together with the conditions.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSecondEquation.exists_isSecondSliceMap`: the equation and
  the conditions as one map.
* `FurtherProofs.InstantonKnot.Problem.IsSecondSliceMap.eq`: the map is determined.
* `FurtherProofs.InstantonKnot.Problem.IsSecondSliceMap.apply_fderiv`: its derivative is the
  linearised problem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The derivative of a path of integrable functions is the derivative at almost every point. -/
theorem ae_eq_of_hasDerivAt {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {G V : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ENNReal} [Fact (1 ≤ p)] {g : ℝ → Lp G p μ} {g' : Lp G p μ} (hg : HasDerivAt g g' 0)
    (ι : G →L[ℝ] V) {f : ℝ → α → V} {f' : α → V} (hf : ∀ s, ∀ᵐ x ∂μ, ι (g s x) = f s x)
    (hf' : ∀ᵐ x ∂μ, HasDerivAt (fun s => f s x) (f' x) 0) : ∀ᵐ x ∂μ, ι (g' x) = f' x := by
  set u : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hu : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      .of_forall fun n => inv_ne_zero (by positivity)⟩
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).comp hu
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  filter_upwards [hae, hf', hf 0, ae_all_iff.2 fun n : ℕ => hf (u n),
    ae_all_iff.2 fun n : ℕ => Lp.coeFn_smul (u n - 0)⁻¹ (g (u n) - g 0),
    ae_all_iff.2 fun n : ℕ => Lp.coeFn_sub (g (u n)) (g 0)] with x h2 h3 h4 h5 h6 h7
  refine tendsto_nhds_unique ((ι.continuous.tendsto _).comp h2)
    (((hasDerivAt_iff_tendsto_slope.1 h3).comp (hu.comp hns.tendsto_atTop)).congr fun n => ?_)
  refine .symm ((congrArg ι (h6 (ns n))).trans ?_)
  rw [Pi.smul_apply, h7, map_smul, Pi.sub_apply, map_sub, h5, h4]
  rfl

/-- The derivative at zero along a line. -/
theorem hasDerivAt_comp_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : X → Y} {L : X →L[ℝ] Y} (hS : HasFDerivAt S L 0)
    (v : X) : HasDerivAt (fun s : ℝ => S (s • v)) (L v) 0 := by
  simpa [HasLineDerivAt] using hS.hasLineDerivAt v

namespace Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {F' : MetricBundle T D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The equation with gauge fixing for the metric of the parameter. -/
theorem sliceEquation_add (P : Problem 𝒯 Λ Φ) (z : Λ × (M → V)) (l : Λ) (a : M → V) (x : M) :
    P.sliceEquation (z.1 + l, z.2) (0, a) x =
      P.equation (z + (l, a)) x + 𝒯.fixing (P.metric (z.1 + l)) z.2 a x :=
  congrArg (fun y => P.equation y x + 𝒯.fixing (P.metric (z.1 + l)) z.2 a x)
    (Prod.ext (add_zero _) rfl)

/-- The gauge fixing near `z` is homogeneous in the variation and continuous in the parameter. -/
structure HasContinuousFixing (P : Problem 𝒯 Λ Φ) (z : Λ × (M → V)) : Prop where
  fixing_smul (G : T.Stretch) {w : M → D} : 𝒯.bundle.IsSmooth w → ∀ (s : ℝ) (x : M),
    𝒯.fixing G z.2 (fun y => 𝒯.inclusion (s • w y)) x =
      s • 𝒯.fixing G z.2 (fun y => 𝒯.inclusion (w y)) x
  continuous (l : Λ) {w : M → D} : 𝒯.bundle.IsSmooth w → ∀ x : M, Continuous fun s : ℝ =>
    𝒯.fixing (P.metric (z.1 + s • l)) z.2 (fun y => 𝒯.inclusion (w y)) x

/-- The map `S` is the equation with gauge fixing near `z`, together with the conditions, for the
variations of class `L²_2`; its values are sections of class `L²_1` of the bundle `F'`. -/
structure IsSecondSliceMap (P : Problem 𝒯 Λ Φ) (F' : MetricBundle T D) (z : Λ × (M → V))
    (S : Λ × 𝒯.bundle.secondJets → F'.jets × Φ) : Prop where
  continuous : Continuous S
  apply_eq (l : Λ) {J : 𝒯.bundle.secondJets} {w : M → D} : 𝒯.bundle.IsSecondJet J.1 w →
    (∀ᵐ x ∂T.volume, 𝒯.inclusion (F'.jetValue (S (l, J)).1 x) =
      P.sliceEquation (z.1 + l, z.2) (0, fun x => 𝒯.inclusion (w x)) x) ∧
    (S (l, J)).2 = P.condition (z.1 + l) (z.2 + fun x => 𝒯.inclusion (w x))

/-- The smooth map `Ψ` is the equation with gauge fixing near `z` for the variations of class
`L²_2`; its values are sections of class `L²_1` of the bundle `F'`. -/
structure IsSecondEquation (P : Problem 𝒯 Λ Φ) (F' : MetricBundle T D) (z : Λ × (M → V))
    (Ψ : Λ × 𝒯.bundle.secondJets → F'.jets) : Prop where
  contDiff : ContDiff ℝ ∞ Ψ
  coeFn_apply (l : Λ) {J : 𝒯.bundle.secondJets} {w : M → D} : 𝒯.bundle.IsSecondJet J.1 w →
    ∀ᵐ x ∂T.volume, 𝒯.inclusion (F'.jetValue (Ψ (l, J)) x) =
      P.sliceEquation (z.1 + l, z.2) (0, fun x => 𝒯.inclusion (w x)) x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **To first order** the metric of the gauge fixing is that of the centre. -/
theorem HasContinuousFixing.hasDerivAt {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)}
    (h : P.HasContinuousFixing z) (l : Λ) {w : M → D} (hw : 𝒯.bundle.IsSmooth w) {x : M} {q : V}
    (hq : HasDerivAt (fun s : ℝ =>
      P.sliceEquation z (s • (l, fun x => 𝒯.inclusion (w x))) x) q 0) :
    HasDerivAt (fun s : ℝ =>
      P.sliceEquation (z.1 + s • l, z.2) (0, fun x => 𝒯.inclusion (s • w x)) x) q 0 := by
  set g : ℝ → V := fun s => 𝒯.fixing (P.metric (z.1 + s • l)) z.2 (fun y => 𝒯.inclusion (w y)) x
  have h1 : HasDerivAt (fun s : ℝ => s • (g s - g 0)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h2 : (fun s => g s - g 0) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := (Asymptotics.isLittleO_one_iff
      ℝ).2 (tendsto_sub_nhds_zero_iff.2 ((h.continuous l hw x).tendsto 0))
    simpa using (Asymptotics.isBigO_refl (fun s : ℝ => s) (𝓝 0)).smul_isLittleO h2
  refine ((hq.add h1).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (add_zero q)
  have h3 : s • (fun y => 𝒯.inclusion (w y)) = fun y => 𝒯.inclusion (s • w y) :=
    funext fun y => (map_smul _ _ _).symm
  have h4 : g 0 = 𝒯.fixing (P.metric z.1) z.2 (fun y => 𝒯.inclusion (w y)) x := by
    simp only [g, zero_smul, add_zero]
  rw [P.sliceEquation_add]
  show _ = P.equation (z + (s • l, s • fun y => 𝒯.inclusion (w y))) x +
    𝒯.fixing (P.metric z.1) z.2 (s • fun y => 𝒯.inclusion (w y)) x + s • (g s - g 0)
  rw [h3, h.fixing_smul _ hw, h.fixing_smul _ hw, smul_sub, h4, add_assoc, add_sub_cancel]

/-- **The equation and the conditions** are one map of class `C²`. -/
theorem IsSecondEquation.exists_isSecondSliceMap {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)}
    {Ψ : Λ × 𝒯.bundle.secondJets → F'.jets} (h : P.IsSecondEquation F' z Ψ)
    (hP : 𝒯.IsCondition P.condition) (hz : 𝒯.IsField z.2) :
    ∃ S : Λ × 𝒯.bundle.secondJets → F'.jets × Φ, P.IsSecondSliceMap F' z S ∧ ContDiff ℝ 2 S := by
  obtain ⟨c, hc, hcP⟩ := hP.exists_contDiff hz
  have h1 : ContDiff ℝ 2 fun y : Λ × 𝒯.bundle.secondJets => c (z.1 + y.1, 𝒯.bundle.toJet y.2) :=
    hc.comp ((contDiff_const.add contDiff_fst).prodMk (𝒯.bundle.toJet.contDiff.comp contDiff_snd))
  have h2 := (h.contDiff.of_le (ENat.LEInfty.out : (2 : WithTop ℕ∞) ≤ ∞)).prodMk h1
  exact ⟨_, ⟨h2.continuous, fun l J w hJ => ⟨h.coeFn_apply l hJ, (hcP _ _ w hJ.fst).symm⟩⟩, h2⟩

namespace IsSecondSliceMap

variable {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)}
  {S S' : Λ × 𝒯.bundle.secondJets → F'.jets × Φ}

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- **The slice map is determined.** -/
theorem eq [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    (h : P.IsSecondSliceMap F' z S) (h' : P.IsSecondSliceMap F' z S') : S = S' := by
  refine funext fun ⟨l, J⟩ => ?_
  refine MetricBundle.secondJets_induction (P := fun J => S (l, J) = S' (l, J))
    (isClosed_eq (h.continuous.comp (by fun_prop)) (h'.continuous.comp (by fun_prop)))
    (fun J w _ hJ => ?_) J
  refine Prod.ext (F'.injective_jetValue (Lp.ext ?_))
    ((h.apply_eq l hJ).2.trans (h'.apply_eq l hJ).2.symm)
  filter_upwards [(h.apply_eq l hJ).1, (h'.apply_eq l hJ).1] with x h1 h2
  exact 𝒯.inclusion.injective (h1.trans h2.symm)

/-- The derivative of the slice map is that of the equation at almost every point. -/
theorem ae_fderiv_eq (h : P.IsSecondSliceMap F' z S)
    {L : Λ × 𝒯.bundle.secondJets →L[ℝ] F'.jets × Φ} (hS : HasFDerivAt S L 0) (l : Λ)
    {J : 𝒯.bundle.secondJets} {w : M → D} (hJ : 𝒯.bundle.IsSecondJet J.1 w) {f : M → V}
    (hf : ∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ =>
      P.sliceEquation (z.1 + s • l, z.2) (0, fun x => 𝒯.inclusion (s • w x)) x) (f x) 0) :
    ∀ᵐ x ∂T.volume, 𝒯.inclusion (F'.jetValue (L (l, J)).1 x) = f x :=
  ae_eq_of_hasDerivAt (F'.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_comp_smul hS (l, J)).fst) 𝒯.inclusion.toContinuousLinearMap
      (fun s => (h.apply_eq (s • l) (J := s • J) (hJ.smul s)).1) hf

/-- The derivative of the slice map in the directions of the fields. -/
theorem ae_fderiv_eq_of_field (h : P.IsSecondSliceMap F' z S)
    {L : Λ × 𝒯.bundle.secondJets →L[ℝ] F'.jets × Φ} (hS : HasFDerivAt S L 0)
    {J : 𝒯.bundle.secondJets} {w : M → D} (hJ : 𝒯.bundle.IsSecondJet J.1 w) {f : M → V}
    (hf : ∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ =>
      P.sliceEquation z (s • ((0 : Λ), fun x => 𝒯.inclusion (w x))) x) (f x) 0) :
    ∀ᵐ x ∂T.volume, 𝒯.inclusion (F'.jetValue (L (0, J)).1 x) = f x := by
  refine h.ae_fderiv_eq hS 0 hJ (hf.mono fun x hx => hx.congr_of_eventuallyEq (.of_forall fun s =>
    congrArg₂ (fun z y => P.sliceEquation z y x) (Prod.ext ?_ rfl)
      (Prod.ext (smul_zero s).symm (funext fun x => map_smul _ _ _))))
  exact (congrArg (z.1 + ·) (smul_zero s)).trans (add_zero _)

/-- **The derivative of the slice map** is the linearised problem. -/
theorem apply_fderiv (h : P.IsSecondSliceMap F' z S) (hz : P.HasContinuousFixing z)
    {L : Λ × 𝒯.bundle.secondJets →L[ℝ] F'.jets × Φ} (hS : HasFDerivAt S L 0)
    {L' : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL' : P.IsLinearization z L') (l : Λ)
    (J : 𝒯.bundle.secondJets) :
    (F'.jetValue (L (l, J)).1, (L (l, J)).2) = L' (l, 𝒯.bundle.toJet J) := by
  refine MetricBundle.secondJets_induction (P := fun J =>
    (F'.jetValue (L (l, J)).1, (L (l, J)).2) = L' (l, 𝒯.bundle.toJet J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  obtain ⟨h1, h2⟩ := hL' l (𝒯.bundle.toJet J) w hJ.fst
  refine Prod.ext (Lp.ext ?_) ?_
  · filter_upwards [h.ae_fderiv_eq hS l hJ
      (h1.mono fun x hx => hz.hasDerivAt l hJ.fst.isSmooth hx)] with x hx
    exact 𝒯.inclusion.injective hx
  · have hy (s : ℝ) : s • ((l, fun x => 𝒯.inclusion (w x)) : Λ × (M → V)) =
        (s • l, fun x => 𝒯.inclusion (s • w x)) :=
      Prod.ext rfl (funext fun x => (map_smul _ _ _).symm)
    simp only [hy] at h2
    exact (((ContinuousLinearMap.snd ℝ _ Φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_comp_smul hS (l, J))).congr_of_eventuallyEq (.of_forall fun s =>
        (h.apply_eq (s • l) (J := s • J) (hJ.smul s)).2.symm)).unique h2

end IsSecondSliceMap

end Problem

end FurtherProofs.InstantonKnot
