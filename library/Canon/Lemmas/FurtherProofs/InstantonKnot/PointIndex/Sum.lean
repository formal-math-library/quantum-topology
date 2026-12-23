/-
The index of two operators which are gauge equivalent off finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Charts
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Conjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.OfModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.ToModel
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# The change of the index at finitely many points

Let `w` be a section of a bundle of quaternions over a four-manifold with finitely many zeros, all
of them simple, which has norm one and bounded derivative off a compact set.  If conjugation by `w`
carries one Fredholm operator of the type of the deformation operator to another one far out, then
their indices differ by eight times the number of the zeros, counted with signs.  For near each zero
the operators can be exchanged with operators over a model, whose indices are known.

## Main results

* `FurtherProofs.InstantonKnot.PointCharts.isOuterField_cutConjugate`: conjugation by a section as
  a field off its zeros and over the models of its zeros.
* `FurtherProofs.InstantonKnot.QuaternionBundle.index_eq_add_sum`: the change of the index.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Module Filter MeasureTheory
open FurtherProofs.PropertyP (quaternionBasis neckLeft neckRight)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {w : M → ℍ[ℝ]}

namespace QuaternionBundle

omit [FiniteDimensional ℝ E] in
/-- Gauges carry conjugations to conjugations. -/
private theorem turn_mul_inv (k : T.Index) (x : M) (p : ℍ[ℝ]) :
    F.turn k x (w x * p * (w x)⁻¹) = F.read k w x * F.turn k x p * (F.read k w x)⁻¹ := by
  rw [F.turn_mul, F.turn_mul, F.turn_inv, MetricBundle.read]

theorem imaginaryForms_turn_conjugate (k : T.Index) (x : M) (a : ImaginaryForm 4) :
    F.imaginaryForms.turn k x (conjugate w x a) =
      conjugate (F.read k w) x (F.imaginaryForms.turn k x a) := by
  refine toForm.injective ?_
  have h (b : ImaginaryForm 4) : toForm (F.imaginaryForms.turn k x b) =
      F.forms.turn k x (toForm b) := rfl
  rw [toForm_conjugate, h, h, toForm_conjugate]
  ext i : 1
  simp only [MetricBundle.forms_turn_apply, PropertyP.twistForm_apply, turn_mul_inv,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem imaginaryValues_turn_conjugate (k : T.Index) (x : M) (a : ImaginaryForm 4) :
    F.imaginaryValues.turn k x (conjugate w x a) =
      conjugate (F.read k w) x (F.imaginaryValues.turn k x a) := by
  refine toForm.injective ?_
  have h (b : ImaginaryForm 4) : toForm (F.imaginaryValues.turn k x b) =
      F.values.turn k x (toForm b) := rfl
  rw [toForm_conjugate, h, h, toForm_conjugate]
  ext i : 1
  simp only [MetricBundle.values, MetricBundle.tensor_turn_apply, PropertyP.twistForm_apply,
    turn_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

end QuaternionBundle

/-- Conjugation only depends on the value of the section. -/
private theorem conjugate_congr {M N : Type*} {u : M → ℍ[ℝ]} {v : N → ℍ[ℝ]} {x : M} {y : N}
    (h : u x = v y) : conjugate u x = conjugate v y := by
  refine ContinuousLinearMap.ext fun a => toForm.injective ?_
  rw [toForm_conjugate, toForm_conjugate]
  ext i : 1
  simp [h]

/-- Conjugation and its inverse, both cut off. -/
theorem cutConjugate_cutConjugate {M : Type*} {ψ : M → ℝ} {u : M → ℍ[ℝ]} {x : M}
    (h : u x = 0 → ψ x = 0) (a : ImaginaryForm 4) :
    cutConjugate ψ (fun y => (u y)⁻¹) x (cutConjugate ψ u x a) = ψ x ^ 2 • a ∧
      cutConjugate ψ u x (cutConjugate ψ (fun y => (u y)⁻¹) x a) = ψ x ^ 2 • a := by
  by_cases h0 : u x = 0
  · simp [cutConjugate, h h0]
  · constructor
    all_goals
      refine toForm.injective ?_
      simp only [cutConjugate, smul_apply, map_smul, toForm_conjugate]
      ext i : 1
      simp [h0, mul_assoc, sq, smul_smul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace X] [BorelSpace X]

/-- Conjugation by a section off its zeros and near the zeros. -/
theorem PointCharts.isOuterField_cutConjugate {P : PointCharts T X {x // w x = 0}}
    [Fintype {x // w x = 0}] {V : MetricBundle T (ImaginaryForm 4)}
    (hV : ∀ w : M → ℍ[ℝ], ∀ k x a,
      V.turn k x (conjugate w x a) = conjugate (F.read k w) x (V.turn k x a))
    {r : X → ℝ} {u : {x // w x = 0} → X → ℍ[ℝ]} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ p y, P.cutoff p y = innerCut δ (r y)) (hn : ∀ p y, ‖u p y‖ = r y)
    (hx : ∀ x, (∀ p, ∀ y ∈ (P.chart p).source, (P.chart p y : M) ≠ x) → δ ≤ ‖w x‖)
    (hu : ∀ p, ∀ y ∈ (P.chart p).source, F.read (P.index p) w (P.chart p y) = u p y)
    (h1 : MemLp (cutConjugate (fun x => outerCut δ ‖w x‖) w) ∞ T.volume)
    (h2 : MemLp (cutConjugate (fun x => outerCut δ ‖w x‖) fun x => (w x)⁻¹) ∞ T.volume)
    (h3 : ∀ p, MemLp (cutConjugate (fun y => outerCut δ (r y)) (u p)) ∞
      (frameVolume (P.frame p)))
    (h4 : ∀ p, MemLp (cutConjugate (fun y => outerCut δ (r y)) fun y => (u p y)⁻¹) ∞
      (frameVolume (P.frame p))) :
    P.IsOuterField V (cutConjugate (fun x => outerCut δ ‖w x‖) w)
      (cutConjugate (fun x => outerCut δ ‖w x‖) fun x => (w x)⁻¹)
      (fun p => cutConjugate (fun y => outerCut δ (r y)) (u p))
      (fun p => cutConjugate (fun y => outerCut δ (r y)) fun y => (u p y)⁻¹) := by
  have hz {t : ℝ} {q : ℍ[ℝ]} (ht : ‖q‖ = t) (h : q = 0) : outerCut δ t = 0 := by
    rw [← ht, h, norm_zero]
    exact outerCut_eq_zero hδ le_rfl (by positivity)
  have hr {p y} (hy : y ∈ (P.chart p).source) : ‖w (P.chart p y)‖ = r y := by
    rw [← hn p y, ← hu p y hy, MetricBundle.read, LinearIsometryEquiv.norm_map]
  have hsum (x : M) (a : ImaginaryForm 4) :
      ∑ p, P.spread p x ^ 2 • a = innerCut δ ‖w x‖ ^ 2 • a := by
    by_cases h : ∃ p, ∃ y ∈ (P.chart p).source, (P.chart p y : M) = x
    · obtain ⟨p, y, hy, rfl⟩ := h
      rw [Finset.sum_eq_single p, P.spread_chart hy, hc, hr hy]
      · intro q _ hq
        rw [P.spread_eq_zero fun y' hy' => P.ne hq y' hy' y hy, zero_pow two_ne_zero, zero_smul]
      · simp
    · push Not at h
      rw [innerCut_eq_zero hδ (by linarith [hx x h]), Finset.sum_eq_zero]
      · simp
      · intro p _
        rw [P.spread_eq_zero (h p), zero_pow two_ne_zero, zero_smul]
  refine ⟨h1, h2, h3, h4, fun x a => ?_, fun x a => ?_, fun p y a => ?_, fun p y a => ?_,
    fun p y a hy => ?_, fun p y a hy => ?_⟩
  · rw [hsum, (cutConjugate_cutConjugate (ψ := fun x => outerCut δ ‖w x‖) (hz rfl) a).1,
      ← add_smul, outerCut_sq_add, one_smul]
  · rw [hsum, (cutConjugate_cutConjugate (ψ := fun x => outerCut δ ‖w x‖) (hz rfl) a).2,
      ← add_smul, outerCut_sq_add, one_smul]
  · rw [hc, (cutConjugate_cutConjugate (ψ := fun y => outerCut δ (r y)) (hz (hn p y)) a).1,
      ← add_smul, outerCut_sq_add, one_smul]
  · rw [hc, (cutConjugate_cutConjugate (ψ := fun y => outerCut δ (r y)) (hz (hn p y)) a).2,
      ← add_smul, outerCut_sq_add, one_smul]
  · simp only [cutConjugate, smul_apply, map_smul, hV, hr hy]
    rw [conjugate_congr (hu p y hy)]
  · simp only [cutConjugate, smul_apply, map_smul, hV, hr hy]
    rw [conjugate_congr (v := fun y => (u p y)⁻¹) (y := y)]
    rw [MetricBundle.read, F.turn_inv, ← hu p y hy, MetricBundle.read]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The model space of a boundaryless four-manifold. -/
private theorem exists_diffeomorph [I.Boundaryless] (hE : finrank ℝ E = 4) :
    Nonempty (H ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) := by
  have L : E ≃L[ℝ] ℍ[ℝ] := .ofFinrankEq (hE.trans Quaternion.finrank_eq_four.symm)
  refine ⟨⟨I.toHomeomorph.toEquiv.trans L.toEquiv, ?_, ?_⟩⟩
  · exact L.contDiff.contMDiff.comp I.contMDiff
  · have h : ContMDiff 𝓘(ℝ, E) I ∞ I.symm := by
      have h := I.contMDiffOn_symm (n := ∞)
      rwa [I.range_eq_univ, contMDiffOn_univ] at h
    exact h.comp L.symm.contDiff.contMDiff

/-- **The change of the index at finitely many points.** -/
theorem QuaternionBundle.index_eq_add_sum [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (hE : finrank ℝ E = 4) (hw : F.IsSmooth w) (hr : ∀ x, F.IsRegularAt w x)
    (hfin : {x | w x = 0}.Finite) {L : Set M} (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1)
    {C : ℝ} (hC : ∀ x ∉ L, ∀ i, ‖F.deriv i w x‖ ≤ C)
    {A B : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hA : F.imaginaryForms.IsLowerTerm (A - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hB : F.imaginaryForms.IsLowerTerm (B - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hA' : IsFredholm A) (hB' : IsFredholm B) (h : F.IsConjugateFar w B A) :
    B.toLinearMap.index = A.toLinearMap.index +
      8 * ∑ x ∈ hfin.toFinset,
        (SignType.sign (quaternionBasis.det fun l => F.deriv l w x) : ℤ) := by
  obtain ⟨Λ⟩ := exists_diffeomorph (I := I) hE
  borelize H
  have := I.toHomeomorph.symm.t2Space
  have := I.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have : BoundarylessManifold I M := inferInstance
  have : Fintype {x // w x = 0} := hfin.fintype
  obtain ⟨P, u, O, δ, hδ, hδ1, hc, hx, hP⟩ := F.exists_pointCharts Λ hE hw hr hfin hL hwL
  have hn (p y) : ‖u p y‖ = ‖Λ y‖ := by
    obtain ⟨h1, -⟩ | ⟨h1, -⟩ := (hP p).2.2.2
    · rw [h1]
    · rw [h1, norm_star]
  have hψ' : ContMDiff I 𝓘(ℝ) ∞ fun y => outerCut δ ‖Λ y‖ :=
    contMDiff_outerCut ((contDiff_norm_sq ℝ).contMDiff.comp Λ.contMDiff) δ
  have hψ : ContMDiff I 𝓘(ℝ) ∞ fun x => outerCut δ ‖w x‖ :=
    contMDiff_outerCut ((hw.contMDiff_inner hw).congr fun x => (real_inner_self_eq_norm_sq _).symm)
      δ
  choose β₀ β₁ m₀ m₁ hY hY' hD₀ hD₁ hind hfor hback using fun p =>
    exists_pointModel (he := P.isLocalFrameOn_frame p) Λ (hP p).2.1 (hP p).2.2.1
      (s := (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℤ)) (u := u p)
      ((hP p).2.2.2.imp (fun h => ⟨h.1, by rw [h.2]; rfl⟩) fun h => ⟨h.1, by rw [h.2]; rfl⟩)
      hψ' (eventually_outerCut_eq_zero hδ Λ.continuous.norm (fun _ => norm_nonneg _) (by simp))
      (hasCompactSupport_one_sub_outerCut hδ <| by
        have h := Λ.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (0 : ℍ[ℝ]) (4 / 5 * δ))
        refine (congrArg IsCompact (Set.ext fun y => ?_)).mp h
        exact mem_closedBall_zero_iff)
  obtain ⟨hZ, hZ', hout, hout'⟩ := exists_carries_cutConjugate hw hL hwL hC hA hB h hψ
    (fun x hx => eventually_outerCut_eq_zero hδ hw.continuous_norm (fun _ => norm_nonneg _)
      (norm_eq_zero.2 hx)) (hasCompactSupport_one_sub_outerCut hδ <|
      hL.of_isClosed_subset (isClosed_le hw.continuous_norm continuous_const) fun x hx =>
        by_contra fun hxL => by
          have h : ‖w x‖ ≤ 4 / 5 * δ := hx
          rw [hwL x hxL] at h
          linarith)
  have hF := PointCharts.isOuterField_cutConjugate (V := F.imaginaryForms)
    (fun w => F.imaginaryForms_turn_conjugate (w := w)) hδ hc hn hx (fun p => (hP p).1) hZ hZ' hY
    hY'
  have hF' := PointCharts.isOuterField_cutConjugate (V := F.imaginaryValues)
    (fun w => F.imaginaryValues_turn_conjugate (w := w)) hδ hc hn hx (fun p => (hP p).1) hZ hZ' hY
    hY'
  have hcs (p) : CompleteSpace (frameSobolevJets (ImaginaryForm 4) (P.isLocalFrameOn_frame p)) :=
    completeSpace_frameSobolevJets _
  have key := PointExchange.index_add_sum (PointCharts.exchange hF) (PointCharts.exchange hF')
    F.imaginaryForms.injective_jetValue
    (fun p => PropertyP.injective_jetValue (P.isLocalFrameOn_frame p)) hB' hD₀ hA' hD₁ hout hout'
    (fun p => carries_toModel (P.isFrameIdentification p) F.isParallelSymbol_imaginarySymbol
      (P.isBoundedCutoff p) (P.hasCompactSupport_cutoff p) (P.tsupport_subset p) hB (m₁ p))
    (fun p => carries_ofModel (P.isFrameIdentification p) F.isParallelSymbol_imaginarySymbol
      (P.isBoundedCutoff p) (P.hasCompactSupport_cutoff p) (P.tsupport_subset p) hA (m₀ p))
    hfor hback
  simp only [hind, Finset.sum_add_distrib, ← Finset.mul_sum] at key
  rw [Finset.sum_subtype hfin.toFinset (p := fun x => w x = 0) (by simp)
    fun x => (SignType.sign (quaternionBasis.det fun l => F.deriv l w x) : ℤ)]
  linarith

end FurtherProofs.InstantonKnot
