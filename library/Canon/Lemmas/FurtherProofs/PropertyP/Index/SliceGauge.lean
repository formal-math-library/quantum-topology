/-
Gauge transformations and the operators on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TwistedFlow

/-!
# Gauge transformations on the slices

Conjugation by a gauge transformation, which is twisted up to sign, carries the operator on the
slices with a connection to that with the transformed connection.  So the spectral flow between them
is twice the degree of the gauge transformation.

## Main results

* `FurtherProofs.PropertyP.exists_intertwines_gaugeTransform`: the conjugation.
* `FurtherProofs.PropertyP.boundedFlow_connectionTerm`: the flow.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

section Hilbert

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗]

/-- Perturbations one after the other. -/
theorem boundedFlow_perturbed {j T : X →L[ℝ] 𝓗} {K L L' : 𝓗 →L[ℝ] 𝓗} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗}
    {c : ℝ} (hU : Intertwines j (perturbed j (perturbed j T K) L) j
      (perturbed j (perturbed j T K) L') U 0)
    (h : Intertwines j (perturbed j T (K + L)) j (perturbed j T (K + L')) U 0 →
      (boundedFlow j T (K + L') (K + L) : ℝ) = c) :
    (boundedFlow j (perturbed j T K) L' L : ℝ) = c := by
  have h1 : ∀ L, perturbed j (perturbed j T K) L = perturbed j T (K + L) := fun L =>
    ContinuousLinearMap.ext fun _ => add_assoc _ _ _
  rw [h1, h1] at hU
  rw [← h hU]
  refine congrArg Int.cast (segmentFlow_congr j fun t => ?_)
  rw [h1]
  congr 1
  simp only [AffineMap.lineMap_apply_module']
  module

end Hilbert

section Field

variable {X G V : Type*} [MeasurableSpace X] [Group G] [MulAction G X] {μ : Measure X}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {S S' : X → V →L[ℝ] V}

/-- A field of isometries acts by isometries on twisted functions. -/
theorem exists_isometry_twistedField (hS : MemLp S ∞ μ) (hS' : MemLp S' ∞ μ)
    (h : IsTwistedField S r V₀ r V₀) (h' : IsTwistedField S' r V₀ r V₀)
    (hn : ∀ x v, ‖S x v‖ = ‖v‖) (hi : ∀ x v, S x (S' x v) = v) :
    ∃ U : ↥(twistedLp r V₀ 2 μ) ≃ₗᵢ[ℝ] ↥(twistedLp r V₀ 2 μ),
      ∀ w, U w = twistedField μ S hS h w := by
  let T : ↥(twistedLp r V₀ 2 μ) →L[ℝ] ↥(twistedLp r V₀ 2 μ) := twistedField μ S hS h
  let L : ↥(twistedLp r V₀ 2 μ) →ₗᵢ[ℝ] ↥(twistedLp r V₀ 2 μ) :=
    { toLinearMap := T.toLinearMap
      norm_map' := fun w => by
        show ‖fieldMulL μ S hS w.1‖ = ‖w.1‖
        rw [Lp.norm_def, Lp.norm_def]
        refine congrArg _ (eLpNorm_congr_norm_ae ?_)
        filter_upwards [coeFn_fieldMulL hS w.1] with x h1
        rw [h1, hn] }
  refine ⟨LinearIsometryEquiv.ofSurjective L fun w => ⟨twistedField μ S' hS' h' w,
    Subtype.ext (Lp.ext ?_)⟩, fun w => rfl⟩
  filter_upwards [coeFn_twistedField hS h (twistedField μ S' hS' h' w),
    coeFn_twistedField hS' h' w] with x h1 h2
  refine h1.trans ?_
  rw [h2, hi]

end Field

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- The operator on the slices on jets. -/
theorem coeFn_sliceOperator_jet (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (A : TwistedJets (twistForm q) imaginaryForms hf) :
    (sliceOperator ht' hf A).1 =ᵐ[frameVolume f] fun y => ∑ l, sliceSymbol l ((A.1.1 y).2 l) +
      (halfField hf sliceSymbol y + sliceField hf y) (A.1.1 y).1 := by
  have h1 := coeFn_twistedOperator ht' (isTwistedSymbol_sliceSymbol ht')
    (memLp_top_halfField hf sliceSymbol)
    (isTwistedField_halfField ht' (isTwistedSymbol_sliceSymbol ht') hf) A
  filter_upwards [Lp.coeFn_add (twistedDirac ht' (isTwistedSymbol_sliceSymbol ht') hf A).1
    (fieldMulL (frameVolume f) (sliceField hf) (memLp_top_sliceField hf)
      (jetValue hf FormSpace A.1)), h1,
    coeFn_fieldMulL (memLp_top_sliceField hf) (jetValue hf FormSpace A.1),
    coeFn_jetValue hf A.1] with y h2 h3 h4 h5
  refine h2.trans ?_
  rw [Pi.add_apply, h4, h5]
  refine (congrArg (· + _) h3).trans ?_
  rw [add_apply, add_assoc]

omit [BoundarylessManifold J N] [T2Space N] [Fintype G] in
/-- The term of a connection is the multiplication by a field. -/
theorem coeFn_connectionTerm (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    {β : Fin 3 → N → ℍ[ℝ]} (hβ : IsConnection J q β)
    (w : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) :
    (connectionTerm ht' hf hβ w).1 =ᵐ[frameVolume f] fun y => sliceBracket β y (w.1 y) :=
  coeFn_twistedField (hβ.memLp_top_sliceBracket hf) (hβ.isTwistedField_sliceBracket ht'.ne_zero) w

/-- The operator on the slices with multiplication by a field on jets. -/
theorem coeFn_perturbed_sliceOperator (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))}
    {k : N → FormSpace →L[ℝ] FormSpace}
    (hK : ∀ w, (K w).1 =ᵐ[frameVolume f] fun y => k y (w.1 y))
    (A : TwistedJets (twistForm q) imaginaryForms hf) :
    (perturbed (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf) K A).1
      =ᵐ[frameVolume f] fun y => ∑ l, sliceSymbol l ((A.1.1 y).2 l) +
        (halfField hf sliceSymbol y + sliceField hf y) (A.1.1 y).1 + k y (A.1.1 y).1 := by
  filter_upwards [coeFn_sliceOperator_jet ht' hf A, coeFn_jetValue hf A.1,
    hK (twistedValue (twistForm q) imaginaryForms hf A),
    Lp.coeFn_add (sliceOperator ht' hf A).1 (K (twistedValue (twistForm q) imaginaryForms hf A)).1]
    with y h1 h2 h3 h4
  refine h4.trans ?_
  rw [Pi.add_apply, h1]
  refine congrArg (_ + ·) (h3.trans ?_)
  exact congrArg (k y) h2

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] in
/-- Smooth fields on a closed manifold are bounded with their derivatives. -/
theorem isBoundedField_of_compactSpace {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hf : IsLocalFrameOn J E' ∞ f univ) {S : N → V →L[ℝ] V}
    (hS : ContMDiff J 𝓘(ℝ, V →L[ℝ] V) ∞ S) : IsBoundedField f S := by
  have hd : ∀ i, Continuous (frameDeriv f i S) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i).continuous hS (by simp)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuous.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pi hd).continuousOn
  exact ⟨hS, max C D, fun y => ⟨(hC y (mem_univ y)).trans (le_max_left _ _), fun i =>
    (norm_le_pi_norm (fun i => frameDeriv f i S y) i).trans
      ((hD y (mem_univ y)).trans (le_max_right _ _))⟩⟩

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- The parts of order zero have real coefficients. -/
theorem sliceField_mapForm (hf : IsLocalFrameOn J E' ∞ f univ) (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (y : N)
    (v : FormSpace) : (halfField hf sliceSymbol y + sliceField hf y) (mapForm L v) =
      mapForm L ((halfField hf sliceSymbol y + sliceField hf y) v) := by
  rw [sliceField, add_sub_cancel, deformationPotential_cylinderFrame hf,
    deformationPotential_cylinderFrame hf]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The bracket with a connection on a slice in terms of the symbol. -/
theorem sliceBracket_eq_sum {N : Type*} (β : Fin 3 → N → ℍ[ℝ]) (y : N) (v : FormSpace) :
    sliceBracket β y v = ∑ l, sliceSymbol l (mapForm (bracketWith (β l y)) v) := by
  have h1 : mapForm (bracketWith (toForm (Fin.cons 0 β) y 0)) v = 0 := by
    ext i : 1
    simp [toForm]
  rw [sliceBracket, formBracket_eq_sum, Fin.sum_univ_succ, h1, map_zero, zero_add]
  rfl

section Gauge

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {g : N → ℍ[ℝ]}
  {β β' : Fin 3 → N → ℍ[ℝ]}

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The derivative of the conjugation by a gauge transformation. -/
theorem frameDeriv_conjugation (hg : g ∈ InstantonFloer.Closed.gaugeGroup N) (l : Fin 3) (y : N)
    (v : FormSpace) : frameDeriv e.toFun l (fun y => componentMap
      (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))) y v =
        mapForm (bracketWith (frameDeriv e.toFun l g y * star (g y))) (componentMap
          (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v) := by
  have hd := hg.1.mdifferentiableAt (x := y) (by simp)
  have hd' := (star_mem_gaugeGroup hg).1.mdifferentiableAt (x := y) (by simp)
  have h1 : frameDeriv e.toFun l (fun y => g y * star (g y)) y = 0 := by
    simp only [mul_star_of_mem_gaugeGroup hg, frameDeriv_fun_const]
  rw [frameDeriv_fun_mul e.toFun l hd hd'] at h1
  ext i : 1
  have h2 := frameDeriv_clm_apply (e := e.toFun) (i := l) (PiLp.proj (𝕜 := ℝ) 2
    (fun _ : Fin 4 => ℍ[ℝ]) i ∘L ContinuousLinearMap.apply ℝ FormSpace v)
      ((isGaugeField_slice hg).smooth.mdifferentiableAt (x := y) (by simp))
  have h3 : frameDeriv e.toFun l (fun y => g y * v i) y = frameDeriv e.toFun l g y * v i :=
    frameDeriv_clm_apply e.toFun l ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (v i)) hd
  have h4 : frameDeriv e.toFun l (fun y => g y * v i * star (g y)) y =
      g y * v i * frameDeriv e.toFun l (fun y => star (g y)) y +
        frameDeriv e.toFun l (fun y => g y * v i) y * star (g y) :=
    frameDeriv_fun_mul e.toFun l ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (v i)
      |>.contMDiff.comp hg.1 |>.mdifferentiableAt (by simp)) hd'
  refine h2.symm.trans (h4.trans ?_)
  have h5 : frameDeriv e.toFun l (fun y => star (g y)) y =
      -(star (g y) * frameDeriv e.toFun l g y * star (g y)) := by
    have h6 := congrArg (star (g y) * ·) (eq_neg_of_add_eq_zero_left h1)
    simp only [mul_neg, ← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul] at h6
    exact h6
  have h6 : ∀ w : ℍ[ℝ], star (g y) * (g y * w) = w := fun w => by
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  rw [h3, h5]
  simp only [mapForm_apply, componentMap_apply, ContinuousLinearMap.mulLeftRight_apply,
    bracketWith_apply, mul_assoc, h6]
  noncomm_ring

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [Fintype G] in
/-- The conjugation and its inverse preserve twisted functions. -/
theorem isTwistedField_conjugation (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x)) :
    IsTwistedField (fun y => componentMap
        (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms ∧
    IsTwistedField (fun y => componentMap
        (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g y)) (g y))) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms := by
  have h1 : ∀ y, Function.Injective
      (componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))) := fun y =>
    (injective_iff_map_eq_zero _).2 fun w hw => by
      rw [← norm_eq_zero, ← (isGaugeField_slice hg).norm_map y w, hw, norm_zero]
  refine ⟨⟨fun y v hv i => ?_, conjugation_smul hg hgq⟩, ⟨fun y v hv i => ?_, fun c y v => ?_⟩⟩
  · rw [componentMap_apply, ContinuousLinearMap.mulLeftRight_apply, re_mul_comm, ← mul_assoc,
      star_mul_of_mem_gaugeGroup hg, one_mul, hv i]
  · rw [componentMap_apply, ContinuousLinearMap.mulLeftRight_apply, re_mul_comm, ← mul_assoc,
      mul_star_of_mem_gaugeGroup hg, one_mul, hv i]
  · refine h1 (c • y) ?_
    rw [(isGaugeField_slice hg).apply_inv, conjugation_smul hg hgq,
      (isGaugeField_slice hg).apply_inv]

variable (e) in
omit [MeasurableSpace N] [BorelSpace N] in
/-- The operator on the slices and a conjugation at a point. -/
theorem conjugation_jet (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hββ' : β = gaugeTransform e.toFun g β') (y : N) (v : FormSpace) (w : Fin 3 → FormSpace) :
    ∑ l, sliceSymbol l (componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))
          (w l) + frameDeriv e.toFun l (fun y => componentMap
            (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))) y v) +
        (halfField e.isFrame sliceSymbol y + sliceField e.isFrame y)
          (componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v) +
        sliceBracket β' y (componentMap
          (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v) =
      componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))
        (∑ l, sliceSymbol l (w l) + (halfField e.isFrame sliceSymbol y + sliceField e.isFrame y) v +
          sliceBracket β y v) := by
  have hm : ∀ v, componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v =
      mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v := fun v => by
    ext i : 1
    simp
  have h1 : ∀ w : ℍ[ℝ], star (g y) * (g y * w) = w := fun w => by
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  have h2 : ∀ w : ℍ[ℝ], g y * (star (g y) * w) = w := fun w => by
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  have h3 : (g y)⁻¹ = star (g y) :=
    inv_eq_of_mul_eq_one_right (mul_star_of_mem_gaugeGroup hg y)
  have h5 : ∀ l v, mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y)))
      (mapForm (bracketWith (β l y)) v) = mapForm (bracketWith
        (frameDeriv e.toFun l g y * star (g y)))
          (mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v) +
        mapForm (bracketWith (β' l y))
          (mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) v) := fun l v => by
    ext i : 1
    simp only [hββ', gaugeTransform, mapForm_apply, PiLp.add_apply, bracketWith_apply,
      ContinuousLinearMap.mulLeftRight_apply, h3, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h1,
      h2, mul_star_of_mem_gaugeGroup hg, mul_one]
    abel
  have h6 : ∀ l (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v, sliceSymbol l (mapForm L v) =
      mapForm L (sliceSymbol l v) := fun l L v => deformationSymbol_mapForm L l.succ v
  have h7 := sliceField_mapForm e.isFrame
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g y) (star (g y))) y v
  set P := halfField e.isFrame sliceSymbol y + sliceField e.isFrame y
  simp only [frameDeriv_conjugation hg, hm, map_add, sliceBracket_eq_sum, map_sum,
    Finset.sum_add_distrib, ← h6, h5, h7]
  abel

/-- **A field of isometries which carries the operators on the slices along.** -/
theorem exists_intertwines_field {F F' k k' : N → FormSpace →L[ℝ] FormSpace}
    {K K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))} (ht : IsTwist e.toFun q)
    (hG : IsGaugeField (I := 𝓡 3) sliceSymbol F F')
    (hF : IsTwistedField F (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hF' : IsTwistedField F' (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hK : ∀ w, (K w).1 =ᵐ[frameVolume e.toFun] fun y => k y (w.1 y))
    (hK' : ∀ w, (K' w).1 =ᵐ[frameVolume e.toFun] fun y => k' y (w.1 y))
    (hjet : ∀ (y : N) (v : FormSpace) (w : Fin 3 → FormSpace),
      ∑ l, sliceSymbol l (F y (w l) + frameDeriv e.toFun l F y v) +
        (halfField e.isFrame sliceSymbol y + sliceField e.isFrame y) (F y v) + k' y (F y v) =
          F y (∑ l, sliceSymbol l (w l) +
            (halfField e.isFrame sliceSymbol y + sliceField e.isFrame y) v + k y v)) :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)),
      (∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
        F x (w.1 x)) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) K)
        (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) K') U 0 := by
  have hb := isBoundedField_of_compactSpace e.isFrame hG.smooth
  have hb' := isBoundedField_of_compactSpace e.isFrame hG.smooth'
  obtain ⟨U, hU⟩ := exists_isometry_twistedField hb.memLp_top hb'.memLp_top hF hF' hG.norm_map
    hG.apply_inv
  have hU' : ∀ w, (U w).1 =ᵐ[frameVolume e.toFun] fun x => F x (w.1 x) := fun w => by
    rw [hU]
    exact coeFn_twistedField hb.memLp_top hF w
  have hj : ∀ {S : N → FormSpace →L[ℝ] FormSpace} (hS : IsBoundedField e.toFun S)
      (hSr : IsTwistedField S (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
      (a : ↥(twistedJets (twistForm q) imaginaryForms e.isFrame)),
      ∃ a' : ↥(twistedJets (twistForm q) imaginaryForms e.isFrame),
        a'.1.1 =ᵐ[frameVolume e.toFun] fun y => (S y (a.1.1 y).1, fun i =>
          S y ((a.1.1 y).2 i) + frameDeriv e.toFun i S y (a.1.1 y).1) := fun hS hSr a =>
    ⟨_, coeFn_twistedJetMul e.isFrame ht hS hSr a⟩
  have hv : ∀ a : ↥(twistedJets (twistForm q) imaginaryForms e.isFrame),
      (twistedValue (twistForm q) imaginaryForms e.isFrame a).1 =ᵐ[frameVolume e.toFun]
        fun y => (a.1.1 y).1 := fun a => coeFn_jetValue e.isFrame a.1
  refine ⟨U, hU', fun (a : ↥(twistedJets (twistForm q) imaginaryForms e.isFrame)) => ?_,
    fun (a : ↥(twistedJets (twistForm q) imaginaryForms e.isFrame)) => ?_⟩
  · obtain ⟨a', ha'⟩ := hj hb hF a
    refine ⟨a', Subtype.ext (Lp.ext ?_), Subtype.ext (Lp.ext ?_)⟩
    · filter_upwards [hv a', ha', hv a,
        hU' (twistedValue (twistForm q) imaginaryForms e.isFrame a)] with y h1 h2 h3 h4
      refine h1.trans (Eq.trans ?_ (h4.trans (congrArg (F y) h3)).symm)
      rw [h2]
    · rw [_root_.zero_apply, add_zero]
      filter_upwards [coeFn_perturbed_sliceOperator ht e.isFrame hK' a', ha',
        coeFn_perturbed_sliceOperator ht e.isFrame hK a,
        hU' (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) K a)] with y h1 h2 h3 h4
      have h5 := hjet y (a.1.1 y).1 (a.1.1 y).2
      rw [h2] at h1
      exact h1.trans (h5.trans (h4.trans (congrArg (F y) h3)).symm)
  · obtain ⟨a', ha'⟩ := hj hb' hF' a
    refine ⟨a', Subtype.ext (Lp.ext ?_)⟩
    filter_upwards [hv a', ha', hv a,
      hU' (twistedValue (twistForm q) imaginaryForms e.isFrame a')] with y h1 h2 h3 h4
    rw [h2] at h1
    exact h3.trans ((hG.apply_inv y (a.1.1 y).1).symm.trans (h4.trans (congrArg (F y) h1)).symm)

/-- **Conjugation by a gauge transformation carries the operators on the slices along.** -/
theorem exists_intertwines_gaugeTransform (ht : IsTwist e.toFun q)
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x))
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β = gaugeTransform e.toFun g β') :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)),
      (∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
        componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))) (w.1 x)) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) (connectionTerm ht e.isFrame hβ))
        (twistedValue (twistForm q) imaginaryForms e.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
          (sliceOperator ht e.isFrame) (connectionTerm ht e.isFrame hβ')) U 0 :=
  exists_intertwines_field ht (isGaugeField_slice hg) (isTwistedField_conjugation hg hgq).1
    (isTwistedField_conjugation hg hgq).2 (coeFn_connectionTerm ht e.isFrame hβ)
    (coeFn_connectionTerm ht e.isFrame hβ') (conjugation_jet e hg hββ')

/-- **The flow on the slices from a connection to its transform** is twice the degree. -/
theorem boundedFlow_connectionTerm (ht : IsTwist e.toFun q) {a b : G} {f f' : N → ℍ[ℝ]}
    (hf : IsOddPair a b f f') (hg : g ∈ InstantonFloer.Closed.gaugeGroup N)
    (hgq : ∀ (c : G) (x : N), g (c • x) * q c = q c * g x ∨ g (c • x) * q c = -(q c * g x))
    (hβ : IsConnection (𝓡 3) q β) (hβ' : IsConnection (𝓡 3) q β')
    (hββ' : β = gaugeTransform e.toFun g β') :
    (boundedFlow (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      (connectionTerm ht e.isFrame hβ') (connectionTerm ht e.isFrame hβ) : ℝ) =
        2 * gaugeDegree e g := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_gaugeTransform ht hg hgq hβ hβ' hββ'
  have hL := twistedField_mem_symmOps (memLp_top_sliceField e.isFrame)
    (isTwistedField_sliceField ht e.isFrame) (inner_sliceField e.isFrame)
  exact boundedFlow_perturbed hi (boundedFlow_twistedDirac ht hf hg hgq
    (add_mem_symmOps hL (connectionTerm_mem_symmOps ht e.isFrame hβ))
    (add_mem_symmOps hL (connectionTerm_mem_symmOps ht e.isFrame hβ')) hU)

end Gauge

end FurtherProofs.PropertyP
