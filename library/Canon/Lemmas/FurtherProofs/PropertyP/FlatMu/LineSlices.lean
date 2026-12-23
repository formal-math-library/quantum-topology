/-
Functions on the product of the line with a three-manifold, as paths of functions on the slices.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermOperator
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.SlicePath

/-!
# Forms on a product with the line as paths

A smooth form with compact support on the product of the line with a closed three-manifold is a path
of forms on the slices, and these lie in the domain of the operator on the slices.

## Main definitions

* `FurtherProofs.PropertyP.connectionOperator ht hf hB`: the operator on the slices at the
  connection `B`.
* `FurtherProofs.PropertyP.IsSlicePath S j w u`: the path `u` consists of the slices of `w`.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.inner_eq_integral`: inner products.
* `FurtherProofs.PropertyP.IsProductPart.exists_isLinePath`: the path of a form.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

section Path

variable {N : Type*} [TopologicalSpace N] [CompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure N} [IsFiniteMeasure μ] {p : Submodule ℝ (Lp V 2 μ)} {u : ℝ → p}

omit [CompleteSpace V] in
/-- A path of functions which is jointly continuous is continuous. -/
theorem continuous_of_slices (v : C(ℝ × N, V)) (hu : ∀ t, (u t).1 =ᵐ[μ] fun y => v (t, y)) :
    Continuous u := by
  refine continuous_induced_rng.2 (((ContinuousMap.toLp (E := V) 2 μ ℝ).continuous.comp
    (continuous_slicePath v)).congr fun t => ?_)
  exact Lp.ext ((ContinuousMap.coeFn_toLp μ (slicePath v t)).trans (hu t).symm)

/-- A path of functions which is continuously differentiable in the time is differentiable. -/
theorem exists_hasDerivAt_of_slices (hp : IsClosed (p : Set (Lp V 2 μ))) {v v' : C(ℝ × N, V)}
    (h : ∀ t y, HasDerivAt (fun s => v (s, y)) (v' (t, y)) t)
    (hu : ∀ t, (u t).1 =ᵐ[μ] fun y => v (t, y)) :
    ∃ u' : ℝ → p, (∀ t, HasDerivAt u (u' t) t) ∧ ∀ t, (u' t).1 =ᵐ[μ] fun y => v' (t, y) := by
  have : CompleteSpace p := hp.completeSpace_coe
  have h1 : (fun t => (u t).1) = fun t => ContinuousMap.toLp (E := V) 2 μ ℝ (slicePath v t) :=
    funext fun t => Lp.ext ((hu t).trans (ContinuousMap.coeFn_toLp μ (slicePath v t)).symm)
  have hd : ∀ t, HasDerivAt (fun t => (u t).1)
      (ContinuousMap.toLp (E := V) 2 μ ℝ (slicePath v' t)) t := fun t => by
    rw [h1]
    exact (ContinuousMap.toLp (E := V) 2 μ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_slicePath h t)
  have hm : ∀ t, ContinuousMap.toLp (E := V) 2 μ ℝ (slicePath v' t) ∈ p := fun t =>
    hp.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hd t)) (.of_forall fun s => by
      rw [slope_def_module]
      exact p.smul_mem _ (p.sub_mem (u s).2 (u t).2))
  refine ⟨fun t => ⟨_, hm t⟩, fun t => ?_, fun t => ContinuousMap.coeFn_toLp μ (slicePath v' t)⟩
  have h2 := p.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt t (hd t)
  have h3 : ∀ x : p, p.orthogonalProjectionOnto x.1 = x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
  rw [h3 ⟨_, hm t⟩] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun s => (h3 (u s)).symm)

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {S : N → FormSpace →L[ℝ] FormSpace} {w z : M → FormSpace}

section Slice

variable [Fintype G] (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ) {B : Fin 3 → N → ℍ[ℝ]}
  (hB : IsConnection J q B)

/-- **The operator on the slices** at the connection `B`. -/
def connectionOperator : TwistedJets (twistForm q) imaginaryForms hf →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) :=
  perturbed (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf)
    (connectionTerm ht' hf hB)

/-- It has compact resolvent. -/
theorem compactResolvent_connectionOperator : SpectralFlow.CompactResolvent
    (twistedValue (twistForm q) imaginaryForms hf) (connectionOperator ht' hf hB) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  exact compactResolvent_perturbed (compactResolvent_sliceOperator ht' hf)
    (connectionTerm_mem_symmOps ht' hf hB)

/-- Its values on smooth forms. -/
theorem coeFn_connectionOperator {L : TwistedJets (twistForm q) imaginaryForms hf}
    {a : N → FormSpace} (ha : IsSmoothJet L a) :
    (connectionOperator ht' hf hB L).1 =ᵐ[frameVolume f]
      fun y => sliceAt hf a y + sliceBracket B y (a y) := by
  set x := twistedValue (twistForm q) imaginaryForms hf L
  filter_upwards [coeFn_sliceOperator ht' hf ha, ha.coeFn_twistedValue,
    coeFn_twistedField (hB.memLp_top_sliceBracket hf)
      (hB.isTwistedField_sliceBracket ht'.ne_zero) x,
    Lp.coeFn_add (sliceOperator ht' hf L).1 (connectionTerm ht' hf hB x).1] with y h1 h2 h3 h4
  refine h4.trans ?_
  rw [Pi.add_apply, h1]
  refine (congrArg (_ + ·) h3).trans ?_
  rw [h2]

end Slice

/-- The functions `u t` on the slices are the function `w` in the coordinates `j`, with its values
turned by `S`. -/
def IsSlicePath (S : N → FormSpace →L[ℝ] FormSpace) (j : ℝ × N → M) (w : M → FormSpace)
    (u : ℝ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) : Prop :=
  ∀ t, (u t).1 =ᵐ[frameVolume f] fun y => S y (w (j (t, y)))

namespace IsProductPart

variable (h : IsProductPart G f e univ τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ)
include h hf he

omit [T2Space N] in
/-- **Inner products** in terms of the slices. -/
theorem inner_eq_integral (hS : ∀ y v, ‖S y v‖ = ‖v‖)
    {a b : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (ha : a.1 =ᵐ[frameVolume e] w)
    (hb : b.1 =ᵐ[frameVolume e] z)
    {u v : ℝ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hu : IsSlicePath S j w u) (hv : IsSlicePath S j z v) : ⟪a, b⟫ = ∫ t, ⟪u t, v t⟫ := by
  have h1 : ∀ y v v', ⟪S y v, S y v'⟫ = ⟪v, v'⟫ := fun y =>
    (LinearIsometry.mk (S y).toLinearMap (hS y)).inner_map_map
  have h2 : ∫ x, ⟪w x, z x⟫ ∂frameVolume e =
      ∫ t, ∫ y, ⟪w (j (t, y)), z (j (t, y))⟫ ∂frameVolume f := by
    have h3 := (h.setIntegral_eq hf he MeasurableSet.univ subset_rfl
      h.contMDiff_time.continuous.measurable (F := fun x => ⟪w x, z x⟫) ?_).2
    · simpa using h3
    · refine ((L2.integrable_inner a.1 b.1).congr ?_).integrableOn
      filter_upwards [ha, hb] with x h3 h4
      rw [h3, h4]
  have h3 : ⟪a, b⟫ = ∫ x, ⟪w x, z x⟫ ∂frameVolume e := by
    refine (L2.inner_def a.1 b.1).trans (integral_congr_ae ?_)
    filter_upwards [ha, hb] with x h3 h4
    rw [h3, h4]
  rw [h3, h2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  refine Eq.trans (integral_congr_ae ?_) (L2.inner_def (u t).1 (v t).1).symm
  filter_upwards [hu t, hv t] with y h4 h5
  rw [h4, h5, h1]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] he in
/-- The slices of a smooth twisted form. -/
theorem mem_smoothTwisted_slice [Fintype G] (ht' : IsTwist f q)
    (hS : IsTurnField J S (twistForm q) imaginaryForms) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwr : IsCarried (twistForm q) imaginaryForms w) (t : ℝ) :
    (fun y => S y (w (j (t, y)))) ∈ smoothTwisted (twistForm q) imaginaryForms hf := by
  refine mem_smoothTwisted ht' (isTwistedSymbol_sliceSymbol ht').source (fun y =>
    (hS.contMDiff y).clm_apply ((hw.contMDiffAt.comp (t, y) (h.contMDiffAt (mem_univ t))).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)))
    ⟨fun y => hS.isTwistedField.mem _ _ (hwr.mem _), fun g y => ?_⟩
  rw [h.smul g t y (mem_univ t), hwr.smul, hS.isTwistedField.smul]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] he in
/-- **The path of the slices** of a smooth form with compact support. -/
theorem exists_isLinePath [Fintype G] (ht' : IsTwist f q) {B : Fin 3 → N → ℍ[ℝ]}
    (hB : IsConnection J q B) (hS : IsTurnField J S (twistForm q) imaginaryForms)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwr : IsCarried (twistForm q) imaginaryForms w)
    (hwc : HasCompactSupport w) :
    ∃ u u' v : ℝ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f),
      IsLinePath (twistedValue (twistForm q) imaginaryForms hf) (connectionOperator ht' hf hB)
        u u' v ∧ IsSlicePath S j w u ∧ ∀ t,
      (u' t).1 =ᵐ[frameVolume f] (fun y => deriv (fun s => S y (w (j (s, y)))) t) ∧
      (v t).1 =ᵐ[frameVolume f] fun y => sliceAt hf (fun y => S y (w (j (t, y)))) y +
        sliceBracket B y (S y (w (j (t, y)))) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have := SeibergWitten.secondCountableTopology_of_compact hf
  have hF := isLocalFrameOn_cylinderFrame hf
  -- the form in the coordinates
  let W : ℝ × N → FormSpace := fun p => S p.2 (w (j p))
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ W := fun p =>
    ((hS.contMDiff.comp contMDiff_snd) p).clm_apply
      (hw.contMDiffAt.comp p (h.contMDiffAt (mem_univ p.1)))
  choose L hL using h.mem_smoothTwisted_slice hf ht' hS hw hwr
  have hD : ∀ k, Continuous (frameDeriv (cylinderFrame f) k W) := fun k =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (hF.contMDiffOn k)) hW).continuous
  obtain ⟨u', hu', hu''⟩ := exists_hasDerivAt_of_slices
    (p := twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))
    (isClosed_twistedLp imaginaryForms.closed_of_finiteDimensional)
    (v := ⟨W, hW.continuous⟩) (v' := ⟨_, hD 0⟩)
    (u := fun t => twistedValue (twistForm q) imaginaryForms hf (L t)) (fun t y => by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, FormSpace) ∞ fun s => W (s, y) :=
        hW.comp (contMDiff_id.prodMk contMDiff_const)
      refine (h1.contDiff.differentiable (by simp) t).hasDerivAt.congr_deriv ?_
      exact (frameDeriv_cylinderFrame_zero (p := (t, y)) (hW.mdifferentiableAt (by simp))).symm)
    fun t => (hL t).coeFn_twistedValue
  -- the image under the operator on the slices
  let P : N → FormSpace →L[ℝ] FormSpace := fun y =>
    deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 (0, y)
  have hP : Continuous P := (continuous_deformationPotential (isLocalFrameOn_cylinderFrame hf)
    (A := 0) fun i => continuous_const).comp (by fun_prop)
  have hv := continuous_of_slices (p := twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))
    (u := fun t => connectionOperator ht' hf hB (L t))
    ⟨fun p => ∑ k : Fin 3, sliceSymbol k (frameDeriv (cylinderFrame f) k.succ W p) +
      P p.2 (W p) + sliceBracket B p.2 (W p),
        ((continuous_finsetSum _ fun k _ => (sliceSymbol k).continuous.comp (hD k.succ)).add
          ((hP.comp continuous_snd).clm_apply hW.continuous)).add
            ((hB.continuous_sliceBracket.comp continuous_snd).clm_apply hW.continuous)⟩ fun t => by
    refine (coeFn_connectionOperator ht' hf hB (hL t)).trans (.of_forall fun y => ?_)
    have h5 : halfField hf sliceSymbol y + sliceField hf y = P y := add_sub_cancel _ _
    show sliceAt hf (fun y => W (t, y)) y + sliceBracket B y (W (t, y)) = _
    simp only [sliceAt, h5, ContinuousMap.coe_mk,
      frameDeriv_cylinderFrame_succ (p := (t, y)) (hW.mdifferentiableAt (by simp))]
  have h0 : ∀ t, t ∉ τ '' tsupport w → L t = 0 := fun t ht => by
    refine (hL t).jet_eq ?_
    have h1 : (fun y => W (t, y)) = 0 := funext fun y => by
      have h2 : j (t, y) ∉ tsupport w := fun h2 => ht ⟨_, h2, h.height (t, y) (mem_univ t)⟩
      exact (congrArg (S y) (image_eq_zero_of_notMem_tsupport h2)).trans (map_zero _)
    exact h1 ▸ .zero _ _ hf
  have hc : IsCompact (τ '' tsupport w) := hwc.image h.contMDiff_time.continuous
  exact ⟨_, u', _, ⟨⟨hu', continuous_of_slices ⟨_, hD 0⟩ hu'', hv, fun s t =>
    (compactResolvent_connectionOperator ht' hf hB).symm _ _,
      HasCompactSupport.intro hc fun t ht => (congrArg _ (h0 t ht)).trans (map_zero _),
      HasCompactSupport.intro hc fun t ht => (congrArg _ (h0 t ht)).trans (map_zero _)⟩,
        fun t => ⟨L t, rfl, rfl⟩⟩, fun t => (hL t).coeFn_twistedValue, fun t =>
          ⟨(hu'' t).trans (.of_forall fun y => frameDeriv_cylinderFrame_zero (p := (t, y))
            (hW.mdifferentiableAt (by simp))), coeFn_connectionOperator ht' hf hB (hL t)⟩⟩

end IsProductPart

end FurtherProofs.PropertyP
