/-
The index of the deformation operator on four-space and the winding of the connection at infinity.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ConnectionIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallTerms
import Canon.Lemmas.FurtherProofs.PropertyP.PointModel.Polar
import Canon.Lemmas.FurtherProofs.PropertyP.PointModel.WeightedFlow

/-!
# The model of the change of the index at a point

On four-space with a frame which is `|y|` times a constant one where `|y| ≥ 1` consider connections
which vanish there, and connections which are there the logarithmic derivative of `y / |y|`.  With a
part of order zero which removes the kernels on the slices the deformation operator is Fredholm, and
the indices differ by eight.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_forall_index_eq_degree`: the index for connections
  on a product end which vanish there, up to a gauge transformation.
* `FurtherProofs.PropertyP.exists_forall_index_deformationOperator_eq`: the index on four-space.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed InstantonFloer.Closed SpectralFlow
open InstantonFloer (cylinderFrame)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [BoundarylessManifold I X] [SigmaCompactSpace X]
  {G : Type*} [Group G] [Subsingleton G] [Fintype G] [MulAction G X] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : X) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [BoundarylessManifold I X] [SigmaCompactSpace X] [Subsingleton G] [Fintype G]
  [IsManifold I ∞ X] in
/-- **The logarithmic derivative of a function of the slices** has a limit on the slices. -/
theorem IsProductEnd.gaugeTransform_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {τ : X → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) X} (h : IsProductEnd G f e τ R j) {u : X → ℍ[ℝ]}
    {g : N → ℍ[ℝ]} (hg : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hu : ∀ p : ℝ × N, 0 < p.1 → u (j p) = g p.2)
    {x : X} (hx : 0 < τ x) (i : Fin 4) : gaugeTransform e u 0 i x =
      ∑ l : Fin 3, R (j.symm x).2 l.succ i • gaugeTransform f g 0 l (j.symm x).2 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ × N, 0 < p.1 ∧ j p = x :=
    (h.exists_eq hx).imp' (fun y => (τ x, y)) fun _ hy => ⟨hx, hy⟩
  have h1 : (fun p' => u (j p')) =ᶠ[𝓝 p] fun p' => g p'.2 := by
    filter_upwards [h.isProductPart.eventually_mem hp] with p' hp' using hu p' hp'
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u (j p) := by
    have h3 : j.target ∈ 𝓝 (j p) := j.open_target.mem_nhds (j.map_source (h.mem_source hp))
    refine (((hg.comp contMDiff_snd).comp_contMDiffOn h.contMDiffOn_symm).contMDiffAt
      h3).congr_of_eventuallyEq ?_ |>.mdifferentiableAt (by simp)
    filter_upwards [h3] with x hx
    have h4 := j.map_target hx
    rw [h.source_eq] at h4
    exact (congrArg u (j.right_inv hx)).symm.trans (hu _ h4.1)
  have h3 : frameDeriv e i u (j p) = ∑ l : Fin 3, R p.2 l.succ i • frameDeriv f l g p.2 := by
    rw [← h.frameDeriv_comp hp h2]
    have h4 : frameDeriv (turnedFrame f R) i (fun p => u (j p)) p =
        frameDeriv (turnedFrame f R) i (fun p : ℝ × N => g p.2) p := by
      unfold frameDeriv
      rw [h1.mfderiv_eq]
      rfl
    have h5 : frameDeriv (turnedFrame f R) i (fun p : ℝ × N => g p.2) p =
        ∑ k, R p.2 k i • frameDeriv (cylinderFrame f) k (fun p : ℝ × N => g p.2) p := by
      unfold frameDeriv turnedFrame
      rw [map_sum]
      simp only [map_smul]
      rfl
    rw [h4, h5, Fin.sum_univ_succ]
    simp [frameDeriv_cylinderFrame_comp_snd hg]
  rw [j.left_inv (h.mem_source hp)]
  simp only [gaugeTransform, h3, hu p hp, Pi.zero_apply, mul_zero, zero_mul, zero_add,
    Finset.mul_sum, mul_smul_comm]

section End

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction G N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {τ : X → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) X}

omit [Subsingleton G] in
/-- The term of a connection with a limit on the slices, with the weight. -/
private theorem exists_hasSliceLimit_weighted (h : IsProductEnd G f.toFun e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : X), τ (g • x) = τ x)
    {h0 : IsConnection I q (0 : Fin 4 → X → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)} (μ : ℝ)
    {A : Fin 4 → X → ℍ[ℝ]} (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {γ : Fin 3 → N → ℍ[ℝ]}
    (hγ : IsConnection (𝓡 3) q γ) (hlim : HasFormLimit τ R j A γ) :
    ∃ B, h.HasSliceLimit f.isFrame he ht ht' B (weightedTerm ht' hγ μ) ∧
      deformationOperator ht hA hm + weightTerm ht he hτ hτG μ ∘L
        twistedValue (twistForm q) imaginaryForms he =
      deformationOperator ht h0 hm0 + B ∘L twistedValue (twistForm q) imaginaryForms he := by
  obtain ⟨B, hB, h1⟩ := h.exists_hasSliceLimit f.isFrame he ht ht'
    (h0 := h0) (hm0 := hm0) (hA := hA) (hm := hm) hγ hlim
  refine ⟨B + weightTerm ht he hτ hτG μ, hB.add _ _ _ _ _
    (h.hasSliceLimit_weightTerm f.isFrame he ht ht' hτ hτG μ), ?_⟩
  rw [h1, add_assoc, ContinuousLinearMap.add_comp]

/-- **The index and the degree of a gauge transformation on the end.** -/
theorem IsProductEnd.exists_forall_index_eq_degree (h : IsProductEnd G f.toFun e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : X), τ (g • x) = τ x) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C) :
    ∃ μ : ℝ, ∀ {A B : Fin 4 → X → ℍ[ℝ]} (hA : IsConnection I q A) (hB : IsConnection I q B)
      (hmA : MemLp (deformationPotential he A) ∞ (frameVolume e))
      (hmB : MemLp (deformationPotential he B) ∞ (frameVolume e)) {g : N → ℍ[ℝ]},
      g ∈ InstantonFloer.Closed.gaugeGroup N → HasFormLimit τ R j A 0 →
      HasFormLimit τ R j B (gaugeTransform f.toFun g 0) →
      IsFredholm (deformationOperator ht hA hmA +
        weightTerm ht he hτ hτG μ ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      IsFredholm (deformationOperator ht hB hmB +
        weightTerm ht he hτ hτG μ ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      ((deformationOperator ht hB hmB + weightTerm ht he hτ hτG μ ∘L
            twistedValue (twistForm q) imaginaryForms he).toLinearMap.index : ℝ) =
        (deformationOperator ht hA hmA + weightTerm ht he hτ hτG μ ∘L
            twistedValue (twistForm q) imaginaryForms he).toLinearMap.index +
          8 * gaugeDegree f g := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, hδ⟩ := exists_forall_boundedFlow_eq_zero
    (compactResolvent_sliceOperator ht' f.isFrame)
  have hinj0 := (hδ μ ⟨hμ, le_rfl⟩).1
  have hm0 := memLp_top_deformationPotential (he := he) (fun _ => continuous_const) hC (K := 0)
    (A := 0) fun i x => by simp
  refine ⟨μ, fun {A B} hA hB hmA hmB g hg hA0 hB0 => ?_⟩
  have hγ : IsConnection (𝓡 3) q (gaugeTransform f.toFun g 0) :=
    (isConnection_zero (𝓡 3)).gaugeTransform ht' f.isFrame ⟨hg.1, hg.2, ht'.apply_smul_mul g⟩
  obtain ⟨A', hA', hA1⟩ := exists_hasSliceLimit_weighted h he ht ht' hτ hτG
    (h0 := isConnection_zero I) (hm0 := hm0) μ hA hmA (isConnection_zero (𝓡 3)) hA0
  obtain ⟨B', hB', hB1⟩ := exists_hasSliceLimit_weighted h he ht ht' hτ hτG
    (h0 := isConnection_zero I) (hm0 := hm0) μ hB hmB hγ hB0
  have hiA : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) (weightedTerm ht' (isConnection_zero (𝓡 3)) μ)) := by
    rw [weightedTerm, connectionTerm_zero, zero_add]
    exact hinj0
  have hiB := injective_weightedTerm ht' hg hγ (isConnection_zero (𝓡 3)) rfl hiA
  have hF := h.index_sub_index_eq_boundedFlow f.isFrame he ht ht'
    (h0 := isConnection_zero I) (hm := hm0) hτ hτG hC hA' hB' hiA hiB
  have hS := boundedFlow_weightedTerm ht' hg hγ (isConnection_zero (𝓡 3)) rfl μ
  rw [hA1, hB1]
  refine ⟨h.isFredholm_of_hasSliceLimit f.isFrame he ht ht' hτ hτG hC hA' hiA,
    h.isFredholm_of_hasSliceLimit f.isFrame he ht ht' hτ hτG hC hB' hiB, ?_⟩
  rw [← hS, ← Int.cast_add]
  exact congrArg Int.cast (sub_eq_iff_eq_add'.1 hF)

end End

/-- **The model of the change of the index at a point.** -/
theorem exists_forall_index_deformationOperator_eq (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ])
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {O : Matrix (Fin 4) (Fin 4) ℝ}
    (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hend : ∀ x, 1 ≤ ‖Λ x‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e i x) : ℍ[ℝ]) =
      ‖Λ x‖ • ∑ l, O i l • quaternionBasis l) :
    ∃ (β : X → FormSpace →L[ℝ] FormSpace) (hβ : MemLp β ∞ (frameVolume e))
      (hβ' : IsTwistedField β (twistForm q) imaginaryForms (twistForm q) imaginaryForms),
      (∀ x L v, β x (mapForm L v) = mapForm L (β x v)) ∧
      ∀ {A B : Fin 4 → X → ℍ[ℝ]} (hA : IsConnection I q A) (hB : IsConnection I q B)
        (hmA : MemLp (deformationPotential he A) ∞ (frameVolume e))
        (hmB : MemLp (deformationPotential he B) ∞ (frameVolume e)) {u : X → ℍ[ℝ]} {s : ℤ},
        (∀ x, 1 ≤ ‖Λ x‖ → ∀ i, A i x = 0) →
        (∀ x, 1 ≤ ‖Λ x‖ → ∀ i, B i x = gaugeTransform e u 0 i x) →
        ((∀ x, u x = ‖Λ x‖⁻¹ • Λ x) ∧ s = 1 ∨ (∀ x, u x = ‖Λ x‖⁻¹ • star (Λ x)) ∧ s = -1) →
        IsFredholm (deformationOperator ht hA hmA +
          twistedField (frameVolume e) β hβ hβ' ∘L twistedValue (twistForm q) imaginaryForms he) ∧
        IsFredholm (deformationOperator ht hB hmB +
          twistedField (frameVolume e) β hβ hβ' ∘L twistedValue (twistForm q) imaginaryForms he) ∧
        (deformationOperator ht hB hmB + twistedField (frameVolume e) β hβ hβ' ∘L
            twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
          (deformationOperator ht hA hmA + twistedField (frameVolume e) β hβ hβ' ∘L
            twistedValue (twistForm q) imaginaryForms he).toLinearMap.index + 8 * s := by
  let _ : MulAction G RoundThree :=
    { smul := fun _ y => y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨τ, R, j, h, hτ, hc, hj⟩ := exists_isProductEnd_polar (G := G) (e := e) Λ hO hend
  have hex := h.isExhaustion he hτ one_pos hc
  have hτG : ∀ (g : G) (x : X), τ (g • x) = τ x := fun g x => by
    rw [Subsingleton.elim g 1, one_smul]
  have ht' : IsTwist sphereModel.toFun q :=
    { contMDiff_smul := fun _ => contMDiff_id
      eq_one_of_smul_eq := fun _ _ _ => Subsingleton.elim _ _
      mfderiv_smul := fun _ i x => by
        show mfderiv (𝓡 3) (𝓡 3) id x (sphereModel.toFun i x) = _
        rw [mfderiv_id]
        rfl
      norm_eq_one := ht.norm_eq_one
      mul := ht.mul }
  obtain ⟨C, hC⟩ := h.hasTranslations.exists_structureFunction_le he hc
  obtain ⟨μ, hμ⟩ := h.exists_forall_index_eq_degree he ht ht' hex hτG hC
  refine ⟨_, hex.memLp_top_weight he deformationSymbol μ, hex.isTwistedField_weight ht hτG μ,
    fun x L v => ?_, fun {A B} hA hB hmA hmB u s hA0 hBu hus => ?_⟩
  · simp only [_root_.smul_apply, symbolAt, FunLike.coe_sum, Finset.sum_apply,
      deformationSymbol_mapForm, map_smul, map_sum]
  have hq := unitQuaternion_mem_gaugeGroup
  have hn : ∀ p, ‖Λ (j p)‖ = Real.exp p.1 := fun p => by
    rw [hj, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hq.2, mul_one]
  obtain ⟨g, hg, hgs, hgu⟩ : ∃ g ∈ InstantonFloer.Closed.gaugeGroup RoundThree,
      gaugeDegree sphereModel g = s ∧ ∀ p : ℝ × RoundThree, 0 < p.1 → u (j p) = g p.2 := by
    have h1 : ∀ p : ℝ × RoundThree, ‖Λ (j p)‖⁻¹ • Λ (j p) = unitQuaternion p.2 := fun p => by
      rw [hn, hj, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    rcases hus with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact ⟨unitQuaternion, hq, by rw [gaugeDegree_unitQuaternion, Int.cast_one], fun p _ =>
        (hu _).trans (h1 p)⟩
    · refine ⟨fun p => star (unitQuaternion p), star_mem_gaugeGroup hq, ?_, fun p _ => ?_⟩
      · have h2 := gaugeDegree_mul sphereModel hq (star_mem_gaugeGroup hq)
        have h3 : unitQuaternion * (fun p => star (unitQuaternion p)) = 1 :=
          funext fun p => mul_star_of_mem_gaugeGroup hq p
        have h4 := gaugeDegree_mul sphereModel (one_mem _) (one_mem _)
        rw [h3, gaugeDegree_unitQuaternion] at h2
        rw [mul_one] at h4
        push_cast
        linarith
      · show _ = star (unitQuaternion p.2)
        rw [hu, ← h1, Quaternion.star_smul]
  have hx : ∀ x, 0 < τ x → 1 ≤ ‖Λ x‖ := fun x hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    rw [← hy, hn]
    exact Real.one_le_exp hx.le
  obtain ⟨h1, h2, h3⟩ := hμ hA hB hmA hmB hg (fun ε hε => ⟨0, fun x h0 i => by
    simp [hA0 x (hx x h0) i, hε.le]⟩) fun ε hε => ⟨0, fun x h0 i => by
      rw [hBu x (hx x h0) i, h.gaugeTransform_eq hg.1 hgu h0, sub_self, norm_zero]
      exact hε.le⟩
  refine ⟨h1, h2, ?_⟩
  rw [hgs] at h3
  exact_mod_cast h3

end FurtherProofs.PropertyP
