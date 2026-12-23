/-
The index of the linearised equation on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Crosswise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ClosedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.JoinedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumOperator

/-!
# The index on a sum along a circle

On a sum of a cylinder and a closed four-manifold along a circle let a connection be joined from a
critical connection on the side of the cylinder and a connection on the other side which is flat in
the tube.  The index of the linearised equation is at least that on the closed four-manifold.  To
see this, a second closed manifold is made of the tube and of the part of the cylinder that is taken
away.  Its bundle is flat, and the index there is not positive.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_index_le`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.CircleSum

variable {N : SliceDatum (𝓡 3)} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] [T2Space L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] {T' : MetricFrame (𝓡 4) L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r : ℝ} {U : FlatTube T' ℓ c (-1) ρ}
  {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {F' : QuaternionBundle T'} {A : M → FormSpace} {B' : L → FormSpace} {w : ℝ × N.Slice → ℍ[ℝ]}

/-- **The index of the linearised equation on a sum** -/
theorem IsSplit.exists_index_le [ConnectedSpace N.Slice]
    (h : S.IsSplit W G P.toFun F' fun _ _ => 0) (hu : U.map = u) (hℓ : 0 < ℓ) (hc : c ≠ 0)
    (hρ : S.radius 1 < ρ)
    (hN : N.term.IsRegular) (hB : N.term.IsCritical B) (hB' : F'.IsConnection B')
    (hflat : ∀ p ∈ U.core (S.radius 1), ∀ i j, F'.curvature B' i j p = 0)
    (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1) (hA : F.IsConnection A)
    (hsA : ∀ p ∉ U.core r, G.components A (S.inner p) = B' p)
    (hw : ∀ q ∈ S.outerPart, N.bundle.cylinder.IsSmoothAt w q ∧ ‖w q‖ = 1)
    (hwA : ∀ q ∈ S.outerPart, A (S.outer q) =
      N.bundle.cylinder.gaugeTransform w (pathForm fun _ => B) q) {R : ℝ}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hf : (P.sliceDeriv hA hb hC 0).IsFredholm) :
    ∃ (T₁ : MetricFrame (𝓡 4) L 4) (F₁ : QuaternionBundle T₁) (V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      T₁.IsPositive T' (.refl L) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F'.IsCovered F₁.toMetricBundle (.refl L) V ∧
          (F₁.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index ≤
            (P.sliceDeriv hA hb hC 0).toLinearMap.index := by
  classical
  subst hu
  obtain ⟨h₁, h₃, h₄, lower, upper, s, ⟨c₁, c₃, c₄⟩, ⟨hl, hle⟩, ⟨hu, hue⟩, ⟨hlo, hup⟩,
    ⟨k₃, hne, hpre, hbox⟩, hs1, hs⟩ := S.exists_heights hℓ hc hρ
      h.isIdentification_outer.contMDiffOn h.isIdentification_inner.contMDiffOn_symm hr hr'
  have hlS : lower.target ⊆ S.outerPart := by
    rw [outerPart_eq, hl.target_eq]
    exact hlo
  set v : M → ℍ[ℝ] := lower.source.piecewise (w ∘ lower) fun _ => 1 with hv_def
  have hvw (x) (hx : x ∈ lower.source) : v x = w (lower x) := piecewise_eq_of_mem _ _ _ hx
  have hv (x) : ‖v x‖ = 1 := by
    by_cases hx : x ∈ lower.source
    · rw [hvw x hx]
      exact (hw _ (hlS (lower.map_source hx))).2
    · rw [hv_def, piecewise_eq_of_notMem _ _ _ hx, norm_one]
  have hm : StronglyMeasurable v := MetricBundle.stronglyMeasurable_piecewise
    (F := F.toMetricBundle) lower.open_source (fun x hx => ((h.isIdentification_symm
      (fun q hq => (hlS hq).1) hle).isSmoothAt_comp_iff hx).2
        (hw _ (hlS (lower.map_source hx))).1) 1
  -- the bundle on the other side
  have hcore : IsOpen (U.core r)ᶜ :=
    (U.isCompact_core hℓ neg_one_lt_zero (hr'.trans hρ)).isClosed.isOpen_compl
  have hsource : (U.core r)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner]
    exact compl_subset_compl.2 (U.core_mono hr)
  set j := (S.inner.restrOpen _ hcore).symm with hj
  have hjt : j.target = (U.core r)ᶜ := inter_eq_right.2 hsource
  have hjs (p) (_ : p ∈ j.target) : j.symm p = S.inner p := rfl
  obtain ⟨h1, h2⟩ := h.isBundleMap_upper hA hB' (upper := j) (hjt.trans_subset hsource) hjs
    (fun p hp => hsA p (hjt.le hp)) hv hm
  obtain ⟨T₁, F₁, V, t, ht, hT₁, hV, hVc, hCt, h3, h4⟩ := h2.exists_extension h1
    (C := {p | -1 ≤ h₄ p}) (isClosed_le continuous_const c₄.continuous) (hup.trans hjt.ge)
  have hut : upper.target ⊆ (j.restrOpen t ht).target := by
    rw [hu.target_eq]
    exact fun p (hp : -h₄ p < 1) => hCt (neg_lt.1 hp).le
  have h5 : ((F.recentre hA.1).conjugated hv hm).IsIdentification F₁.toMetricBundle upper := by
    have h6 := ((h3.symm.restrOpen upper.open_target).of_eqOnSource (i := upper.symm)
      ⟨(inter_eq_right.2 hut).symm, fun p hp => hue hp⟩).symm
    rwa [upper.symm_symm] at h6
  refine ⟨T₁, F₁, V, hT₁, hV, hVc, ?_⟩
  have h6 := h.isIdentification_lower hA hB.1 hw hwA hlS hle hv hm hvw
  have : SecondCountableTopology L :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) L
  have : SecondCountableTopology N.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.Slice
  have h7 := exists_isBundlePasting hl hu h6 h5 c₁ c₃ c₄ k₃
    (isClosed_le c₄.continuous continuous_const).isCompact hne
  obtain ⟨Z, _, _, _, T₂, F₂, h₂, l₂₄, u₂₃, _, _, _, h7⟩ := h7
  borelize Z
  have h8 := IsBundlePasting.index_sliceDeriv_add_index hB h7 hN hA hv
    (fun _ => QuaternionBundle.forms_isSmooth_conjugated hv hm)
    (fun a _ i x => QuaternionBundle.forms_deriv_conjugated hv hm i a x) hm P hb hC hf
    (h.exists_isCompact_deriv_eq hA hB.1 hw hwA hl hlS hle c₃.continuous hbox hvw hP)
  have h9 := h7.index_nonpos hc (hs1.trans hρ).le (fun v hv => (hs _).2 (mem_image_of_mem _ hv))
    (fun p hp => (hs p).1 (by linarith)) (R := -S.size 2) ?_ hpre ?_ ?_ ?_
  · linarith
  · refine ⟨U.map 0, not_le.1 fun hp => hup (show -1 ≤ h₄ _ by linarith) ⟨0, ?_, rfl⟩⟩
    simpa using S.radius_pos.le.trans hr
  · intro t y ht
    rw [hbox (t, y) fun h10 => (neg_le_of_abs_le h10.1).not_gt ht]
    norm_num
  · intro q hq i j
    obtain ⟨-, p, hp, hpq⟩ : q ∈ tubeBox S.tube (S.size 2) := by
      by_contra h10
      linarith [hbox q h10]
    have h10 (m : Fin 3) : N.bundle.curvature B (m + 1) (m + 2) q.2 = 0 := by
      have h11 := hB.2 m q.2
      rwa [← hpq, h.sliceTerm_eq_zero hB.1 hp, PiLp.zero_apply, add_zero, hpq] at h11
    have h11 := (isIdentification_cylinder_recentre hB.1).curvatureMap_eq (mem_univ q) i j
    refine h11.symm.trans (ContinuousLinearMap.ext fun x => ?_)
    rw [QuaternionBundle.curvatureMap_recentre, curvature_pathForm_eq_zero hB.1 h10, Ring.lie_def,
      zero_mul, mul_zero, sub_zero]
    rfl
  · intro p hp i j
    refine h4 p ?_ i j
    filter_upwards [(isOpen_lt c₄.continuous continuous_const).mem_nhds hp] with z hz i j
    have h10 : z ∈ U.core (S.radius 1) := by
      obtain ⟨v, hv, rfl⟩ := (hs z).1 hz
      exact ⟨v, (lt_trans hv hs1).le, rfl⟩
    refine ContinuousLinearMap.ext fun x => ?_
    rw [QuaternionBundle.curvatureMap_recentre, hflat z h10, Ring.lie_def, zero_mul, mul_zero,
      sub_zero]
    rfl

end FurtherProofs.InstantonKnot.CircleSum
