/-
A chart round a zero of a section in which the section is the coordinate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.PropertyP.PointModel.Frame

/-!
# Charts round the zeros of a section

Round a non-degenerate zero of a section of a bundle of quaternion algebras over a four-manifold
there is a chart in the domain of a gauge in which the section is the coordinate or its conjugate.
The frame of the gauge extends to the quaternions, and grows there like the distance to zero.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_pointChart`: the chart.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module Filter Metric
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {w : M → ℍ[ℝ]}

/-- The sign of the coordinate or of its conjugate. -/
theorem det_star_quaternionBasis (v : Fin 4 → ℍ[ℝ]) :
    quaternionBasis.det (fun i => star (v i)) = -quaternionBasis.det v := by
  have h : quaternionBasis.toMatrix (fun i => star (v i)) =
      Matrix.diagonal ![1, -1, -1, -1] * quaternionBasis.toMatrix v := by
    ext a i
    rw [Matrix.diagonal_mul, Basis.toMatrix_apply, Basis.toMatrix_apply,
      PropertyP.coe_quaternionBasis_repr, PropertyP.coe_quaternionBasis_repr]
    fin_cases a <;> simp
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

variable [T2Space M] [BoundarylessManifold I M]

/-- **A chart round a non-degenerate zero** of a section in which the section is the coordinate or
its conjugate. -/
theorem QuaternionBundle.exists_pointChart (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) (hE : finrank ℝ E = 4)
    (hw : F.IsSmooth w) {p : M} (h0 : w p = 0) (hp : F.IsRegularAt w p) {U : Set M}
    (hU : U ∈ 𝓝 p) :
    ∃ (k : T.Index) (e : Fin 4 → (x : X) → TangentSpace I x)
      (c : OpenPartialHomeomorph X (T.piece k)) (u : X → ℍ[ℝ]) (O : Matrix (Fin 4) (Fin 4) ℝ)
      (r : ℝ), IsLocalFrameOn I E ∞ e univ ∧ IsFrameIdentification e (T.gaugeFrame k) c ∧
      (∀ y ∈ c.source, (c y : M) ∈ U) ∧ 0 < r ∧ c.source = {y | ‖Λ y‖ < r} ∧
      (c (Λ.symm 0) : M) = p ∧ (∀ y ∈ c.source, F.read k w (c y) = u y) ∧
      O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
      (∀ y, 1 ≤ ‖Λ y‖ → ∀ i, (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ y (e i y) : ℍ[ℝ]) =
        ‖Λ y‖ • ∑ l, O i l • quaternionBasis l) ∧
      ((∀ y, u y = Λ y) ∧ SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = 1 ∨
        (∀ y, u y = star (Λ y)) ∧
          SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = -1) := by
  have := T2Space.of_injective_continuous (f := (Subtype.val : T.piece (T.index p) → M))
    Subtype.val_injective continuous_subtype_val
  let k := T.index p
  let q : T.piece k := ⟨p, T.mem_source_index p⟩
  let v : T.piece k → ℍ[ℝ] := fun y => F.read k w y
  have hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v := fun y => contMDiffAt_subtype_iff.2 (hw.contMDiffAt y.2)
  have hv0 : ∀ y, v y = 0 ↔ w y = 0 := fun y => map_eq_zero_iff _ (F.turn k y).injective
  have hp' : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v q) := by
    have h1 := mfderiv_comp (I' := I) q ((MetricBundle.isDiffAt_iff q.2).1 (hw.isDiffAt p))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact (congrArg (fun L : E →L[ℝ] ℍ[ℝ] => Function.Injective L) h1).mpr
      ((MetricBundle.isRegularAt_iff q.2 (hw.isDiffAt p)).1 hp ((hv0 q).2 h0))
  obtain ⟨j, r, hr0, hq, hjO, hj, hj', hr⟩ := exists_ballCoordinates hv hE ((hv0 q).2 h0) hp'
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  have hdv := det_frameDeriv_gaugeFrame (p := q) (hw.isDiffAt p) h0
  have hd0 : quaternionBasis.det (fun l => F.deriv l w p) ≠ 0 :=
    ((quaternionBasis.is_basis_iff_det).1 ⟨hp h0, (hp h0).span_eq_top_of_card_eq_finrank' (by
      simp [finrank_eq_card_basis quaternionBasis])⟩).ne_zero
  -- the coordinate or its conjugate
  obtain ⟨σ, hσ, hσn, hσd⟩ : ∃ σ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ], ((∀ y, σ y = y) ∧
      SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = 1 ∨ (∀ y, σ y = star y) ∧
        SignType.sign (quaternionBasis.det fun l => F.deriv l w p) = -1) ∧ (∀ y, ‖σ y‖ = ‖y‖) ∧
        0 < quaternionBasis.det fun l => σ.symm (frameDeriv (T.gaugeFrame k) l v q) := by
    rcases hd0.lt_or_gt with h | h
    · let s : ℍ[ℝ] ≃ₗ[ℝ] ℍ[ℝ] :=
        { starAddEquiv with map_smul' := fun r y => Quaternion.star_smul r y }
      refine ⟨s.toContinuousLinearEquiv, .inr ⟨fun _ => rfl, sign_neg h⟩, fun y => norm_star y, ?_⟩
      refine (neg_pos.2 h).trans_eq ((congrArg Neg.neg hdv).symm.trans
        (det_star_quaternionBasis _).symm)
    · exact ⟨.refl ℝ _, .inl ⟨fun _ => rfl, sign_pos h⟩, fun _ => rfl, h.trans_eq hdv.symm⟩
  let c : OpenPartialHomeomorph X (T.piece k) :=
    (Λ.toHomeomorph.trans σ.toHomeomorph).transOpenPartialHomeomorph j.symm
  have hcs : c.source = {y | ‖Λ y‖ < r} := by
    ext y
    show σ (Λ y) ∈ j.target ↔ _
    rw [hr, mem_ball_zero_iff, hσn, mem_ofPred_eq]
  have hcv {y : X} (hy : y ∈ c.source) : v (c y) = σ (Λ y) := by
    have hy' : σ (Λ y) ∈ j.target := hy
    exact (hj _ (j.map_target hy')).symm.trans (j.right_inv hy')
  have hc : ContMDiffOn I I ∞ c c.source :=
    hj'.comp (σ.contDiff.contMDiff.comp Λ.contMDiff).contMDiffOn fun _ hy => hy
  have hc' : ContMDiffOn I I ∞ c.symm c.target :=
    (Λ.symm.contMDiff.comp (σ.symm.contDiff.contMDiff.comp hv)).contMDiffOn.congr fun x hx =>
      congrArg (fun y => Λ.symm (σ.symm y)) (hj x hx)
  have hid : IsFrameIdentification (T.gaugeFrame k)
      (fun i => push I I c.symm (T.gaugeFrame k i)) c.symm :=
    ⟨hc', by simpa using hc, fun x hx i => (push_apply (j := c.symm) (T.gaugeFrame k i) hx).symm⟩
  have he₀ := isLocalFrameOn_push (T.isLocalFrameOn_gaugeFrame k) hc' (by simpa using hc)
    fun i x hx _ => hid.mfderiv_eq x hx i
  have hqt : q ∈ c.target := hq
  have hq0 : Λ.symm 0 = c.symm q := by
    show _ = Λ.symm (σ.symm (j q))
    rw [hj q hq, (hv0 q).2 h0, map_zero σ.symm]
  obtain ⟨e, s, O, he, hs0, hsr, hes, hO, hend⟩ := PropertyP.exists_frame_eq Λ hr0
    (e₀ := fun i => push I I c.symm (T.gaugeFrame k i)) (by simpa [hcs] using he₀) (by
      rw [hq0]
      refine hσd.trans_eq (congrArg _ (funext fun i => ?_))
      have h1 : Λ ∘ c.symm =ᶠ[𝓝 q] σ.symm ∘ v := by
        filter_upwards [j.open_source.mem_nhds hq] with x hx
        exact (Λ.apply_symm_apply _).trans (congrArg σ.symm (hj x hx))
      have h2 := mfderiv_comp q (Λ.contMDiff.mdifferentiable (by simp) (c.symm q))
        ((hc'.contMDiffAt (c.open_target.mem_nhds hqt)).mdifferentiableAt (by simp))
      have h3 := mfderiv_comp q (σ.symm.contDiff.contMDiff.mdifferentiable one_ne_zero (v q))
        (hv.mdifferentiable (by simp) q)
      rw [h1.mfderiv_eq, h3, mfderiv_eq_fderiv, σ.symm.fderiv] at h2
      exact (congrArg (fun L : TangentSpace I q →L[ℝ] ℍ[ℝ] => L (T.gaugeFrame k i q)) h2).trans
        (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (c.symm q))
          (push_apply (j := c.symm) (T.gaugeFrame k i) hqt).symm))
  have hso : IsOpen {y | ‖Λ y‖ < s} := isOpen_lt Λ.continuous.norm continuous_const
  have hss : (c.restrOpen {y | ‖Λ y‖ < s} hso).source = {y | ‖Λ y‖ < s} := by
    rw [c.restrOpen_source, hcs]
    exact inter_eq_right.2 fun y (hy : ‖Λ y‖ < s) => hy.trans hsr
  have hsc {y : X} (hy : y ∈ (c.restrOpen {y | ‖Λ y‖ < s} hso).source) : y ∈ c.source ∧ ‖Λ y‖ < s :=
    ⟨hy.1, hy.2⟩
  refine ⟨k, e, c.restrOpen {y | ‖Λ y‖ < s} hso, fun y => σ (Λ y), O, s, he,
    ⟨hc.mono fun y hy => (hsc hy).1, hc'.mono fun x hx => hx.1, fun y hy i => ?_⟩, fun y hy => ?_,
    hs0, hss, ?_, fun y hy => hcv (hsc hy).1, hO, hend, ?_⟩
  · rw [hes y (hsc hy).2 i]
    exact hid.symm.mfderiv_eq y (hsc hy).1 i
  · exact hjO (j.map_target (hsc hy).1)
  · exact congrArg Subtype.val ((congrArg c hq0).trans (c.right_inv hqt))
  · exact hσ.imp (fun h => ⟨fun y => h.1 _, h.2⟩) fun h => ⟨fun y => h.1 _, h.2⟩

end FurtherProofs.InstantonKnot
