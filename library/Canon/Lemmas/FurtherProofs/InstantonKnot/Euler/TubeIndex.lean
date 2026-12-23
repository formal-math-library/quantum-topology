/-
The index of real one-forms on a tube about a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.PlaneEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SliceMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SurfaceProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PositiveComponents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull

/-!
# The index of a tube

A tube about a surface in a four-manifold is the product of the disc and the surface.  For the
product metric the sum of the area forms is parallel and self-dual, so the index of `(d*, d⁺)` on
the real one-forms of the tube is even.

## Main result

* `FurtherProofs.InstantonKnot.even_formIndex_of_tube`: the index is even.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N]

/-- The metric on the slice of the tube about a surface. -/
private abbrev tubeSlice (R : MetricFrame (𝓡 1) Circle 1) (T' : MetricFrame (𝓡 2) S 2)
    (D : N ≃ₘ⟮J, (𝓡 1).prod (𝓡 2)⟯ (Circle × S)) : MetricFrame J N 3 :=
  MetricFrame.pull (n := 3) (R.prod T') D.isLocalDiffeomorph

/-- **The product of the plane and a surface** has a cylindrical end. -/
private theorem exists_productEnds (T' : MetricFrame (𝓡 2) S 2)
    (D : N ≃ₘ⟮J, (𝓡 1).prod (𝓡 2)⟯ (Circle × S)) :
    ∃ (R : MetricFrame (𝓡 1) Circle 1) (T : MetricFrame 𝓘(ℝ, ℂ) ℂ 2)
      (W : (QuaternionBundle.trivial (T.surfaceProduct T')).Ends
        (Sum.elim (fun _ : Unit => (tubeSlice R T' D).datum) Empty.elim)
        (Sum.elim (fun _ => 1) Empty.elim)), R.IsOriented Surface.circleOrientation ∧
      ∀ t y, (W.endAt (.inl ())).map (t, y) = (planeEnd (t, (D y).1), (D y).2) := by
  obtain ⟨R, T, τ, hR, hj, hτ, hc, h1, h2⟩ := exists_metric_planeEnd
  let j : OpenPartialHomeomorph (ℝ × N) (ℂ × S) :=
    ((OpenPartialHomeomorph.refl ℝ).prod D.toHomeomorph.toOpenPartialHomeomorph).trans
      ((Homeomorph.prodAssoc ℝ Circle S).toOpenPartialHomeomorph.symm.trans
        ((planeEnd.restrOpen {p | 0 < p.1} (isOpen_lt continuous_const continuous_fst)).prod
          (.refl S)))
  have h3 : (tubeSlice R T' D).cylinder.IsIdentification (T.surfaceProduct T') j := by
    have a1 := (MetricFrame.isIdentification_pull (T := (R.prod T' : MetricFrame _ _ 3))
      D.isLocalDiffeomorph (e := D.toHomeomorph.toOpenPartialHomeomorph) fun _ _ => rfl).cylinder
    exact a1.trans (hj.prod_cylinder (T₂ := T') rfl rfl)
  have h4 (p : ℝ × N) : p ∈ j.source ↔ 0 < 1 * p.1 := by
    rw [one_mul]
    refine ⟨fun h => h.2.2.1.2, fun h => ⟨⟨trivial, trivial⟩, trivial, ⟨?_, h⟩, trivial⟩⟩
    exact mem_source_planeEnd.2 (show 0 < 1 + 4 * p.1 by linarith)
  let e : (QuaternionBundle.trivial (T.surfaceProduct T')).EndAt (tubeSlice R T' D).datum 1 :=
    ⟨j, h4, MetricBundle.cylinder_trivial (T := tubeSlice R T' D) (V := ℍ[ℝ]) ▸ h3.trivial⟩
  refine ⟨R, T, ⟨Sum.rec (fun _ => e) fun k => k.elim, ?_, fun p => τ p.1, ?_⟩, hR, fun t y => rfl⟩
  · rintro (_ | k)
    exacts [one_mul 1, k.elim]
  · refine ⟨hτ.comp contMDiff_fst, fun R => ?_, ?_, ?_, ?_⟩
    · have h5 := (hc R).prod (isCompact_univ (X := S))
      rwa [prod_univ] at h5
    · rintro (_ | k) p hp
      · exact (h1 _ ((h4 p).1 hp |>.trans_eq (one_mul _))).trans (one_mul p.1).symm
      · exact k.elim
    · ext q
      refine mem_iUnion.trans ⟨?_, fun hq => ⟨.inl (), ?_⟩⟩
      · rintro ⟨_ | k, hq⟩
        · obtain ⟨p, hp, rfl⟩ := j.image_source_eq_target.ge (show q ∈ j.target from hq)
          have h5 : 0 < p.1 := ((h4 p).1 hp).trans_eq (one_mul _)
          exact h5.trans_eq (h1 (p.1, (D p.2).1) h5).symm
        · exact k.elim
      · obtain ⟨p, hp, hpq⟩ := h2 q.1 hq
        have h5 : j (p.1, D.symm (p.2, q.2)) = q := Prod.ext
          ((congrArg (fun z : Circle × S => planeEnd (p.1, z.1)) (D.apply_symm_apply _)).trans hpq)
          (congrArg (fun z : Circle × S => z.2) (D.apply_symm_apply (p.2, q.2)))
        exact h5.symm ▸ j.map_source ((h4 _).2 (hp.trans_eq (one_mul _).symm))
    · rintro (_ | k) (_ | l) h
      exacts [(h rfl).elim, l.elim, k.elim, k.elim]

variable {K : FloerSlice}
  {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)}
  {D : K.Space ≃ₘ⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ (Circle × S)} {F : OpenPartialHomeomorph (ℂ × S) L.Space}

/-- **The index of a tube about a surface** is even. -/
theorem even_formIndex_of_tube [T2Space S] [ConnectedSpace K.Space]
    (o : Manifold.Orientation (𝓡 2) S) (hF : F.source = {p | ‖p.1‖ < 1}) (hF' : F.target = univ)
    (hFs : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F F.source)
    (hFs' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ F.symm F.target)
    (h : ∀ t > 0, ∀ y, L.outgoing (.inr ()) (t, y) =
      F (Real.exp (2 * Real.pi * -(1 + t)⁻¹) * (D y).1, (D y).2)) {i : ℤ} (hi : L.HasFormIndex i) :
    Even i := by
  let _ := borel L.Space
  have : BorelSpace L.Space := ⟨rfl⟩
  let _ := borel (ℂ × S)
  have : BorelSpace (ℂ × S) := ⟨rfl⟩
  have : ConnectedSpace S := (Prod.snd_surjective.comp D.surjective).connectedSpace
    (continuous_snd.comp D.continuous)
  obtain ⟨m⟩ := L.nonempty_model
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 2) S, ∀ y,
      K.marked.orientation.PreservesAt (Surface.circleOrientation.prod o') D y := by
    rcases K.marked.orientation.forall_preservesAt_or_forall_neg (Surface.circleOrientation.prod o)
      (n := ∞) (by simp) isPreconnected_univ fun x _ => D.isLocalDiffeomorph x with h1 | h1
    · exact ⟨o, fun y => h1 y trivial⟩
    · exact ⟨-o, fun y => (Surface.circleOrientation.prod_neg o).symm ▸ h1 y trivial⟩
  obtain ⟨T', hT'⟩ := MetricFrame.exists_isOriented o' finrank_euclideanSpace_fin two_pos
  obtain ⟨R, T, W, hR, hW⟩ := exists_productEnds T' D
  have hD := (MetricFrame.isIdentification_pull (T := (R.prod T' : MetricFrame _ _ 3))
    D.isLocalDiffeomorph (e := D.toHomeomorph.toOpenPartialHomeomorph) fun _ _ => rfl).symm
  have hS : K.frame.IsPositive (tubeSlice R T' D) (.refl K.Space) := by
    have h1 : K.frame.IsPositive (R.prod T' : MetricFrame _ _ 3)
      D.toHomeomorph.toOpenPartialHomeomorph := K.isOriented.isPositive (hR.prod hT')
        D.contMDiff.contMDiffOn D.symm.contMDiff.contMDiffOn fun y _ => ho' y
    exact (h1.trans hD.isPositive).of_eqOnSource ⟨by simp, fun y _ => (D.symm_apply_apply y).symm⟩
  let e : OpenPartialHomeomorph (ℝ × K.Space) L.Space := L.outgoing (.inr ())
  have he : K.frame.cylinder.IsPositive m.frame e := by
    have h1 := (L.agreesAlong_outgoing (.inr ())).isPositive.trans m.agreesAlong.isPositive
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  obtain ⟨k, hk⟩ := W.isEndSystem.exists_hasFormIndex
  have hk' : Even k := by
    obtain ⟨δ, hδ, h1⟩ := hk
    obtain ⟨h2, rfl⟩ := h1 (δ / 2) (half_pos hδ) (half_lt_self hδ) _
      (W.isEndSystem.isExponent_signedTime.const_mul _)
        (W.isEndSystem.hasSlope_const_mul_signedTime _)
    exact even_index_of_parallelForm (isSmooth_areaForm T T') (gradient_areaForm T T')
      (fun _ => rfl) (fun _ => norm_areaForm) _ h2
  let a : OpenPartialHomeomorph (ℂ × S) L.Space :=
    ((OpenPartialHomeomorph.univBall (0 : ℂ) (Real.exp (-Real.pi))).prod (.refl S)).trans F
  have hexp : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 Real.pi_pos)
  have hB (z : ℂ) : ‖OpenPartialHomeomorph.univBall (0 : ℂ) (Real.exp (-Real.pi)) z‖ <
      Real.exp (-Real.pi) := by
    rw [← mem_ball_zero_iff, ← OpenPartialHomeomorph.univBall_target _ (Real.exp_pos _)]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have ha : a.source = univ := eq_univ_of_forall fun p =>
    ⟨⟨by simp, trivial⟩, hF.ge ((hB p.1).trans hexp)⟩
  let b : OpenPartialHomeomorph (ℝ × K.Space) (ℂ × S) := (W.endAt (.inl ())).map
  have hb (p : ℝ × K.Space) : p ∈ b.source ↔ 0 < p.1 :=
    ((W.endAt (.inl ())).mem_source_map p).trans (iff_of_eq (congrArg (0 < ·) (one_mul p.1)))
  have hae (t : ℝ) (ht : 0 < t) (y : K.Space) : a (b (t, y)) = e (1 - (1 + t)⁻¹, y) := by
    have h1 : 0 < 1 - (1 + t)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
    refine (congrArg a (hW t y)).trans (Eq.trans ?_ (h _ h1 y).symm)
    exact congrArg (fun z : ℂ => F (z, (D y).2)) (univBall_planeEnd ht _)
  have haT : (T.surfaceProduct T').IsPositive m.frame a := by
    let c := (translate K.Space 1).trans e
    have h1 : K.bundle.cylinder.AgreesAlong m.bundle.toMetricBundle c := by
      have h2 := (L.agreesAlong_outgoing (.inr ())).trans m.agreesAlong
      rw [OpenPartialHomeomorph.trans_refl] at h2
      have h3 := K.bundle.toMetricBundle.isIdentification_translate 1
      exact MetricBundle.AgreesAlong.trans ⟨h3.isPositive, h3.isCovered⟩ h2
    have h2 : (tubeSlice R T' D).cylinder.IsPositive m.frame (Join.lateEnd c) := by
      have h3 := (hS.symm.prod (φ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn
        fun t _ => (deriv_id t).symm ▸ one_pos).trans (agreesAlong_lateEnd h1).isPositive
      simpa using h3
    have h3 : (T.surfaceProduct T').IsPositive m.frame (b.symm.trans (Join.lateEnd c)) :=
      (W.endAt (.inl ())).isIdentification.toIsIdentification.isPositive.symm.trans h2
    have h4 : b (1, Classical.arbitrary K.Space) ∈ (b.symm.trans (Join.lateEnd c)).source := by
      have h5 := (hb (1, Classical.arbitrary K.Space)).2 one_pos
      refine ⟨b.map_source h5, ?_⟩
      show b.symm (b _) ∈ (Join.lateEnd c).source
      rw [b.left_inv h5]
      refine ⟨⟨mem_Ioi.2 one_pos, trivial⟩, trivial, (L.source_outgoing _).ge ?_⟩
      show 0 < -(1 + 1 : ℝ)⁻¹ + 1
      norm_num
    refine MetricFrame.isPositive_of_connectedComponentIn ?_ ?_ fun x _ =>
      ⟨b (1, Classical.arbitrary K.Space), ?_, _, h4, ?_, h3⟩
    · exact hFs.comp ((OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff.prodMap
        contMDiff_id).contMDiffOn fun p hp => hp.2
    · refine ContMDiffOn.comp (t := Metric.ball (0 : ℂ) (Real.exp (-Real.pi)) ×ˢ univ)
        (ContMDiffOn.prodMap (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contMDiffOn
          contMDiffOn_id) (hFs'.mono inter_subset_left) fun x hx => ?_
      rw [← OpenPartialHomeomorph.univBall_target _ (Real.exp_pos _)]
      exact hx.2
    · rw [ha, isPreconnected_univ.connectedComponentIn trivial]
      trivial
    · filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds h4] with z hz
      obtain ⟨p, hp, rfl⟩ := b.image_source_eq_target.ge hz.1
      have h5 : (b.symm.trans (Join.lateEnd c)) (b p) = e (-(1 + p.1)⁻¹ + 1, p.2) :=
        congrArg (Join.lateEnd c) (b.left_inv hp)
      exact h5.trans ((congrArg (fun t => e (t, p.2)) (by ring)).trans
        (hae p.1 ((hb p).1 hp) p.2).symm)
  have h1 : HasFormIndex m.endAt k := by
    refine HasFormIndex.of_slice (N := K.Space) (J := 𝓡 3) (e := e) (a := a)
      (L.source_outgoing _) he m.ends.isEndSystem ?_ ha haT hS ?_ ?_ hk
    · obtain ⟨r, hr⟩ := m.exists_outgoing (.inr ())
      refine ⟨max r 0, _, (m.ends.endAt (.inr (.inr ()))).isIdentification.toIsIdentification,
        fun p hp => ?_⟩
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hp
      exact ⟨((m.ends.endAt (.inr (.inr ()))).mem_source_map p).2 (h2.trans_eq (one_mul _).symm),
        hr p h1⟩
    · ext x
      obtain ⟨q, hq, rfl⟩ := F.image_source_eq_target.ge (hF'.ge (mem_univ x))
      have hq1 : ‖q.1‖ < 1 := hF.le hq
      have h1 : F q ∈ a.target ↔ ‖q.1‖ < Real.exp (-Real.pi) := by
        rw [← mem_ball_zero_iff, ← OpenPartialHomeomorph.univBall_target _ (Real.exp_pos _)]
        refine ⟨fun h => ?_, fun h => ⟨F.map_source hq, ?_, trivial⟩⟩
        · exact F.left_inv hq ▸ h.2.1
        · exact (F.left_inv hq).symm ▸ h
      rw [h1, mem_compl_iff, ← not_le, not_iff_not]
      constructor
      · intro h2
        have h0 := (Real.exp_pos _).trans_le h2
        have hl := Real.log_neg h0 hq1
        have hl' : -Real.pi ≤ Real.log ‖q.1‖ := (Real.le_log_iff_exp_le h0).2 h2
        have ht : 2 ≤ 2 * Real.pi / -Real.log ‖q.1‖ :=
          (le_div_iff₀ (neg_pos.2 hl)).2 (by linarith)
        refine ⟨(2 * Real.pi / -Real.log ‖q.1‖ - 1, D.symm (direction q.1, q.2)),
          show 1 ≤ 2 * Real.pi / -Real.log ‖q.1‖ - 1 by linarith,
          (h _ (by linarith) _).trans (congrArg F ?_)⟩
        rw [D.apply_symm_apply, add_sub_cancel, inv_div, neg_div, neg_neg,
          mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.exp_log h0, norm_mul_direction]
      · rintro ⟨p, hp, hpq⟩
        have hp : 1 ≤ p.1 := hp
        have h2 : -Real.pi ≤ 2 * Real.pi * -(1 + p.1)⁻¹ := by
          have h3 : (1 + p.1)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
          nlinarith [Real.pi_pos]
        have h3 : 2 * Real.pi * -(1 + p.1)⁻¹ < 0 :=
          mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 (by positivity))
        have h4 : ‖(Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) * (D p.2).1 : ℂ)‖ =
            Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
          exact Real.norm_of_nonneg (Real.exp_pos _).le
        rw [← F.injOn (hF.ge (h4.trans_lt (Real.exp_lt_one_iff.2 h3))) hq
          ((h _ (one_pos.trans_le hp) p.2).symm.trans hpq), h4]
        exact Real.exp_le_exp.2 h2
    · exact ⟨0, hae⟩
  rwa [(hi m).unique m.ends.isEndSystem h1]

end FurtherProofs.InstantonKnot
