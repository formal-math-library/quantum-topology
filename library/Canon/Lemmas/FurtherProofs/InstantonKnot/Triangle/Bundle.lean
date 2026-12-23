/-
The bundle on the closed four-manifold of a surgery triangle.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Surgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedPositive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.SliceLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Traces

/-!
# The bundle of a surgery triangle

The three manifolds of a surgery triangle are levels of one closed four-manifold.  It has an
orientation and a bundle of quaternion algebras which are the given ones along the necks.

## Main definition

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle`: the bundles of the triangle.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_bundle`: the bundle for a given solid torus.
* `FurtherProofs.InstantonKnot.IsTriangle.exists_isBundle`: the bundle for a framed knot.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Circuit

theorem disjoint_arc : Pairwise (Function.onFun Disjoint arc) := by
  refine fun k l hkl => disjoint_left.2 fun z (hk : _ < (-1 / 2 : ℝ)) (hl : _ < (-1 / 2 : ℝ)) => ?_
  have h1 (j : Fin 3) : ((z : ℂ) * conj (root j : ℂ)).re ≤ 1 := by
    simpa [Circle.norm_coe] using Complex.re_le_norm ((z : ℂ) * conj (root j : ℂ))
  have h2 := sum_re_mul_conj_root z
  rw [sum_eq _ k] at h2
  obtain rfl | rfl | rfl := eq_or k l
  · exact hkl rfl
  · linarith [h1 (k + 2)]
  · linarith [h1 (k + 1)]

/-- A matrix compares the lines along a neck. -/
theorem mul_mul_line_neck_ne_zero {Y Y' : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {τ : Circle × ℂ → Y} (hτ : IsTube τ)
    {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'} {k : Fin 3}
    (h : IsFilling k τ ψ τ') {Q : Y → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ q, Q (τ q) = !![1, 0; 0, 0]) (hQ' : IsLineField (𝓡 3) Q) {p : ℝ × Y'}
    (hp : p ∈ (neck hτ h).source) : filledLine ψ τ' Q (coreLine 0 k) p.2 *
      (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℂ) * line hτ Q (neck hτ h p) ≠ 0 :=
  mul_mul_line_ne_zero hQ' hτ h hQ (.inr ((target_neck hτ h).le ((neck hτ h).map_source hp)))
    (.inl (by rw [levelMap_neck hτ h hp]))

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y}
  (hτ : IsTube τ) {N : Fin 3 → FloerSlice}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) Y (N k).Space ∞} {τ' : ∀ k, Circle × ℂ → (N k).Space}
  (h : ∀ k : Fin 3, IsFilling k τ (ψ k) (τ' k)) {Q : Y → Matrix (Fin 2) (Fin 2) ℂ} {w : Set Y}
  (hQ : IsLineOf (𝓡 3) w Q) (hQτ : ∀ q, Q (τ q) = !![1, 0; 0, 0]) {c : ℝ} (hc : c ^ 2 ≤ 1 / 3)
  (hN : ∀ k, (N k).marked.curve = ψ k '' w ∪ τ' k '' {q | k = 1 ∧ q.2 = c * q.1})
  {o : Manifold.Orientation (𝓡 3) Y} (hτo : windOrientation.Preserves o (τ ∘ torusWind))
  (hψ : ∀ k, ∀ y ∈ hτ.exterior, o.PreservesAt (N k).marked.orientation (ψ k) y)
include hQ hQτ hc hN hτo hψ

/-- **The bundle on the closed four-manifold** of three fillings.  The second one has one more
curve, a parallel of the core. -/
theorem exists_bundle : ∃ (oC : Manifold.Orientation (𝓡 4) (Circuit hτ))
    (T : MetricFrame (𝓡 4) (Circuit hτ) 4) (F : QuaternionBundle T)
    (U : Circuit hτ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
    ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hτ) ∧
      (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)).Preserves oC (outer hτ) ∧
      T.IsOriented oC ∧ F.IsLineBy (line hτ Q) U ∧ ∀ k, ∃ V,
        (N k).bundle.IsLineBy (filledLine (ψ k) (τ' k) Q (coreLine 0 k)) V ∧
          ∀ p ∈ (neck hτ (h k)).source, (lineMap !![1, 0, 0; 0, 1, 0]
            (line hτ Q (neck hτ (h k) p)) (filledLine (ψ k) (τ' k) Q (coreLine 0 k) p.2)).trans
              (U (neck hτ (h k) p)) = V p.2 := by
  obtain ⟨oC, h1, h2⟩ := exists_orientation hτ hτo
  obtain ⟨T₀, hT₀⟩ := MetricFrame.exists_isOriented oC finrank_euclideanSpace_fin (by norm_num)
  have hc' : |c| < 1 := (sq_lt_one_iff_abs_lt_one c).1 (by linarith)
  have h3 (c : ℝ) (hc : |c| < 1) (k : Fin 3) := isLineOf_filledLine hτ.injective (h k) hQτ
    (fun q => coreLine_eq hc k) hQ (isLineOf_coreLine hc k)
  have h4 (k : Fin 3) : (N k).bundle.IsOfLine (filledLine (ψ k) (τ' k) Q (coreLine 0 k)) := by
    refine ((N k).isOfLine (hN k ▸ h3 c hc' k)).of_mul_mul_ne_zero (h3 0 (by simp) k).toIsLineField
      (A := 1) fun y => ?_
    exact filledLine_mul_filledLine_ne_zero hQ.toIsLineField (h k) hc k y
  choose V hV using fun k => (h4 k).exists_isLineBy
  have h5 : Pairwise (Function.onFun Disjoint fun k => (neck hτ (h k)).target) := fun k l hkl => by
    simp only [Function.onFun, target_neck]
    exact (disjoint_arc hkl).preimage _
  obtain ⟨T, F, U, hT, hF, hU⟩ :=
    (isLineField_line hτ hQτ hQ.toIsLineField).exists_lineMap_trans_eq T₀
      (fun k => ((N k).isOriented.cylinder).isPositive hT₀ (contMDiffOn_neck hτ (h k))
        (contMDiffOn_neck_symm hτ (h k)) fun p hp => preservesAt_neck hτ (h k) h2 (hψ k) hp)
      h5 (fun k => (hV k).cylinder) fun k p hp => mul_mul_line_neck_ne_zero hτ (h k) hQτ
        hQ.toIsLineField hp
  exact ⟨oC, T, F, U, h1, h2, hT₀.of_isPositive hT, hF, fun k => ⟨V k, hV k, hU k⟩⟩

end Circuit

theorem hasFDerivAt_disc_zero : HasFDerivAt disc (.id ℝ ℂ) (0 : ℂ) := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) 0 := by
    refine DifferentiableAt.inv (DifferentiableAt.sqrt ?_ (by simp)) (by simp)
    exact (differentiableAt_const _).add ((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) 0)
  refine (h1.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
  ext
  simp

theorem disc_apply_half : disc ((√3)⁻¹ : ℝ) = 1 / 2 := by
  have h1 : ‖(((√3)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 3⁻¹ := by
    rw [Complex.norm_real, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h2 : (√(1 + 3⁻¹))⁻¹ * (√3)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, ← Real.sqrt_mul (by norm_num), show (1 + 3⁻¹) * 3 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  rw [disc_apply, h1, Complex.real_smul, ← Complex.ofReal_mul, h2]
  simp

/-- The solid torus of a framed knot is positive. -/
theorem preserves_unroll {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {κ : ℝ × ℂ → Y}
    (h : Clasper.IsFramedTubes o fun _ : Unit => κ) (hτ : IsTube (unroll κ)) :
    windOrientation.Preserves o (unroll κ ∘ torusWind) := by
  obtain ⟨-, hs, ho, hi⟩ := h
  have h1 : unroll κ ∘ torusWind = κ ∘ Prod.map id disc := funext fun q =>
    (hi () () _ ⟨trivial, Metric.ball_subset_closedBall (disc_mem q.2)⟩ _
      ⟨trivial, Metric.ball_subset_closedBall (disc_mem q.2)⟩).2 ⟨rfl, rfl,
        (exp_arg_circle _).trans (Circle.coe_exp q.1)⟩
  have h2 : HasFDerivAt (Prod.map id disc) (.id ℝ (ℝ × ℂ)) (0 : ℝ × ℂ) :=
    HasFDerivAt.congr_fderiv (HasFDerivAt.prodMap (f := (id : ℝ → ℝ)) (f₂ := disc) (0 : ℝ × ℂ)
      (hasFDerivAt_id (0 : ℝ)) hasFDerivAt_disc_zero) (by ext <;> simp)
  have h3 : (0 : ℝ × ℂ) ∈ univ ×ˢ Metric.ball (0 : ℂ) 1 := ⟨trivial, by simp⟩
  have h4 : Prod.map id disc (0 : ℝ × ℂ) = 0 := Prod.ext rfl (by simp [disc_apply])
  have h5 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ (0 : ℝ × ℂ) := (hs ()).contMDiffAt
    (Filter.mem_of_superset ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds h3)
      (prod_mono_right Metric.ball_subset_closedBall))
  have h6 : windOrientation.PreservesAt o (unroll κ ∘ torusWind) 0 := by
    rw [h1]
    refine Orientation.PreservesAt.comp (h4.symm ▸ ho () 0 h3)
      (Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (h4.symm ▸ h5.mdifferentiableAt (by simp)) h2.differentiableAt.mdifferentiableAt
    rw [h2.fderiv]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℝ × ℂ)).symm
  exact fun q => h6.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun q _ => (isLocalDiffeomorph_torusWind q).comp _ _ (hτ.isLocalDiffeomorph _)) (mem_univ _)
    (mem_univ q)

namespace IsTriangle

open Clasper Circuit

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space}

/-- The bundle on the closed four-manifold of the triangle: it is that of a line which is dual to
the curve of the first manifold off the solid torus, and along the necks its fibres are those of the
three manifolds. -/
structure IsBundle (h : IsTriangle N κ f ν f' ν' hτ ψ τ') {T : MetricFrame (𝓡 4) (Circuit hτ) 4}
    (F : QuaternionBundle T) : Prop where
  exists_isOriented : ∃ o : Manifold.Orientation (𝓡 4) (Circuit hτ),
    ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves o (plane hτ) ∧
      (Surface.circleOrientation.prod ((N 0).marked.orientation.restrictOpens
        hτ.exterior)).Preserves o (outer hτ) ∧ T.IsOriented o
  exists_isLineBy : ∃ (Q : (N 0).Space → Matrix (Fin 2) (Fin 2) ℂ)
    (U : Circuit hτ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsLineOf (𝓡 3) (N 0).marked.curve Q ∧
      (∀ q, Q (unroll κ q) = !![1, 0; 0, 0]) ∧ F.IsLineBy (line hτ Q) U ∧ ∀ k, ∃ V,
        (N k).bundle.IsLineBy (filledLine (ψ k) (τ' k) Q (coreLine 0 k)) V ∧
          ∀ p ∈ (neck hτ (h.isFilling k)).source, (lineMap !![1, 0, 0; 0, 1, 0]
            (line hτ Q (neck hτ (h.isFilling k) p))
            (filledLine (ψ k) (τ' k) Q (coreLine 0 k) p.2)).trans
              (U (neck hτ (h.isFilling k) p)) = V p.2

variable (h : IsTriangle N κ f ν f' ν' hτ ψ τ')
include h

/-- The curve of the second manifold contains a parallel of the core of the solid torus. -/
theorem range_parallel_eq :
    range (fun s : ℝ => ν (s, 1 / 2)) = τ' 1 '' {q | q.2 = ((√3)⁻¹ : ℝ) * q.1} := by
  obtain ⟨ψ₁, h1, h1'⟩ := exists_isRefilling h.fst.isFramedSurgery
  have h2 (p : Circle × ℂ) (hp : p.2 ≠ 0) : τ' 1 p = unroll ν (spin.symm p) := by
    have h3 := turn_snd_ne_zero_iff.2 (turn_snd_ne_zero_iff.2 hp)
    have h4 := (h.isFilling 1).apply_tube _ h3
    have h5 := h1.apply_tube _ h3
    rw [h1', ← h.eq_one _ (hτ.tube_mem_exterior_iff.2 h3), h4] at h5
    rwa [Fin.val_one, Function.iterate_one, turn_turn_turn hp] at h5
  have h3 : ((√3)⁻¹ : ℝ) ≠ 0 := by simp
  have h4 (a : Circle) : τ' 1 (a, ((√3)⁻¹ : ℝ) * a) = ν (Complex.arg a, 1 / 2) := by
    rw [h2 _ (by simp), ← disc_apply_half]
    refine congrArg (fun w => ν (Complex.arg a, disc w)) ?_
    show conj (a : ℂ) * (((√3)⁻¹ : ℝ) * a) = _
    linear_combination ((√3)⁻¹ : ℝ) * conj_mul_circle a
  have h5 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := disc_apply_half ▸ disc_mem _
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    refine ⟨(Circle.exp s, ((√3)⁻¹ : ℝ) * Circle.exp s), rfl, (h4 _).trans ?_⟩
    exact (h.fst.isFramedSurgery.2.2.2.2.2.2.1 () () _ ⟨trivial, h5⟩ _ ⟨trivial, h5⟩).2 ⟨rfl, rfl,
      (exp_arg_circle _).trans (Circle.coe_exp s)⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, (h4 q.1).symm.trans (congrArg (τ' 1) (Prod.ext rfl hq.symm))⟩

/-- The three manifolds of the triangle have the same orientation off the solid tori. -/
theorem preservesAt (k : Fin 3) {y} (hy : y ∈ hτ.exterior) :
    (N 0).marked.orientation.PreservesAt (N k).marked.orientation (ψ k) y := by
  have hcore : y ∉ GraphClasper.tubeCores fun _ : Unit => κ := by
    rw [tubeCores_eq_range fun s t hst => (h.fst.isFramedSurgery.1.2.2.2 () () (s, 0) (by simp)
      (t, 0) (by simp)).2 ⟨rfl, rfl, hst⟩]
    exact hy
  have h1 := hτ.exterior.isOpen.mem_nhds hy
  fin_cases k
  · exact ((N 0).marked.orientation.preservesAt_id y).congr_of_eventuallyEq
      (by filter_upwards [h1] with z hz using (h.eq_zero z hz).symm)
  · exact (h.fst.isFramedSurgery.2.2.2.1 y hcore).congr_of_eventuallyEq
      (by filter_upwards [h1] with z hz using (h.eq_one z hz).symm)
  · refine (h.snd.isFramedSurgery.2.2.2.1 y ?_).congr_of_eventuallyEq
      (by filter_upwards [h1] with z hz using (h.eq_two z hz).symm)
    simpa [GraphClasper.tubeCores, turnedTube] using hcore

namespace IsBundle

variable {h} {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T} (hF : h.IsBundle F)
include hF

theorem exists_isOfLine : ∃ Q, IsLineOf (𝓡 3) (N 0).marked.curve Q ∧
    (∀ q, Q (unroll κ q) = !![1, 0; 0, 0]) ∧ F.IsOfLine (line hτ Q) := by
  obtain ⟨Q, U, h1, h2, h3, -⟩ := hF.exists_isLineBy
  exact ⟨Q, h1, h2, h3.isOfLine⟩

/-- Along the necks the bundle is the given one. -/
theorem agreesAlong (k : Fin 3) :
    (N k).bundle.cylinder.AgreesAlong F.toMetricBundle (neck hτ (h.isFilling k)) := by
  obtain ⟨o, -, h1, h2⟩ := hF.exists_isOriented
  obtain ⟨Q, U, h3, h4, h5, h6⟩ := hF.exists_isLineBy
  obtain ⟨V, h7, h8⟩ := h6 k
  refine h7.cylinder.agreesAlong_of_lineMap h5 ((N k).isOriented.cylinder.isPositive h2
    (contMDiffOn_neck hτ (h.isFilling k)) (contMDiffOn_neck_symm hτ (h.isFilling k)) fun p hp =>
      preservesAt_neck hτ (h.isFilling k) h1 (fun y hy => h.preservesAt k hy) hp)
    (fun p hp => mul_mul_line_neck_ne_zero hτ (h.isFilling k) h4 h3.toIsLineField hp) h8

end IsBundle

/-- **The bundle of a surgery triangle exists.** -/
theorem exists_isBundle : ∃ (T : MetricFrame (𝓡 4) (Circuit hτ) 4) (F : QuaternionBundle T),
    h.IsBundle F := by
  have hT : IsCompact (solidTorus κ) := by
    obtain ⟨K, T, rfl⟩ := h.fst.exists_tube
    have h1 := T.isCompact_closedTube
    rwa [Knot.Tube.closedTube, ← iSup_eq_iUnion, iSup_unique] at h1
  obtain ⟨P, hP⟩ := Official.exists_isLineOf (N 0).marked.orientation (N 0).marked.isTransverseCurve
  obtain ⟨Q, hQ, hQT⟩ := hP.exists_forall_eq hT.isClosed h.fst.disjoint.symm
  have hQτ (q : Circle × ℂ) : Q (unroll κ q) = !![1, 0; 0, 0] :=
    hQT _ ⟨_, ⟨trivial, Metric.ball_subset_closedBall (disc_mem q.2)⟩, rfl⟩
  have hw {y} (hy : y ∈ (N 0).marked.curve) : y ∈ hτ.exterior := fun ⟨a, ha⟩ =>
    disjoint_left.1 h.fst.disjoint hy (ha ▸ ⟨_, ⟨trivial, Metric.ball_subset_closedBall
      (disc_mem 0)⟩, rfl⟩)
  have hN (k : Fin 3) : (N k).marked.curve = ψ k '' (N 0).marked.curve ∪
      τ' k '' {q | k = 1 ∧ q.2 = ((√3)⁻¹ : ℝ) * q.1} := by
    fin_cases k
    · have h1 : ψ 0 '' (N 0).marked.curve = (N 0).marked.curve :=
        (image_congr fun y hy => h.eq_zero y (hw hy)).trans (image_id' _)
      simp [h1]
    · have h1 : ψ 1 '' (N 0).marked.curve = f '' (N 0).marked.curve :=
        image_congr fun y hy => h.eq_one y (hw hy)
      refine h.curve_fst.trans ((congrArg₂ _ h1.symm h.range_parallel_eq).trans ?_)
      simp
    · have h1 : ψ 2 '' (N 0).marked.curve = f' '' (N 0).marked.curve :=
        image_congr fun y hy => h.eq_two y (hw hy)
      simpa [h1] using h.curve_snd
  obtain ⟨o, T, F, U, h3, h3', h4, h5, h6⟩ := exists_bundle hτ h.isFilling hQ hQτ (c := (√3)⁻¹)
    (by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]) hN
    (preserves_unroll h.fst.isFramedSurgery.1 hτ) fun k y hy => h.preservesAt k hy
  exact ⟨T, F, ⟨o, h3, h3', h4⟩, ⟨Q, U, hQ, hQτ, h5, h6⟩⟩

end IsTriangle

end FurtherProofs.InstantonKnot
