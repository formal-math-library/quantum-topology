/-
Isomorphisms of bundles over orbifolds which need not keep the metrics and the connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic

/-!
# Maps of bundles over orbifolds

An isomorphism of two bundles of quaternion algebras over a partial homeomorphism of orbifolds
carries sections, one-forms and connections of the second bundle to the first one.  The frames
correspond with matrices, and the reference connections differ by a one-form.  The derivative at a
singular point is only determined up to the isotropy, so the matrices belong to the same lift as the
isomorphisms of the fibres.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap F' F j U B b`: maps of bundles with the
  matrices `B` and the difference `b` of the connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- Over the lift `e` of `j` near `x` the isomorphisms `W`, the matrices `C` and the one-form `c`
are a map of the bundles over the manifolds.  At the regular points and at the chosen point over `x`
they are given by `U`, `B` and `b`. -/
structure IsBundleMapLift (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : X' → Matrix (Fin n) (Fin n) ℝ)
    (b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) (W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ)
    (c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop extends OrbifoldSpace.IsLift j x e where
  isBundleMap : F'.onCover.IsBundleMap F.onCover e W C c
  apply_eq {y : Cover I' X'} : y ∈ e.source → y ∈ insert (lift x) regular →
    W y = U (proj y) ∧ C y = B (proj y) ∧ c y = b (proj y)

/-- The isomorphisms `U x` of the fibres over `x` and `j x` are a map of bundles over `j`.  The
frames correspond with the matrices `B` and the connections up to the one-form `b`. -/
structure IsBundleMap (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : X' → Matrix (Fin n) (Fin n) ℝ)
    (b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  exists_lift {x : X'} : x ∈ j.source → ∃ e W C c, F'.IsBundleMapLift F j U B b x e W C c
  map_mul (x : X') (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  re_eq_zero (x : X') (i : Fin n) : (b x i).re = 0

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ} {c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The matrices of a map of bundles over the manifolds are the derivative. -/
theorem derivMatrix_eq_of_isBundleMap (h : F'.onCover.IsBundleMap F.onCover e W C c)
    {y : Cover I' X'} (hy : y ∈ e.source) : T'.cover.derivMatrix T.cover e y = C y :=
  T.cover.eq_of_sum_smul_frame_eq (x := e y) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
      (h.mfderiv_frame i hy)

namespace IsBundleMapLift

variable (h : F'.IsBundleMapLift F j U B b x e W C c)
include h

/-- The inverse of the isomorphisms in gauges. -/
private theorem contMDiffAt_inverse {k : T.cover.Index} {l : T'.cover.Index}
    (hk : e (lift x) ∈ T.cover.source k) (hl : lift x ∈ T'.cover.source l) :
    ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun y => (F'.cover.readMap F.cover e W k l y).inverse) (lift x) := by
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.cover.readMap F.cover e W k l (lift x)) := contDiffAt_map_inverse _
  exact h1.comp_contMDiffAt (h.isBundleMap.isCovered k l _ h.lift_mem_source hk hl)

/-- Sections are carried by linear maps between the fibres. -/
theorem isFibreLift : F'.toMetricBundle.IsFibreLift F.toMetricBundle j (fun y => (U y).symm) x e
    fun y => (W y).symm where
  toIsLift := h.toIsLift
  exists_read := by
    have hk : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) :=
      h.apply_lift ▸ T.cover.mem_source_index _
    refine ⟨_, h.contMDiffAt_inverse hk (T'.cover.mem_source_index _), .of_forall fun y v => ?_⟩
    rw [InstantonKnot.MetricBundle.readMap, ContinuousLinearMap.inverse_equiv]
    simp
  apply_eq hy hy' := by rw [(h.apply_eq hy hy').1]

/-- The matrices between the frames of two gauges. -/
private theorem pushMatrix_eq {k : T.cover.Index} {l : T'.cover.Index} {y : Cover I' X'}
    (hy : y ∈ e.source) (hk : e y ∈ T.cover.source k) :
    T'.cover.pushMatrix T.cover e k l (e y) * T.cover.turn k (e y) = T'.cover.turn l y * C y := by
  rw [InstantonKnot.MetricFrame.pushMatrix_eq l hk fun i =>
    (InstantonKnot.push_apply (T'.cover.frame i) hy).trans (h.isBundleMap.mfderiv_frame i hy),
    e.left_inv hy, Matrix.mul_assoc, T.cover.transpose_mul_turn, mul_one]

/-- One-forms are carried by linear maps between the fibres. -/
theorem isFibreLift_forms : F'.forms.IsFibreLift F.forms j (fun y => formMap (B y) (U y).symm) x e
    fun y => formMap (C y) (W y).symm where
  toIsLift := h.toIsLift
  exists_read := by
    have hk : e (lift x) ∈ T.cover.source (T.cover.index (lift (j x))) :=
      h.apply_lift ▸ T.cover.mem_source_index _
    refine ⟨_, MetricBundle.contMDiffAt_formMap (fun i m => h.toIsLift.contMDiffAt_pushMatrix
      h.lift_mem_source hk (T'.cover.mem_source_index _) i m)
        (h.contMDiffAt_inverse hk (T'.cover.mem_source_index _)), ?_⟩
    filter_upwards [(e.isOpen_inter_preimage (T.cover.isOpen_source _)).mem_nhds
      ⟨h.lift_mem_source, hk⟩] with y hy v
    refine PiLp.ext fun i => ?_
    refine (F'.cover.forms_turn_apply _ y _ i).trans ?_
    rw [InstantonKnot.MetricBundle.readMap, ContinuousLinearMap.inverse_equiv,
      InstantonKnot.formMap_apply]
    have h1 (p : Fin n) : F.forms.cover.turn (T.cover.index (lift (j x))) (e y) v p =
        ∑ m, T.cover.turn (T.cover.index (lift (j x))) (e y) p m •
          F.cover.turn (T.cover.index (lift (j x))) (e y) (v m) := F.cover.forms_turn_apply _ _ v p
    simp only [h1, InstantonKnot.formMap_apply, map_sum, map_smul,
      InstantonKnot.sum_smul_sum_smul, h.pushMatrix_eq hy.1 hy.2]
    simp
  apply_eq hy hy' := by rw [(h.apply_eq hy hy').1, (h.apply_eq hy hy').2.1]

/-- The matrices are the derivative of the lift. -/
theorem derivMatrix_eq : T'.cover.derivMatrix T.cover e (lift x) = B x := by
  have h1 := (h.apply_eq h.lift_mem_source (mem_insert _ _)).2.1
  rwa [proj_lift, ← derivMatrix_eq_of_isBundleMap h.isBundleMap h.lift_mem_source] at h1

/-- The inverse of a map of bundles over a lift which keeps the orientation. -/
theorem symm (hj : T'.cover.IsPositive T.cover e) :
    F.IsBundleMapLift F' j.symm (fun y => (U (j.symm y)).symm) (fun y => (B (j.symm y))⁻¹)
      (fun y => -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y))) (j x)
      e.symm (fun y => (W (e.symm y)).symm) (fun y => (C (e.symm y))⁻¹)
      fun y => -formMap (C (e.symm y))⁻¹ (W (e.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (c (e.symm y)) where
  toIsLift := h.toIsLift.symm
  isBundleMap := h.isBundleMap.symm hj
  apply_eq {y} hy hy' := by
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    obtain ⟨h1, h2, h3⟩ := h.apply_eq hz (hy'.imp (fun h2 => e.injOn hz h.lift_mem_source
      (h2.trans h.apply_lift.symm)) (h.mem_regular_iff hz).1)
    simp only [e.left_inv hz, h1, h2, h3, h.proj_apply hz, j.left_inv (h.proj_mem_source hz),
      and_self]

end IsBundleMapLift

namespace IsBundleMap

variable (h : F'.IsBundleMap F j U B b)
include h

/-- Sections are carried by linear maps between the fibres. -/
theorem isFibreMap : F'.toMetricBundle.IsFibreMap F.toMetricBundle j fun y => (U y).symm :=
  fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    exact ⟨e, _, he.isFibreLift⟩

/-- One-forms are carried by linear maps between the fibres. -/
theorem isFibreMap_forms :
    F'.forms.IsFibreMap F.forms j fun y => formMap (B y) (U y).symm := fun x hx => by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact ⟨e, _, he.isFibreLift_forms⟩

variable [I.Boundaryless] [I'.Boundaryless] {φ : X → ℍ[ℝ]} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Smooth sections are carried to smooth sections. -/
theorem isSmoothAt_comp (hx : x ∈ j.source) (hφ : F.IsSmoothAt φ (j x)) :
    F'.IsSmoothAt (fun y => (U y).symm (φ (j y))) x :=
  h.isFibreMap.isSmoothAt hx hφ

/-- **Smooth one-forms are carried to smooth one-forms.** -/
theorem isSmoothAt_form (hx : x ∈ j.source) (hA : F.forms.IsSmoothAt A (j x)) :
    F'.forms.IsSmoothAt (fun y => formMap (B y) (U y).symm (A (j y))) x :=
  h.isFibreMap_forms.isSmoothAt hx hA

omit [I.Boundaryless] in
/-- The difference of the connections is that on the manifold. -/
theorem shift_eventuallyEq (he : F'.IsBundleMapLift F j U B b x e W C c) :
    b ∘ proj =ᶠ[𝓝 (lift x)] c := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  have hb {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}
      {W : Cover I' X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Cover I' X' → Matrix (Fin n) (Fin n) ℝ}
      {c : Cover I' X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      (he : F'.IsBundleMapLift F j U B b x e W C c) :
      b ∘ proj =ᶠ[𝓝[insert (lift x) regular] lift x] c := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he.lift_mem_source)] with y hy hye
      using (he.apply_eq hye hy).2.2.symm
  refine MetricBundle.eventuallyEq_of_exists (F := F'.forms) ?_
    (he.isBundleMap.isSmoothAt_shift he.lift_mem_source)
    ((hb he).filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
  filter_upwards [j.open_source.mem_nhds he.mem_source] with y hy
  obtain ⟨e₁, W₁, C₁, c₁, h₁⟩ := h.exists_lift hy
  exact ⟨c₁, h₁.isBundleMap.isSmoothAt_shift h₁.lift_mem_source, hb h₁⟩

omit [I.Boundaryless] in
/-- **The difference of the connections is smooth.** -/
theorem isSmoothAt_shift (hx : x ∈ j.source) : F'.forms.IsSmoothAt b x := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ E'
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq
    (he.isBundleMap.isSmoothAt_shift he.lift_mem_source) (h.shift_eventuallyEq he)

/-- **Covariant derivatives** of sections which are carried over. -/
theorem deriv_comp (i : Fin n) (hx : x ∈ j.source) (hφ : F.IsDiffAt φ (j x)) :
    F'.deriv i (fun y => (U y).symm (φ (j y))) x =
      (U x).symm (∑ l, B x i l • F.deriv l φ (j x)) - ⁅b x i, (U x).symm (φ (j x))⁆ := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap.eventuallyEq he.isFibreLift hφ
  obtain ⟨h2, h3, h4⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h5 : F.cover.IsDiffAt (φ ∘ proj) (e (lift x)) := by
    rw [he.apply_lift]
    exact hφ.lift
  refine (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i).trans
    ((he.isBundleMap.deriv_comp i he.lift_mem_source h5).trans ?_)
  rw [h2, h3, h4, he.apply_lift, Function.comp_apply, proj_lift, proj_lift]
  rfl

/-- **Gauge transforms correspond.** -/
theorem gaugeTransform_eq {u : X → ℍ[ℝ]} (hx : x ∈ j.source) (hu : F.IsDiffAt u (j x))
    (h0 : u (j x) ≠ 0) : F'.gaugeTransform (fun y => (U y).symm (u (j y)))
        (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      formMap (B x) (U x).symm (F.gaugeTransform u A (j x)) + b x := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap.eventuallyEq he.isFibreLift hu
  obtain ⟨h2, h3, h4⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
  have h5 : F.cover.IsDiffAt (u ∘ proj) (e (lift x)) := by
    rw [he.apply_lift]
    exact hu.lift
  have h6 := he.isBundleMap.gaugeTransform_eq (A := A ∘ proj) he.lift_mem_source h5 (by
    rwa [he.apply_lift, Function.comp_apply, proj_lift])
  have h7 := gaugeTransform_proj (F := F) (y := lift (j x)) (by rwa [proj_lift]) A
  rw [proj_lift] at h7
  rw [h2, h3, h4, he.apply_lift, proj_lift, ← h7] at h6
  refine Eq.trans (PiLp.ext fun i => ?_) h6
  rw [gaugeTransform_apply, InstantonKnot.QuaternionBundle.gaugeTransform_apply, h2, h3, h4,
    he.apply_lift, Function.comp_apply, Function.comp_apply, proj_lift, proj_lift]
  exact congrArg (_ + _ * ·) (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h1 i)

omit [I.Boundaryless] in
/-- The matrices have a positive determinant if the orientations agree. -/
theorem det_pos (hj : T'.IsPositive T j) (hx : x ∈ j.source) : 0 < (B x).det := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact he.derivMatrix_eq ▸ hj.det_pos he.toIsLift he.lift_mem_source

omit [I.Boundaryless] in
/-- The matrices of an isometry are rotations. -/
theorem mem_specialOrthogonalGroup (hj : T'.IsIsometry T j) (hx : x ∈ j.source) :
    B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  exact he.derivMatrix_eq ▸ hj.derivMatrix_mem he.toIsLift he.lift_mem_source

omit [I.Boundaryless] in
/-- **The inverse of a map of bundles.** -/
theorem symm (hj : T'.IsPositive T j) : IsBundleMap F F' j.symm (fun y => (U (j.symm y)).symm)
    (fun y => (B (j.symm y))⁻¹)
    fun y => -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y)) where
  exists_lift {y} hy := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    exact ⟨_, _, _, _, he.symm (hj.cover he.toIsLift)⟩
  map_mul y p q := (U (j.symm y)).injective (by simp [h.map_mul])
  re_eq_zero y i := by
    rw [PiLp.neg_apply, Quaternion.re_neg, InstantonKnot.formMap_apply_eq,
      InstantonKnot.re_apply_of_map_mul (h.map_mul _),
      InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [h.re_eq_zero], neg_zero]

/-- **Other metrics** on the two orbifolds. -/
theorem stretch (G' : T'.Stretch) (G : T.Stretch) {R : X' → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x ∈ j.source, G'.toFun x * B x = R x * G.toFun (j x)) :
    IsBundleMap (F'.stretch G') (F.stretch G) j U R (G'.components b) where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, W, fun y => G'.toFun (proj y) * C y * (G.toFun (proj (e y)))⁻¹,
      G'.cover.components c, he.toIsLift, he.isBundleMap.stretch G'.cover G.cover fun y _ => ?_,
      fun {y} hy hy' => ?_⟩
    · exact (Matrix.nonsing_inv_mul_cancel_right _ _ (G.det_pos _).ne'.isUnit).symm
    · obtain ⟨h1, h2, h3⟩ := he.apply_eq hy hy'
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, hR _ (he.proj_mem_source hy), he.proj_apply hy,
          Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos _).ne'.isUnit]
      · exact congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => WithLp.toLp 2 fun i =>
          ∑ l, G'.toFun (proj y) i l • a l) h3
  map_mul := h.map_mul
  re_eq_zero x i := InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [h.re_eq_zero]

omit h [I.Boundaryless] [I'.Boundaryless] in
/-- One-forms and connections along the frames of other metrics. -/
theorem components_eq {G' : T'.Stretch} {G : T.Stretch} {R : X' → Matrix (Fin n) (Fin n) ℝ}
    (hR : G'.toFun x * B x = R x * G.toFun (j x)) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    G'.components (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      formMap (R x) (U x).symm (G.components A (j x)) + G'.components b x := by
  ext i : 1
  have h1 : ∑ l, R x i l • ∑ m, G.toFun (j x) l m • A (j x) m =
      ∑ l, G'.toFun x i l • ∑ m, B x l m • A (j x) m := by
    rw [← InstantonKnot.sum_mul_smul, ← hR, InstantonKnot.sum_mul_smul]
  simp only [PiLp.add_apply, InstantonKnot.formMap_apply_eq, MetricFrame.Stretch.components_apply,
    smul_add, Finset.sum_add_distrib, h1, map_sum, map_smul]

end IsBundleMap

end FurtherProofs.Orbifold.QuaternionBundle
