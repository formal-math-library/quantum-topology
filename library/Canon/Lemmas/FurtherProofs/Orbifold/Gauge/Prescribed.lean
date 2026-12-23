/-
Metrics and connections over orbifolds which are prescribed along a piece.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Prescribed metrics and connections over orbifolds

Let a bundle over an orbifold be isomorphic to others along disjoint open pieces.  Then there are a
metric and a connection on it which are those of the others near given closed parts of the pieces.
If two pieces cover the orbifold and their bundles agree on the overlap, then there are a metric and
a connection which are the given ones on both.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification`: one piece.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_of_trans`: nothing changes
  where the bundle is already that of the piece.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_of_isIsometry`: the metric is
  kept if the piece is isometric.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_isIdentification`: several pieces.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_pair`: two pieces which overlap
  and cover the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MeasureTheory
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} [I'.Boundaryless]

namespace QuaternionBundle

/-- The identity lifts to the identity. -/
private theorem isLift_refl (y : X) : OrbifoldSpace.IsLift (I := I) (I' := I) (.refl X) y
    (OpenPartialHomeomorph.ofSet (proj ⁻¹' univ) (isOpen_univ.preimage continuous_proj)) :=
  (isLift_ofSet isOpen_univ (mem_univ y)).of_eqOnSource ⟨rfl, fun _ _ => rfl⟩

/-- Frames which are combinations of the given ones. -/
private theorem mfderiv_id_frame {T₁ : MetricFrame I X n} {B : X → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i z, T₁.cover.frame i z = ∑ l, B (proj z) i l • T.cover.frame l z) (i : Fin n)
    (z : Cover I X) :
    mfderiv I I id z (T₁.cover.frame i z) = ∑ l, B (proj z) i l • T.cover.frame l z := by
  rw [mfderiv_id, ← h]
  rfl

/-- Frames which are combinations of the given ones, with positive determinant. -/
private theorem isPositive_refl {T₁ : MetricFrame I X n} {B : X → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ y, 0 < (B y).det)
    (h : ∀ i z, T₁.cover.frame i z = ∑ l, B (proj z) i l • T.cover.frame l z) :
    T₁.IsPositive T (.refl X) := fun y _ => ⟨_, isLift_refl y, contMDiff_id.contMDiffOn,
  contMDiff_id.contMDiffOn, fun z _ => ⟨B (proj z), hB _, fun i => mfderiv_id_frame h i z⟩⟩

/-- A bundle is identified with another one where the frames and the gauges agree. -/
private theorem isIdentification_ofSet {T₁ : MetricFrame I X n} {F₁ : QuaternionBundle T₁}
    {s : Set X} (hs : IsOpen s) (g : T.cover.Index → T₁.cover.Index)
    (hg : ∀ k, T.cover.source k ⊆ T₁.cover.source (g k))
    (hT : ∀ i z, proj z ∈ s → T₁.cover.frame i z = T.cover.frame i z)
    (ht : ∀ k z, proj z ∈ s → F₁.cover.turn (g k) z = F.cover.turn k z)
    (hf : ∀ k i z, proj z ∈ s → F₁.cover.form (g k) i z = F.cover.form k i z) :
    F.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet s hs) :=
  fun _ hy => ⟨_, .of_cover (isLift_ofSet hs hy)
    (InstantonKnot.MetricBundle.isIdentification_of_gauge ⟨contMDiff_id.contMDiffOn,
      contMDiff_id.contMDiffOn, fun i z hz => by
        show mfderiv I I id z (T.cover.frame i z) = T₁.cover.frame i z
        rw [mfderiv_id, hT i z hz]
        rfl⟩ g (fun k _ _ hk => hg k hk) ht hf)⟩

/-- An isometry which is covered by the identity of the fibres carries frames to frames, after a
change of the frames of the orbifold and of the fibres at the singular points.  The change is not
needed where the bundles are already identified. -/
private theorem exists_isBundleMap_refl (hj : T'.IsIsometry T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) {D : Set X}
    (hD : IsOpen D) {s : Set X'} (hs : IsOpen s)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs))
    (hsD : ∀ x ∈ j.source, j x ∈ D → x ∈ s) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      F'.IsBundleMap F₁ j (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b ∧ T₁.IsIsometry T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) (fun _ => .refl ℝ ℍ[ℝ]) ∧
        ∀ t, ∀ ht : IsOpen t, t ∩ j.target ⊆ D → F.toMetricBundle.IsIdentification
          F₁.toMetricBundle (OpenPartialHomeomorph.ofSet t ht) := by
  obtain ⟨S, R, ⟨hS, hSm⟩, hRm, hlift, hRU, h1⟩ :=
    hU.exists_measurable_of_isIdentification hj hD hs h hsD
  have hRmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
      obtain ⟨e, W, he, -⟩ := hlift x hx
      have h2 := he.apply_eq he.lift_mem_source (mem_insert _ _)
      rw [proj_lift] at h2
      rw [← Function.comp_apply (f := R) (g := j), ← h2]
      refine map_mul_of_isCoveredLift he (fun z hz hr p q => ?_) he.lift_mem_source p q
      rw [Function.comp_apply, hRU z hr (he.proj_mem_source hz)]
      rfl
    · rw [(h1 y (.inl hy)).2]
      rfl
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F) (F' := F') hj.isPositive
    (fun x => hRmul (j x)) hlift
  have hR (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hR' (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hRmul])
  have h2 := hb.regauge (R := fun y => (R y).symm) hS hSm hR hR'
  set T₁ := T.regauge S hS hSm
  set F₁ := F.regauge hS hSm (fun y => (R y).symm) hR hR'
  have h3 : F'.IsBundleMap F₁ j (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b := by
    have h4 (x : X') : S (j x) * (S (j x))ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hS (j x))).1
    simpa only [Function.comp_apply, LinearIsometryEquiv.self_trans_symm, h4] using h2
  have h4 {t : Set X} (hd : t ∩ j.target ⊆ D) {y : X} (hy : y ∈ t) :
      S y = 1 ∧ R y = .refl ℝ ℍ[ℝ] :=
    h1 y (or_iff_not_imp_left.2 fun h => hd ⟨hy, not_not.1 h⟩)
  refine ⟨T₁, F₁, b, h3, fun y _ => ⟨_, isLift_refl y, contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun z _ => ⟨S (proj z), hS _, fun i =>
      mfderiv_id_frame (T₁ := T₁) (fun _ _ => rfl) i z⟩⟩, fun y _ => ?_,
    fun t ht hd => isIdentification_ofSet ht id (fun _ => subset_rfl) (fun i z hz => ?_)
      (fun k z hz => ?_) fun k i z hz => ?_⟩
  · by_cases hy : y ∈ j.target
    · obtain ⟨e, W, he⟩ := hU.symm.trans h3.isCovered y ⟨hy, j.map_target hy⟩
      exact ⟨e, W, he.congr fun z hz =>
        ⟨mem_univ _, (j.right_inv (he.proj_mem_source hz).1).symm, rfl⟩⟩
    · refine ⟨_, fun z => (R (proj z)).symm, isLift_refl y, fun k l z _ hk hl => ?_,
        fun {z} _ hz => ?_⟩
      · exact (F.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun w =>
          ContinuousLinearMap.ext fun p =>
            congrArg (F.cover.turn k w) ((R (proj w)).apply_symm_apply _))
      · suffices h4 : R (proj z) = .refl ℝ ℍ[ℝ] by rw [h4]; rfl
        obtain rfl | hr := hz
        · rw [proj_lift, (h1 y (.inl hy)).2]
        · by_cases hz : proj z ∈ j.target
          · obtain ⟨x, hx, hxz⟩ : ∃ x ∈ j.source, j x = proj z :=
              ⟨_, j.map_target hz, j.right_inv hz⟩
            obtain ⟨e, W, he, -⟩ := hlift x hx
            have h4 := hRU (lift x) ((he.mem_regular_iff he.lift_mem_source).1 (by
              rwa [he.apply_lift, hxz, lift_mem_regular_iff])) (by rwa [proj_lift])
            rwa [proj_lift, hxz] at h4
          · exact (h1 _ (.inl hz)).2
  · show ∑ l, S (proj z) i l • T.cover.frame l z = T.cover.frame i z
    rw [(h4 hd hz).1]
    simp [Matrix.one_apply]
  · show (R (proj z)).symm.symm.trans (F.cover.turn k z) = F.cover.turn k z
    rw [(h4 hd hz).2]
    rfl
  · show ∑ l, S (proj z) i l • F.cover.form k l z = F.cover.form k i z
    rw [(h4 hd hz).1]
    simp [Matrix.one_apply]

/-- A connection which is zero does not change the bundle. -/
private theorem isIdentification_recentre (F : QuaternionBundle T)
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) {s : Set X} (hs : IsOpen s)
    (h : ∀ y ∈ s, A y = 0) : F.toMetricBundle.IsIdentification (F.recentre hA.1).toMetricBundle
      (OpenPartialHomeomorph.ofSet s hs) := by
  refine isIdentification_ofSet hs id (fun _ => subset_rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) fun k i z hz => ?_
  show F.cover.form k i z + (F.cover.turn k z).toLinearEquiv.conj
    (LinearMap.mulLeft ℝ (A (proj z) i) - LinearMap.mulRight ℝ (A (proj z) i)) = _
  rw [h _ hz]
  simp

variable [I.Boundaryless]

/-- A stretched bundle is the old one where nothing is stretched. -/
private theorem isIdentification_stretch (F : QuaternionBundle T) {G : T.Stretch} {s : Set X}
    (hs : IsOpen s) (h : ∀ y ∈ s, G.toFun y = 1) :
    F.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle
      (OpenPartialHomeomorph.ofSet s hs) := by
  refine isIdentification_ofSet hs id (fun _ => subset_rfl) (fun i z hz => ?_)
    (fun _ _ _ => rfl) fun k i z hz => ?_
  · show ∑ l, G.toFun (proj z) i l • T.cover.frame l z = T.cover.frame i z
    rw [h _ hz]
    simp [Matrix.one_apply]
  · show ∑ l, G.toFun (proj z) i l • F.cover.form k l z = F.cover.form k i z
    rw [h _ hz]
    simp [Matrix.one_apply]

/-- A bundle with another metric and another connection still has the same sections. -/
private theorem agrees_recentre_stretch {G : T.Stretch} {T₂ : MetricFrame I X n}
    {F₂ : QuaternionBundle T₂} (hT₂ : T₂.IsPositive (T.stretch G) (.refl X))
    (hF₂ : (F.stretch G).toMetricBundle.IsCovered F₂.toMetricBundle (.refl X)
      fun _ => .refl ℝ ℍ[ℝ]) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F₂.IsConnection A) :
    T₂.IsPositive T (.refl X) ∧ F.toMetricBundle.IsCovered (F₂.recentre hA.1).toMetricBundle
      (.refl X) fun _ => .refl ℝ ℍ[ℝ] := by
  refine ⟨?_, fun y hy => ?_⟩
  · have h2 : (T.stretch G).IsPositive T (.refl X) := isPositive_refl G.det_pos fun _ _ => rfl
    exact (hT₂.trans h2).of_eqOnSource (by rw [OpenPartialHomeomorph.refl_trans])
  · obtain ⟨e, W, he⟩ := hF₂ y hy
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩

/-- With a cut-off function the connection becomes that of the piece. -/
private theorem exists_isIdentification_recentre {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : F'.IsBundleMap F j (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b) {ψ : X → ℝ}
    (hψ : IsSmoothFunction I ψ) (h0 : tsupport ψ ⊆ j.target) :
    ∃ A, ∃ hA : F.IsConnection A, (∀ y, ψ y = 0 ∨ b (j.symm y) = 0 → A y = 0) ∧
      ∀ s, ∀ hs : IsOpen s, (∀ x ∈ s, ψ (j x) = 1) →
        F'.toMetricBundle.IsIdentification (F.recentre hA.1).toMetricBundle
          (j.restrOpen s hs) := by
  have h1 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v := PiLp.ext fun i => by
    rw [InstantonKnot.formMap_apply_eq]
    simp [Matrix.one_apply]
  have hj : T'.IsPositive T j := MetricFrame.isPositive_of_det_pos fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := hb.exists_lift hx
    exact ⟨e, he.toIsLift, by simp [he.derivMatrix_eq]⟩
  have h2 : F.IsBundleMap F' j.symm (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1)
      fun y => -b (j.symm y) := by
    have h3 := hb.symm hj
    simp only [inv_one, h1] at h3
    exact h3
  have hA : F.IsConnection fun y => ψ y • -b (j.symm y) := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => by simp [hb.re_eq_zero]⟩
    by_cases hy : y ∈ tsupport ψ
    · exact (h2.isSmoothAt_shift (h0 hy)).smul (hψ.isSmoothFunctionAt y)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  refine ⟨_, hA, fun y hy => by obtain hy | hy := hy <;> simp [hy], fun s hs h3 => ?_⟩
  refine ((hb.recentre hA).restrOpen hs).isIdentification fun x hx => ⟨rfl, rfl, ?_⟩
  rw [h3 x hx.2, one_smul, j.left_inv hx.1]
  exact (congrArg (b x + ·) (h1 _)).trans (add_neg_cancel _)

variable [T2Space X] {C : Set X}

/-- **Where the bundles are identified** the connections do not differ. -/
private theorem shift_eq_zero {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) b) {s : Set X'} (hs : IsOpen s)
    (hF : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs)) {x : X'}
    (hx : x ∈ j.source ∩ s) : b x = 0 := by
  have h1 {y : Cover I' X'} (hy : y ∈ regular) (hyx : proj y ∈ j.source ∩ s) :
      b (proj y) = 0 := by
    refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (h.re_eq_zero _ i) fun v => ?_
    have h2 : lift (j (proj y)) ∈ (regular : Set (Cover I X)) := by
      obtain ⟨e, he⟩ := hF _ hyx
      rw [← show _ = lift (j (proj y)) from he.apply_lift, he.mem_regular_iff he.lift_mem_source]
      rwa [lift_mem_regular_iff]
    obtain ⟨u, hu, h3⟩ := F.exists_read_eventuallyEq h2 (T.cover.mem_source_index _)
      (F.cover.turn (T.cover.index (lift (j (proj y)))) (lift (j (proj y))) v)
    have h4 : u (j (proj y)) = v := by
      have h5 := (F.cover.turn _ _).injective h3.self_of_nhds
      rwa [Function.comp_apply, proj_lift] at h5
    have h5 := h.deriv_comp i hyx.1 (hu.isSmoothAt _).isDiffAt
    have h6 := hF.deriv_comp hyx (hu.isSmoothAt _).isDiffAt i
    have h7 := h5.symm.trans h6
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, h4] at h7
    exact sub_eq_self.1 h7
  have h2 := OrbifoldSpace.eq_of_eventually_regular (h.isSmoothAt_shift hx.1).continuousAt
    (continuousAt_const (y := 0)) ?_
  · rw [InstantonKnot.MetricBundle.read, Function.comp_apply, proj_lift] at h2
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h2
  · have h3 : ∀ᶠ y : Cover I' X' in 𝓝 (lift x), proj y ∈ j.source ∩ s :=
      ((j.open_source.inter hs).preimage continuous_proj).mem_nhds
      (by rwa [mem_preimage, proj_lift])
    filter_upwards [h3] with y hy hr
    rw [InstantonKnot.MetricBundle.read, Function.comp_apply, h1 hr hy, map_zero]

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] in
/-- A cut-off function which is one near a closed set. -/
private theorem exists_cutoff {O : Set X} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ (φ : X → ℝ) (W : Set X), IsSmoothFunction I φ ∧ (∀ y, φ y ∈ Icc 0 1) ∧ tsupport φ ⊆ O ∧
      IsOpen W ∧ C ⊆ W ∧ ∀ y ∈ W, φ y = 1 := by
  obtain ⟨f, hf, h0, h1, h2⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hC
    (disjoint_compl_left_iff_subset.2 hCO)
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  exact ⟨f, W, hf, h2, fun y hy => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy, hW, hCW, hW1⟩

/-- **A connection which is prescribed along an isometric piece.**  The metric is kept. -/
theorem exists_isIdentification_of_isIsometry (hj : T'.IsIsometry T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) (hC : IsClosed C)
    (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (s : Set X') (hs : IsOpen s),
      (T₁.IsIsometry T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
        C ⊆ (j.restrOpen s hs).target ∧
          F'.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) := by
  obtain ⟨φ, W, hφ, -, hφs, hW, hCW, hW1⟩ := exists_cutoff (I := I) hC j.open_target hCj
  obtain ⟨T₁, F₁, b, hb, hT₁, hF₁, -⟩ := exists_isBundleMap_refl hj hU isOpen_empty isOpen_empty
    (fun x hx => hx.2.elim) fun x _ hx => hx.elim
  obtain ⟨A, hA, -, h⟩ := exists_isIdentification_recentre hb hφ hφs
  refine ⟨T₁, F₁.recentre hA.1, _, j.isOpen_inter_preimage hW, ⟨hT₁, fun y hy => ?_⟩, fun y hy =>
    ⟨hCj hy, j.map_target (hCj hy), ?_⟩, h _ _ fun x hx => hW1 _ hx.2⟩
  · obtain ⟨e, W, he⟩ := hF₁ y hy
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  · rw [mem_preimage, j.right_inv (hCj hy)]
    exact hCW hy

/-- **A metric and a connection which are prescribed along a whole piece.**  They are already so
near the edge of the piece. -/
theorem exists_isIdentification_of_restrOpen (hj : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) {D : Set X}
    (hD : IsOpen D) (hjD : j.target ∪ D = univ) {s : Set X'} (hs : IsOpen s)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen s hs))
    (hsD : ∀ x ∈ j.source, j x ∈ D → x ∈ s) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle j ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  obtain ⟨φ, W, hφ, hφ1, hφs, hW, hCW, hW1⟩ := exists_cutoff (I := I) hD.isClosed_compl
    j.open_target fun y hy => (hjD.ge (mem_univ y)).resolve_right hy
  obtain ⟨G, hG1, hG2, hG⟩ := MetricFrame.exists_isIsometry_stretch hj hφ (fun y => (hφ1 y).1)
    (fun y => (hφ1 y).2) hφs
  have hG0 {y : X} (hy : y ∈ D) : G.toFun y = 1 := by
    by_cases hy' : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy', j.right_inv hy'⟩
      exact hG2 hs h.toIsIdentification.isIsometry x ⟨hx, hsD x hx hy⟩
    · exact (hG1 y).2 (image_eq_zero_of_notMem_tsupport fun h => hy' (hφs h))
  have h1 := F.isIdentification_stretch hD fun y hy => hG0 hy
  have hs₁ := j.isOpen_inter_preimage hD
  set s₁ := j.source ∩ j ⁻¹' D
  have h2 : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle (j.restrOpen s₁ hs₁) :=
    (h.trans h1).of_eqOnSource ⟨by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, hsD x hx.1 hx.2.2⟩, hx.2.2⟩, fun hx => ⟨hx.1.1, hx.1.1, hx.2⟩⟩,
        fun _ _ => rfl⟩
  have hjG : T'.IsIsometry (T.stretch G) j := fun x hx => by
    by_cases hx' : j x ∈ D
    · obtain ⟨e, he, h3⟩ := h2.toIsIdentification.isIsometry x ⟨hx, hx, hx'⟩
      exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h3⟩
    · obtain ⟨e, he, h3⟩ := hG (j.isOpen_inter_preimage hW) (fun x hx => hW1 _ hx.2.2) x
        ⟨hx, hx, hCW hx'⟩
      exact ⟨e, he.congr fun y hy => ⟨(he.proj_mem_source hy).1, rfl⟩, h3⟩
  obtain ⟨T₂, F₂, b, hb, hT₂, hF₂, hid⟩ := exists_isBundleMap_refl (F := F.stretch G) (F' := F')
    hjG (fun x hx => by
      obtain ⟨e, W, he⟩ := hU x hx
      exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩) hD hs₁ h2 fun x hx hx' => ⟨hx, hx'⟩
  obtain ⟨A, hA, hA0, h3⟩ := exists_isIdentification_recentre hb hφ hφs
  have h4 := hid D hD inter_subset_left
  have h5 := F₂.isIdentification_recentre hA hD fun y hy => hA0 y <| by
    by_cases hy' : y ∈ j.target
    · have h5 := j.map_target hy'
      refine .inr (shift_eq_zero hb hs₁ ((h2.trans h4).of_eqOnSource
        ⟨(inter_eq_left.2 fun x hx => hx.2.2).symm, fun _ _ => rfl⟩) ⟨h5, h5, ?_⟩)
      rwa [mem_preimage, j.right_inv hy']
    · exact .inl (image_eq_zero_of_notMem_tsupport fun h => hy' (hφs h))
  refine ⟨T₂, F₂.recentre hA.1, agrees_recentre_stretch hT₂.isPositive hF₂ hA,
    .of_forall_exists fun x hx => ?_, ((h1.trans h4).trans h5).of_eqOnSource ?_⟩
  · by_cases hx' : j x ∈ D
    · exact ⟨_, (h2.trans h4).trans h5, ⟨⟨⟨hx, hx, hx'⟩, hx'⟩, hx'⟩, .rfl⟩
    · exact ⟨_, h3 _ (j.isOpen_inter_preimage hW) fun x hx => hW1 _ hx.2, ⟨hx, hx, hCW hx'⟩, .rfl⟩
  · rw [OpenPartialHomeomorph.ofSet_trans_ofSet, OpenPartialHomeomorph.ofSet_trans_ofSet]
    exact ⟨by simp, fun _ _ => rfl⟩

/-- **A metric and a connection which are prescribed along a piece.**  The sections are kept, and
nothing changes where the bundle is already that of the piece. -/
theorem exists_isIdentification_of_trans (hj : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) (hC : IsClosed C)
    (hCj : C ⊆ j.target) {D : Set X} (hD : IsOpen D)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet D hD))) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (s : Set X') (hs : IsOpen s) (D' : Set X)
      (hD' : IsOpen D'), (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D' ∧ D ⊆ D' ∧
          F'.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            F.toMetricBundle.IsIdentification F₁.toMetricBundle
              (OpenPartialHomeomorph.ofSet D' hD') := by
  obtain ⟨φ, O, hφ, hφ1, hφs, hO, hCO, hO1⟩ := exists_cutoff (I := I) hC j.open_target hCj
  obtain ⟨ψ, W, hψ, -, hψs, hW, hCW, hW1⟩ := exists_cutoff (I := I) hC hO hCO
  have hOφ {y : X} (hy : y ∈ O) : y ∈ tsupport φ :=
    subset_tsupport φ (show φ y ≠ 0 by rw [hO1 y hy]; exact one_ne_zero)
  have hWO : W ⊆ O := fun y hy => hψs (subset_tsupport ψ
    (show ψ y ≠ 0 by rw [hW1 y hy]; exact one_ne_zero))
  -- the metric
  obtain ⟨G, hG1, hG2, hG⟩ := MetricFrame.exists_isIsometry_stretch hj hφ (fun y => (hφ1 y).1)
    (fun y => (hφ1 y).2) hφs
  have hD' := hD.union (isClosed_tsupport φ).isOpen_compl
  set D' := D ∪ (tsupport φ)ᶜ
  have hsD := j.isOpen_inter_preimage hD
  have h0 : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen _ hsD) :=
    h.of_eqOnSource ⟨inter_eq_right.2 inter_subset_left, fun _ _ => rfl⟩
  have hG0 {y : X} (hy : y ∈ D') : G.toFun y = 1 := by
    by_cases hy' : φ y = 0
    · exact (hG1 y).2 hy'
    · have h3 := hφs (subset_tsupport φ hy')
      have h4 : y ∈ D := hy.resolve_right fun h => h (subset_tsupport φ hy')
      have h5 := hG2 hsD h0.toIsIdentification.isIsometry (j.symm y)
        ⟨j.map_target h3, j.map_target h3, by rwa [mem_preimage, j.right_inv h3]⟩
      rwa [j.right_inv h3] at h5
  have h1 := F.isIdentification_stretch hD' fun y hy => hG0 hy
  have hs := j.isOpen_inter_preimage hO
  have hs' := j.isOpen_inter_preimage hW
  set j₀ := j.restrOpen _ hs
  have h2 : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle
      (j₀.restrOpen _ hsD) := ((h0.trans h1).restrOpen hs).of_eqOnSource ⟨ext fun x =>
    ⟨fun hx => ⟨⟨⟨hx.1.1, hx.2⟩, .inl hx.2.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2⟩⟩,
      fun _ _ => rfl⟩
  obtain ⟨T₂, F₂, b, hb, hT₂, hF₂, hid⟩ := exists_isBundleMap_refl (F := F.stretch G) (F' := F')
    (j := j₀) (hG hs fun x hx => hO1 _ hx.2.2) (fun x hx => by
      obtain ⟨e, W, he⟩ := hU x hx.1
      exact ⟨_, W, he.toIsLift.restrOpen hs hx.2, fun k l y hy => he.isCovered k l y hy.1,
        fun hy => he.apply_eq hy.1⟩) hD' hsD h2 fun x hx hx' =>
      ⟨hx.1, hx'.resolve_right fun h => h (hOφ hx.2.2)⟩
  have hOt : O ⊆ j₀.target := fun y hy => by
    have h3 := hφs (hOφ hy)
    exact ⟨h3, j.map_target h3, by rwa [mem_preimage, j.right_inv h3]⟩
  -- the connection
  obtain ⟨A, hA, hA0, h3⟩ := exists_isIdentification_recentre hb hψ (hψs.trans hOt)
  have h4 := hid D' hD' inter_subset_left
  refine ⟨T₂, F₂.recentre hA.1, _, hs', _, hD', agrees_recentre_stretch hT₂.isPositive hF₂ hA,
    fun y hy => ⟨hCj hy, j.map_target (hCj hy), ?_⟩,
    (compl_subset_compl.2 hφs).trans subset_union_right, subset_union_left,
    (h3 _ hs' fun x hx => hW1 _ hx.2).of_eqOnSource ⟨?_, fun x _ => rfl⟩,
    ((h1.trans h4).trans (F₂.isIdentification_recentre hA hD' fun y hy => hA0 y ?_)).of_eqOnSource
      ?_⟩
  · rw [mem_preimage, j.right_inv (hCj hy)]
    exact hCW hy
  · show j.source ∩ (j.source ∩ j ⁻¹' W) = j.source ∩ (j.source ∩ j ⁻¹' O) ∩ (j.source ∩ j ⁻¹' W)
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.1, hWO h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · by_cases hy' : y ∈ O
    · have h5 := j₀.map_target (hOt hy')
      refine .inr (shift_eq_zero hb hsD ((h2.trans h4).of_eqOnSource
        ⟨ext fun x => ⟨fun hx => ⟨hx, .inl hx.2.2⟩, fun hx => hx.1⟩, fun _ _ => rfl⟩)
          ⟨h5, h5.1, ?_⟩)
      rw [mem_preimage, show j (j₀.symm y) = y from j.right_inv (hφs (hOφ hy'))]
      exact hy.resolve_right fun h => h (hOφ hy')
    · exact .inl (image_eq_zero_of_notMem_tsupport fun h => hy' (hψs h))
  · rw [OpenPartialHomeomorph.ofSet_trans_ofSet, OpenPartialHomeomorph.ofSet_trans_ofSet]
    exact ⟨by simp, fun _ _ => rfl⟩

/-- **A metric and a connection which are prescribed along a piece.**  The sections are kept. -/
theorem exists_isIdentification (hj : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ]) (hC : IsClosed C)
    (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (s : Set X') (hs : IsOpen s) (D : Set X)
      (hD : IsOpen D), (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧
          F'.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            F.toMetricBundle.IsIdentification F₁.toMetricBundle
              (OpenPartialHomeomorph.ofSet D hD) := by
  obtain ⟨T₁, F₁, s, hs, D, hD, h1, h2, h3, -, h4⟩ :=
    exists_isIdentification_of_trans hj hU hC hCj isOpen_empty fun x hx => hx.2.elim
  exact ⟨T₁, F₁, s, hs, D, hD, h1, h2, h3, h4⟩

/-- **Metrics and connections which are prescribed along disjoint pieces.**  The sections are
kept. -/
theorem exists_forall_isIdentification {κ : Type*} [Finite κ] {Y : κ → Type*}
    [∀ k, TopologicalSpace (Y k)] [∀ k, OrbifoldSpace I' (Y k)]
    {T' : ∀ k, MetricFrame I' (Y k) n} {F' : ∀ k, QuaternionBundle (T' k)}
    {j : ∀ k, OpenPartialHomeomorph (Y k) X} (hj : ∀ k, (T' k).IsPositive T (j k))
    (hU : ∀ k, (F' k).toMetricBundle.IsCovered F.toMetricBundle (j k) fun _ => .refl ℝ ℍ[ℝ])
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target)) {C : κ → Set X}
    (hC : ∀ k, IsClosed (C k)) (hCj : ∀ k, C k ⊆ (j k).target) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
      ∀ k, ∃ (s : Set (Y k)) (hs : IsOpen s), C k ⊆ ((j k).restrOpen s hs).target ∧
        (F' k).toMetricBundle.IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁),
      (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
      ∀ k ∈ A, ∃ (s : Set (Y k)) (hs : IsOpen s), C k ⊆ ((j k).restrOpen s hs).target ∧
        (F' k).toMetricBundle.IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) by
    obtain ⟨T₁, F₁, h1, h2⟩ := H Finset.univ
    exact ⟨T₁, F₁, h1, fun k => h2 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨T, F, ⟨isPositive_refl (B := fun _ => 1) (by simp) (by simp [Matrix.one_apply]),
      F.toMetricBundle.isIdentification_refl.isCovered⟩,
        fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨T₀, F₀, ⟨hT₀, hF₀⟩, hA⟩ := ih
    have h1 := (hj l).trans hT₀.symm
    have h2 := (hU l).trans hF₀
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
    simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at h2
    obtain ⟨T₁, F₁, s, hs, D, hD, ⟨hT₁, hF₁⟩, hCs, hDj, hid, hid₀⟩ :=
      exists_isIdentification (F := F₀) (F' := F' l) (j := j l) h1 h2 (hC l) (hCj l)
    have h3 := hT₁.trans hT₀
    have h4 := hF₀.trans hF₁
    rw [OpenPartialHomeomorph.trans_refl] at h3
    simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at h4
    refine ⟨T₁, F₁, ⟨h3, h4⟩, fun k hk => ?_⟩
    rcases Finset.mem_cons.1 hk with rfl | hk
    · exact ⟨s, hs, hCs, hid⟩
    · obtain ⟨s', hs', hCs', hid'⟩ := hA k hk
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      refine ⟨_, ((j k).restrOpen s' hs').isOpen_inter_preimage hD, fun y hy => ⟨hCj k hy,
        ⟨⟨(j k).map_target (hCj k hy), (hCs' hy).2⟩, ?_⟩⟩, (hid'.trans hid₀).of_eqOnSource
          ⟨?_, fun x _ => rfl⟩⟩
      · show j k ((j k).symm y) ∈ D
        rw [(j k).right_inv (hCj k hy)]
        exact hDj fun hy' => disjoint_left.1 (hd hkl) (hCj k hy) hy'
      · exact inter_eq_right.2 fun x hx => hx.1.1

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless]
  {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X''] {T'' : MetricFrame I'' X'' n}
  {F'' : QuaternionBundle T''} {i : OpenPartialHomeomorph X'' X}

/-- **A metric and a connection which are prescribed along two pieces** that cover the orbifold.
The sections are kept. -/
theorem exists_isIdentification_pair (hj : T'.IsPositive T j)
    (hU : F'.toMetricBundle.IsCovered F.toMetricBundle j fun _ => .refl ℝ ℍ[ℝ])
    (hi : T''.IsPositive T i)
    (hV : F''.toMetricBundle.IsCovered F.toMetricBundle i fun _ => .refl ℝ ℍ[ℝ])
    (hji : j.target ∪ i.target = univ)
    (h : F'.toMetricBundle.IsIdentification F''.toMetricBundle (j.trans i.symm)) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), (T₁.IsPositive T (.refl X) ∧
        F.toMetricBundle.IsCovered F₁.toMetricBundle (.refl X) fun _ => .refl ℝ ℍ[ℝ]) ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle j ∧
        F''.toMetricBundle.IsIdentification F₁.toMetricBundle i := by
  obtain ⟨φ, W, -, -, hφs, hW, hCW, hW1⟩ := exists_cutoff (I := I) i.open_target.isClosed_compl
    j.open_target fun y hy => (hji.ge (mem_univ y)).resolve_right hy
  have hWj : W ⊆ j.target := fun y hy => hφs (subset_tsupport φ
    (show φ y ≠ 0 by rw [hW1 y hy]; exact one_ne_zero))
  obtain ⟨T₂, F₂, s, hs, -, -, ⟨hT₂, hF₂⟩, hCs, -, hid, -⟩ :=
    exists_isIdentification hi hV hW.isClosed_compl (compl_subset_comm.1 hCW)
  have h1 := hj.trans hT₂.symm
  have h2 := hU.trans hF₂
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
  simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at h2
  have hD := (i.restrOpen s hs).open_target
  set D := (i.restrOpen s hs).target
  have h3 : F'.toMetricBundle.IsIdentification F₂.toMetricBundle
      (j.restrOpen _ (j.isOpen_inter_preimage hD)) := (h.trans hid).of_eqOnSource
    ⟨ext fun x => ⟨fun hx => ⟨⟨hx.1, hx.2.2.1⟩, i.map_target hx.2.2.1, hx.2.2.2⟩,
      fun hx => ⟨hx.1.1, hx.1.1, hx.1.2, hx.2.2⟩⟩, fun x hx => (i.right_inv hx.2.2.1).symm⟩
  obtain ⟨T₁, F₁, ⟨hT₁, hF₁⟩, h4, h5⟩ := exists_isIdentification_of_restrOpen h1 h2 hD
    (eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => hCs fun hy' => hy (hWj hy'))
    (j.isOpen_inter_preimage hD) h3 fun x hx hx' => ⟨hx, hx'⟩
  have h6 := hT₁.trans hT₂
  have h7 := hF₂.trans hF₁
  rw [OpenPartialHomeomorph.trans_refl] at h6
  simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at h7
  refine ⟨T₁, F₁, ⟨h6, h7⟩, h4, .of_forall_exists fun x hx => ?_⟩
  by_cases hx' : i x ∈ D
  · have h8 : i.symm (i x) ∈ s := hx'.2
    rw [i.left_inv hx] at h8
    exact ⟨_, hid.trans h5, ⟨⟨hx, h8⟩, hx'⟩, .rfl⟩
  · have hxj : i x ∈ j.target := hWj (not_not.1 fun h => hx' (hCs h))
    refine ⟨_, h.symm.trans h4, ⟨⟨hx, hxj⟩, j.map_target hxj⟩, ?_⟩
    filter_upwards [(i.continuousAt hx).eventually (j.open_target.mem_nhds hxj)] with y hy
      using (j.right_inv hy).symm

end QuaternionBundle

end FurtherProofs.Orbifold
