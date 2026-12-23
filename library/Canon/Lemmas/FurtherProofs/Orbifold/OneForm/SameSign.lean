/-
Sections over a three-manifold with zeros of one sign.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.MoveZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.GeneralPosition
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.OneSign

/-!
# Sections with zeros of one sign

A section of an oriented bundle of rank three over a connected three-manifold, without zeros outside
a compact set, is changed on a compact set so that its zeros are finitely many, none of them
degenerate, and all of the same sign: the zeros are moved into a ball, and there those of opposite
signs cancel.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmooth_sign_eq`
-/

open scoped ContDiff Topology
open Set Manifold Filter Module Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {b : Basis (Fin 3) ℝ E3}

private theorem continuous_det : Continuous fun a : Fin 3 → E3 => b.det a := by
  simp only [Basis.det_apply]
  exact Continuous.matrix_det (continuous_matrix fun i j =>
    (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section

variable {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {j : OpenPartialHomeomorph M E3} (hj : ContMDiffOn I 𝓘(ℝ, E3) ∞ j j.source)
  (hj' : ContMDiff 𝓘(ℝ, E3) I ∞ j.symm) {x : M}
include he hj

omit [FiniteDimensional ℝ E] in
include hj' in
private theorem det_ne_zero (hx : x ∈ j.source) : b.det (fun l => frameDeriv e l j x) ≠ 0 := by
  have hd : j.MDifferentiable I 𝓘(ℝ, E3) := ⟨hj.mdifferentiableOn (by simp),
    (hj'.mdifferentiable (by simp)).mdifferentiableOn⟩
  let b' : Basis (Fin 3) ℝ E3 := (he.toBasisAt (mem_univ x)).map (hd.mfderiv hx).toLinearEquiv
  have hb : (fun l => frameDeriv e l j x) = b' := funext fun l =>
    (congrArg (mfderiv I 𝓘(ℝ, E3) j x) (he.toBasisAt_coe (mem_univ x) l)).symm
  rw [hb]
  exact (b.isUnit_det b').ne_zero

private theorem continuousAt_det [T2Space M] (hx : x ∈ j.source) :
    ContinuousAt (fun y => b.det fun l => frameDeriv e l j y) x := by
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (j.open_source.mem_nhds hx)
  have hf : ContMDiff I 𝓘(ℝ, E3) ∞ fun y => β y • j y := contMDiff_of_tsupport fun y hy =>
    β.contMDiff.contMDiffAt.smul (hj.contMDiffAt
      (j.open_source.mem_nhds (hβ (tsupport_smul_subset_left _ _ hy))))
  have h1 : Continuous fun y => b.det fun l => frameDeriv e l (fun y => β y • j y) y :=
    continuous_det.comp (continuous_pi fun l =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l)) hf).continuous)
  refine h1.continuousAt.congr ?_
  have h2 : (fun y => β y • j y) =ᶠ[𝓝 x] j := by
    filter_upwards [β.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  filter_upwards [h2.eventuallyEq_nhds] with y hy
  simp only [frameDeriv, hy.mfderiv_eq]
  rfl

include hj' in
/-- The orientation of coordinates onto the space is the same at all points. -/
private theorem sign_det_eq [T2Space M] (ht : j.target = univ) {y : M} (hx : x ∈ j.source)
    (hy : y ∈ j.source) : SignType.sign (b.det fun l => frameDeriv e l j x) =
      SignType.sign (b.det fun l => frameDeriv e l j y) := by
  have h1 : IsPreconnected j.source := by
    rw [← j.symm_image_target_eq_source, ht]
    exact isPreconnected_univ.image _ hj'.continuous.continuousOn
  refine h1.constant (f := fun y => SignType.sign (b.det fun l => frameDeriv e l j y))
    (fun z hz => ContinuousAt.continuousWithinAt ?_) hx hy
  exact ContinuousAt.comp (continuousAt_sign_of_ne_zero (det_ne_zero he hj hj' hz))
    (continuousAt_det he hj hz)

end

variable {T : MetricFrame I M 3} {F : MetricBundle T E3}

omit [FiniteDimensional ℝ E] in
/-- A rotation does not change the determinant of three vectors. -/
private theorem det_sum_turn_smul (k : T.Index) (x : M) (v : Fin 3 → E3) :
    b.det (fun i => ∑ j, T.turn k x i j • v j) = b.det v := by
  have h : b.toMatrix (fun i => ∑ j, T.turn k x i j • v j) =
      b.toMatrix v * (T.turn k x).transpose := by
    ext a i
    simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_comm]
  refine (b.det_apply _).trans ?_
  rw [h, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, mul_one]
  exact (b.det_apply v).symm

omit [FiniteDimensional ℝ E] in
/-- The Jacobian of a section at a zero, in coordinates. -/
private theorem det_deriv_eq
    (hF : ∀ k x (a : Fin 3 → E3), b.det (fun i => F.turn k x (a i)) = b.det a)
    {w : M → E3} {k : T.Index} {p : T.piece k} (hw : F.IsDiffAt w p) (h0 : w p = 0)
    {j : T.piece k → E3} (hj : MDifferentiableAt I 𝓘(ℝ, E3) j p) {h : E3 → E3}
    (hh : DifferentiableAt ℝ h (j p)) (hwh : (fun y : T.piece k => F.read k w y) =ᶠ[𝓝 p] h ∘ j) :
    b.det (fun l => F.deriv l w p) =
      (fderiv ℝ h (j p)).det * b.det fun l => frameDeriv (T.gaugeFrame k) l j p := by
  have h1 : ∀ l, frameDeriv (T.gaugeFrame k) l (fun y : T.piece k => F.read k w y) p =
      ∑ m, T.turn k p l m • F.turn k p (F.deriv m w p) := fun l => by
    rw [T.frameDeriv_gaugeFrame k ((MetricBundle.isDiffAt_iff p.2).1 hw)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : F.read k w p = 0 := by rw [MetricBundle.read, h0, map_zero]
    rw [MetricBundle.turn_deriv p.2 hw, h2, map_zero, add_zero]
  have h2 : ∀ l, frameDeriv (T.gaugeFrame k) l (fun y : T.piece k => F.read k w y) p =
      fderiv ℝ h (j p) (frameDeriv (T.gaugeFrame k) l j p) := fun l => by
    rw [frameDeriv, hwh.mfderiv_eq, mfderiv_comp p hh.mdifferentiableAt hj, mfderiv_eq_fderiv]
    rfl
  rw [← hF k p, ← det_sum_turn_smul k p]
  simp only [← h1, h2]
  exact Basis.det_comp _ (fderiv ℝ h (j p) : E3 →ₗ[ℝ] E3) _

/-- **Zeros of one sign**: a section of an oriented bundle of rank three over a connected
three-manifold, without zeros outside a compact set, is changed on a compact set so that its zeros
are finitely many, none of them degenerate, and all of the same sign. -/
theorem exists_isSmooth_sign_eq [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (hE : finrank ℝ E = 3) (hF : ∀ k x (a : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      b.det (fun i => F.turn k x (a i)) = b.det a) {w : M → EuclideanSpace ℝ (Fin 3)}
    (hw : F.IsSmooth w) {K : Set M} (hK : IsCompact K) (hw0 : ∀ x ∉ K, w x ≠ 0) :
    ∃ (v : M → EuclideanSpace ℝ (Fin 3)) (L : Set M) (s : SignType), F.IsSmooth v ∧ IsCompact L ∧
      (∀ x ∉ L, v x = w x) ∧ {x | v x = 0}.Finite ∧ s ≠ 0 ∧
        ∀ x, v x = 0 → SignType.sign (b.det fun i => F.deriv i v x) = s := by
  classical
  rcases isEmpty_or_nonempty M with h | ⟨⟨a⟩⟩
  · exact ⟨w, ∅, 1, hw, isCompact_empty, fun _ _ => rfl, Set.toFinite _, one_ne_zero,
      fun x => isEmptyElim x⟩
  have hV : finrank ℝ E3 = finrank ℝ E := by simp [hE]
  obtain ⟨w₁, L₁, hw₁, hL₁, -, -, hw₁w, -, hfin₁⟩ := exists_forall_isSimpleAt hV hw isOpen_univ hK
    (subset_univ K) fun x _ => hw0 x
  -- coordinates in a gauge
  set k := T.index a
  let a' : T.piece k := ⟨a, T.mem_source_index a⟩
  obtain ⟨j, haj, -, -, hjt, hj, hj', -⟩ := exists_openPartialHomeomorph_of_isInteriorPoint (I := I)
    (ContinuousLinearEquiv.ofFinrankEq hV : E3 ≃L[ℝ] E) (x := a')
    BoundarylessManifold.isInteriorPoint univ_mem
  have hsrc : ∀ y, j.symm y ∈ j.source := fun y => j.map_target (hjt ▸ mem_univ y)
  have hjs : ∀ y, j (j.symm y) = y := fun y => j.right_inv (hjt ▸ mem_univ y)
  -- the zeros are moved to a ball
  have hO : IsOpen (Subtype.val '' j.source) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ j.open_source
  have hW : IsOpen (Subtype.val '' (j.source ∩ j ⁻¹' ball 0 1)) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ (j.isOpen_inter_preimage isOpen_ball)
  obtain ⟨w₂, L₂, hw₂, hL₂, -, hw₂w, hw₂0⟩ := exists_isSmooth_forall_zero_mem (by omega)
    isOpen_univ isPreconnected_univ hW
      ⟨_, mem_univ _, j.symm 0, ⟨hsrc 0, by simp [hjs]⟩, rfl⟩ hw₁ hfin₁
  have hB : IsCompact (Subtype.val '' (j.symm '' closedBall 0 1) : Set M) :=
    ((isCompact_closedBall 0 1).image hj'.continuous).image continuous_subtype_val
  obtain ⟨w₃, L₃, hw₃, hL₃, -, hL₃O, hw₃w, hs₃, hfin₃⟩ := exists_forall_isSimpleAt hV hw₂ hO hB
    (image_mono (image_subset_iff.2 fun y _ => hsrc y)) fun x _ hx h0 => by
      obtain ⟨y, hy, rfl⟩ := hw₂0 x (mem_univ x) h0
      exact hx ⟨y, ⟨j y, ball_subset_closedBall hy.2, j.left_inv hy.1⟩, rfl⟩
  have hw₃0 : ∀ x, w₃ x = 0 → x ∈ Subtype.val '' j.source := fun x hx => by
    by_contra h
    rw [hw₃w x fun h1 => h (hL₃O h1)] at hx
    exact h (image_mono inter_subset_left (hw₂0 x (mem_univ x) hx))
  let f : T.piece k → E3 := fun y => F.read k w₃ y
  have hf : ContMDiff I 𝓘(ℝ, E3) ∞ f := fun y => contMDiffAt_subtype_iff.2 (hw₃.contMDiffAt y.2)
  have hf0 : ∀ y, f y = 0 ↔ w₃ y = 0 := fun y => map_eq_zero_iff _ (F.turn k y).injective
  have he := T.isLocalFrameOn_gaugeFrame k
  have hjd {y : T.piece k} (hy : y ∈ j.source) : MDifferentiableAt I 𝓘(ℝ, E3) j y :=
    (hj.contMDiffAt (j.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  -- zeros of opposite signs cancel
  have hfj : ContDiff ℝ ∞ (f ∘ j.symm) := contMDiff_iff_contDiff.1 (hf.comp hj')
  obtain ⟨g, L₄, s, hg, hL₄, hgf, hs, hgs⟩ := Orbifold.exists_contDiff_sign_det_eq hfj
    ((hfin₃.preimage (f := fun z => (j.symm z : M)) fun y _ z _ hyz => by
      rw [← hjs y, ← hjs z, Subtype.val_injective hyz]).subset fun z hz =>
        ⟨⟨_, hsrc z, rfl⟩, (hf0 _).1 hz⟩)
    fun z hz h0 => by
      have h1 : w₃ (j.symm z) = 0 := (hf0 _).1 hz
      have h2 := hs₃ _ ⟨_, hsrc z, rfl⟩ h1
      have h3 := det_deriv_eq hF (hw₃.isDiffAt (j.symm z)) h1 (hjd (hsrc z)) (h := f ∘ j.symm)
        (hfj.differentiable (by simp) _) (by
          filter_upwards [j.open_source.mem_nhds (hsrc z)] with y hy
          exact congrArg f (j.left_inv hy).symm)
      rw [hjs, h0, zero_mul] at h3
      exact ((Basis.is_basis_iff_det _).1 ⟨h2, h2.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero
        h3
  let C : Set (T.piece k) := j.symm '' L₄
  have hC : IsCompact C := hL₄.image hj'.continuous
  have hCj : C ⊆ j.source := image_subset_iff.2 fun y _ => hsrc y
  let G : T.piece k → E3 := fun y => if y ∈ j.source then g (j y) else f y
  have hGj : ∀ y ∈ j.source, G y = g (j y) := fun y hy => if_pos hy
  have hGC : ∀ y ∉ C, G y = f y := fun y hy => by
    by_cases h : y ∈ j.source
    · rw [hGj y h, hgf _ fun h1 => hy ⟨_, h1, j.left_inv h⟩, Function.comp_apply, j.left_inv h]
    · exact if_neg h
  have hG : ContMDiff I 𝓘(ℝ, E3) ∞ G := fun y => by
    by_cases h : y ∈ j.source
    · refine ((hg.contMDiff (j y)).comp y
        (hj.contMDiffAt (j.open_source.mem_nhds h))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_source.mem_nhds h] with z hz using hGj z hz
    · refine (hf y).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h1 => h (hCj h1)] with z hz
        using hGC z hz
  let G' : M → E3 := fun x => if h : x ∈ T.source k then G ⟨x, h⟩ else 0
  have hG' : ∀ y : T.piece k, G' y = G y := fun y => dif_pos y.2
  have hC' : IsCompact (Subtype.val '' C : Set M) := hC.image continuous_subtype_val
  obtain ⟨v, hv, hvC, hvk⟩ := exists_isSmooth_read_eq hw₃ hC'.isClosed
    (k := k) (image_subset_iff.2 fun y _ => y.2) (g := G')
    (fun x hx => (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : T.piece k))).1 (by
      simpa only [hG'] using hG ⟨x, hx⟩))
    fun x hx hxC => (hG' ⟨x, hx⟩).trans (hGC ⟨x, hx⟩ fun h => hxC ⟨_, h, rfl⟩)
  -- the new zeros
  have hv0 : ∀ x, v x = 0 → ∃ y ∈ j.source, (y : M) = x ∧ g (j y) = 0 := fun x h0 => by
    obtain ⟨y, hy, rfl⟩ : x ∈ Subtype.val '' j.source := by
      by_cases hxC : x ∈ Subtype.val '' C
      · exact image_mono hCj hxC
      · exact hw₃0 x (by rwa [← hvC x hxC])
    refine ⟨y, hy, rfl, ?_⟩
    have h1 := (hvk y y.2).trans (hG' y)
    rw [hGj y hy, read, h0, map_zero] at h1
    exact h1.symm
  let D : T.piece k → ℝ := fun y => b.det fun l => frameDeriv (T.gaugeFrame k) l j y
  have hsign : ∀ x, v x = 0 → SignType.sign (b.det fun i => F.deriv i v x) =
      s * SignType.sign (D a') := fun x h0 => by
    obtain ⟨y, hy, rfl, h1⟩ := hv0 x h0
    rw [det_deriv_eq hF (hv.isDiffAt y) h0 (hjd hy) (hg.differentiable (by simp) _) (by
      filter_upwards [j.open_source.mem_nhds hy] with z hz
      exact ((hvk z z.2).trans (hG' z)).trans (hGj z hz)), sign_mul, hgs _ h1,
      sign_det_eq he hj hj' hjt hy haj]
  have hne : s * SignType.sign (D a') ≠ 0 :=
    mul_ne_zero hs (sign_ne_zero.2 (det_ne_zero he hj hj' haj))
  refine ⟨v, L₁ ∪ L₂ ∪ L₃ ∪ Subtype.val '' C, _, hv, ((hL₁.union hL₂).union hL₃).union hC',
    fun x hx => ?_, ?_, hne, hsign⟩
  · simp only [mem_union, not_or] at hx
    rw [hvC x hx.2, hw₃w x hx.1.2, hw₂w x hx.1.1.2, hw₁w x hx.1.1.1]
  · by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (hC'.union hfin₃.isCompact) fun x hx => by
        by_cases hxC : x ∈ Subtype.val '' C
        · exact .inl hxC
        · have h1 : w₃ x = 0 := by rwa [← hvC x hxC]
          exact .inr ⟨hw₃0 x h1, h1⟩
    have hr : F.IsSimpleAt v x := fun h0 => ((Basis.is_basis_iff_det _).2
      (isUnit_iff_ne_zero.2 fun h1 => hne (by rw [← hsign x h0, h1, sign_zero]))).1
    exact accPt_iff_frequently_nhdsNE.1 hx ((hr.eventually_ne (hv.isDiffAt x)).mono fun y hy => hy)

end FurtherProofs.InstantonKnot.MetricBundle
