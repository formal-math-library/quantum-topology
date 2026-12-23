/-
Common gauges of bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reframe
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Dense

/-!
# Common gauges

The bundles of quaternion algebras over a Riemannian orbifold come with gauges, whose domains depend
on the bundle.  Over the images of convex sets under charts of the manifold over the orbifold each
bundle is trivial.  So all bundles are isomorphic to bundles with the same gauges.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.exists_isBundleMap_of_cover`: isomorphisms
  over the manifold descend to the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_commonGauges`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A chart with a convex domain and a relatively compact image. -/
private structure IsConvexChart (I : ModelWithCorners ℝ E H) (j : OpenPartialHomeomorph E M) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I 𝓘(ℝ, E) ∞ j.symm j.target
  convex : Convex ℝ j.source
  exists_isCompact : ∃ K, IsCompact K ∧ j.target ⊆ K

private theorem exists_isConvexChart [I.Boundaryless] (y : M) :
    ∃ j : OpenPartialHomeomorph E M, y ∈ j.target ∧ IsConvexChart I j := by
  let φ : OpenPartialHomeomorph M E := (chartAt H y).trans I.toHomeomorph.toOpenPartialHomeomorph
  have hφ : φ.source = (chartAt H y).source := by simp [φ]
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source (hφ ▸ mem_chart_source H y)))
  set j := φ.symm.restrOpen (ball (φ y) r) isOpen_ball
  have hs : j.source = ball (φ y) r := inter_eq_right.2 (ball_subset_closedBall.trans hrt)
  have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target :=
    (contMDiffOn_extChartAt_symm y).mono fun z hz => by
      rw [extChartAt_target, I.range_eq_univ, inter_univ]
      exact hz.2
  have h2 : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := hφ ▸ contMDiffOn_extChartAt
  have hy : y ∈ φ.source := hφ ▸ mem_chart_source H y
  refine ⟨j, ⟨hy, mem_ball_self hr⟩, h1.mono inter_subset_left,
    h2.mono inter_subset_left, hs ▸ convex_ball _ _, φ.symm '' closedBall (φ y) r,
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hrt), ?_⟩
  rw [← j.image_source_eq_target, hs]
  exact image_mono ball_subset_closedBall

/-- Over the image of a convex set the fibres have smooth identifications. -/
private theorem IsConvexChart.exists_isSmoothAt [T2Space M] {j : OpenPartialHomeomorph E M}
    (h : IsConvexChart I j) {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) :
    ∃ τ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, τ x (p * q) = τ x p * τ x q) ∧
      ∀ x ∈ j.target, ∀ p, F.IsSmoothAt (fun y => (τ y).symm p) x := by
  cases isEmpty_or_nonempty M
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨K, hK, hjK⟩ := h.exists_isCompact
  let b := finBasisOfFinrankEq ℝ E T.finrank_eq
  let e (i : Fin n) (x : E) : TangentSpace 𝓘(ℝ, E) x := b i
  have hb : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ :=
    ⟨fun _ => b.linearIndependent, fun _ => b.span_eq.ge, fun i =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩
  obtain ⟨U, hU, hU'⟩ := F.exists_isCovered_trivial h.contMDiffOn h.contMDiffOn_symm h.convex hK hjK
    (.ofFrame hb)
  refine ⟨fun x => (U (j.symm x)).symm, fun x p q => (U (j.symm x)).injective (by simp [hU]),
    fun x hx p => ?_⟩
  exact hU'.isSmoothAt h.contMDiffOn_symm hx (f := fun _ => p) contMDiffAt_const

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n}

omit [I.Boundaryless] in
/-- At the regular points the frames agree. -/
private theorem MetricFrame.IsIdentification.derivMatrix_eq_one
    (h : T'.IsIdentification T (.refl X)) {y : Cover I X} (hy : y ∈ regular) :
    T'.cover.derivMatrix T.cover id y = 1 := by
  obtain ⟨e, he⟩ := h (proj y) (mem_univ _)
  refine ((isLift_refl (proj y)).derivMatrix_eq T' T (mem_univ y) hy he.toIsLift).trans ?_
  refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift (proj y))) fun i => ?_
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ i).symm.trans
    ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans (by simp [Matrix.one_apply]))

/-- On the manifold, each bundle is one with given gauges on the images of convex sets. -/
private theorem QuaternionBundle.exists_isIdentificationOn
    {T₁ : InstantonKnot.MetricFrame I (Cover I X) n} (hT₁ : T₁.frame = T.cover.frame)
    (h : ∀ k : T₁.Index, ∃ j, InstantonKnot.IsConvexChart I j ∧ T₁.source k ⊆ j.target)
    (F' : QuaternionBundle T') (hT : T'.IsIdentification T (.refl X)) :
    ∃ F₁ : InstantonKnot.QuaternionBundle T₁,
      F₁.IsIdentificationOn F'.onCover.toMetricBundle (.refl _) isOpen_regular := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hT' := hT.symm
  obtain ⟨T₀, F₀, hT₀, hF₀⟩ := F'.onCover.exists_forall_isBundleMap (T := T.cover)
    (e := fun _ : Unit => .refl (Cover I X)) (fun _ => ⟨contMDiff_id.contMDiffOn,
      contMDiff_id.contMDiffOn, fun y _ =>
        (hT'.isPositive.cover (isLift_refl (proj y))).exists_matrix y (mem_univ y)⟩)
    (fun _ => ⟨(), mem_univ _⟩) (R := regular) (hR' := isOpen_regular) dense_regular
    (fun _ _ _ => Iff.rfl) fun _ _ => F'.isIdentificationOn_of_isMove
      ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun _ => rfl⟩
  obtain ⟨U, B, hU, hU1⟩ := hF₀ ()
  have h1 := hU.isIdentificationOn isOpen_regular fun x hx => ⟨hU1 x hx, by
    refine T'.cover.eq_of_sum_smul_frame_eq fun i => (hU.mfderiv_frame i hx.1).symm.trans ?_
    rw [hT₀]
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T'.cover id x i).trans ?_
    rw [hT'.derivMatrix_eq_one hx.2]
    rfl, rfl⟩
  choose j hj hTj using h
  choose τ hτ hτs using fun k => (hj k).exists_isSmoothAt F₀
  have hτ' : F₀.IsGauge T₁ τ := fun k x hx p => hτs k x (hTj k hx) p
  have hT₁₀ : T₁.frame = T₀.frame := hT₁.trans hT₀.symm
  refine ⟨.withGauges hτ' hT₁₀ hτ, ?_⟩
  have h2 : (InstantonKnot.QuaternionBundle.withGauges hτ' hT₁₀ hτ).IsIdentification
      F₀.toMetricBundle (.refl _) := InstantonKnot.MetricBundle.isIdentification_of_forall
    (InstantonKnot.MetricFrame.isIdentification_refl_iff.2 hT₁₀) fun φ x _ hφ =>
      ⟨(InstantonKnot.MetricBundle.isSmoothAt_withGauges hτ' hT₁₀).2 hφ, fun i =>
        InstantonKnot.MetricBundle.deriv_withGauges hτ' hT₁₀ hφ.isDiffAt i⟩
  simpa using (h2.on isOpen_regular).trans h1 fun _ _ => Iff.rfl

/-- **Isomorphisms on the manifold** over the identity, which at the regular points come from the
orbifold, are isomorphisms over the orbifold. -/
theorem MetricFrame.IsIdentification.exists_isBundleMap_of_cover {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} (hT : T'.IsIdentification T (.refl X))
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {S : Set (Cover I X)} (hS : IsOpen S)
    {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : F'.cover.IsCovered F.cover (.ofSet S hS) W)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : ∀ y ∈ S, y ∈ regular → W y = U (proj y)) :
    ∃ U' b, F'.IsBundleMap F (.ofSet (proj '' S) (isOpenMap_proj S hS)) U' (fun _ => 1) b ∧
      ∀ y ∈ S, y ∈ regular → U' (proj y) = U (proj y) := by
  classical
  have hD : Dense (proj ⁻¹' {x : X | lift x ∈ (regular : Set (Cover I X))} : Set (Cover I X)) :=
    dense_regular.mono fun y => lift_mem_regular_iff.2
  set j : OpenPartialHomeomorph X X := .ofSet (proj '' S) (isOpenMap_proj S hS)
  have h1 (x : X) (hx : x ∈ j.source) : ∃ e W, OrbifoldSpace.IsLift j x e ∧
      F'.cover.IsCovered F.cover e W ∧
        ∀ y ∈ e.source, proj y ∈ {x : X | lift x ∈ (regular : Set (Cover I X))} →
          W y = U (proj y) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hm : IsMove I (proj : Cover I X → X) (move (base y)) :=
      ⟨contMDiffOn_move _, contMDiffOn_move_symm _, proj_move _⟩
    obtain ⟨A, hA, hA'⟩ := (F'.isIdentificationOn_of_isMove hm).exists_isCovered
    obtain ⟨B, hB, hB'⟩ := (F.isIdentificationOn_of_isMove hm.symm).exists_isCovered
    have h2 := (hA.trans hW hm.contMDiffOn).trans hB (hm.contMDiffOn.mono inter_subset_left)
    have h3 := lift_mem_source y
    have h4 := move_base y
    set m := move (base y)
    have hs := m.isOpen_inter_preimage hS
    refine ⟨.ofSet (m.source ∩ m ⁻¹' S) hs, _, ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
      ⟨h3, by rwa [mem_preimage, h4]⟩, rfl, fun {z} hz => ⟨m z, hz.2, proj_move _ hz.1⟩,
        fun _ => rfl, fun _ => Iff.rfl⟩, .of_forall fun z hz => ⟨_, .rfl, _, ?_, ?_, h2⟩,
          fun z hz hr => ?_⟩
    · have h5 : z ∈ m.source := hz.1
      have h6 : m z ∈ S := hz.2
      simp [h5, h6, m.map_source h5]
    · filter_upwards [hs.mem_nhds hz] with w hw
      exact m.left_inv hw.1
    · have h5 : m z ∈ regular := (move_mem_regular_iff _ hz.1).2 (lift_mem_regular_iff.1 hr)
      show ((A z).trans (W (m z))).trans (B (m z)) = _
      rw [hA' z ⟨hz.1, lift_mem_regular_iff.1 hr⟩, hU _ hz.2 h5, hB' _ ⟨m.map_source hz.1, h5⟩,
        proj_move _ hz.1]
      rfl
  obtain ⟨U₁, hU₁, h2⟩ := MetricBundle.exists_isCovered_of_dense (F := F.toMetricBundle)
    (F' := F'.toMetricBundle) hD h1
  let U₂ (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ j.source then U₁ x else .refl ℝ ℍ[ℝ]
  have h3 {x : X} (hx : x ∈ j.source) : U₂ x = U₁ x := if_pos hx
  have h4 (x : X) (p q : ℍ[ℝ]) : U₂ x (p * q) = U₂ x p * U₂ x q := by
    by_cases hx : x ∈ j.source
    · rw [h3 hx]
      exact QuaternionBundle.map_mul_of_dense hD h2 (fun x hx hr p q => by
        rw [hU₁ x hx hr, hmul]) hx p q
    · rw [show U₂ x = _ from if_neg hx]
      rfl
  have hTj : T'.IsIdentification T j :=
    (hT.restrOpen (isOpenMap_proj S hS)).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩
  obtain ⟨U', b, hb, hU'⟩ := hTj.exists_isBundleMap (F := F) (F' := F') h4 fun x hx => by
    obtain ⟨e, W, he⟩ := h2 x hx
    exact ⟨e, W, he.congr fun y hy => ⟨he.proj_mem_source hy, rfl, h3 (he.proj_mem_source hy)⟩⟩
  refine ⟨U', b, hb, fun y hy hr => ?_⟩
  have h5 : proj y ∈ j.source := mem_image_of_mem _ hy
  have h6 := lift_mem_regular_iff.2 hr
  rw [hU' _ h5 h6, h3 h5, hU₁ _ h5 h6]

/-- **Common gauges** for all bundles over a Riemannian orbifold. -/
theorem QuaternionBundle.exists_commonGauges (F : QuaternionBundle T) :
    ∃ T₀ : MetricFrame I X n, T₀.IsIdentification T (.refl X) ∧
      ∀ (T' : MetricFrame I X n) (F' : QuaternionBundle T'), T'.IsIdentification T (.refl X) →
        ∃ (F₀ : QuaternionBundle T₀) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
          (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]), F'.IsBundleMap F₀ (.refl X) U (fun _ => 1) b := by
  choose j hyj hj using InstantonKnot.exists_isConvexChart (I := I) (M := Cover I X)
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.countable_cover_nhds fun y =>
    (j y).open_target.mem_nhds (hyj y)
  have hDd' (y : Cover I X) : ∃ a : D, y ∈ (j a).target := by
    obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 (hDd ▸ mem_univ y)
    exact ⟨⟨a, ha⟩, hy⟩
  have := hD.to_subtype
  let T₁ := T.cover.refine (fun a : D => (j a).open_target) hDd'
  have h1 {T' : MetricFrame I X n} (F' : QuaternionBundle T')
      (hT : T'.IsIdentification T (.refl X)) : ∃ F₁ : InstantonKnot.QuaternionBundle T₁,
        F₁.IsIdentificationOn F'.onCover.toMetricBundle (.refl _) isOpen_regular ∧
          ∀ m : Move I X, F₁.IsIdentificationOn F₁.toMetricBundle (move m) isOpen_regular := by
    obtain ⟨F₁, hF₁⟩ := F'.exists_isIdentificationOn (T₁ := T₁) rfl
      (fun k => ⟨j k.2, hj _, inter_subset_right⟩) hT
    refine ⟨F₁, hF₁, fun m => ?_⟩
    have h2 := (hF₁.trans (F'.isIdentificationOn_move m) fun _ _ => Iff.rfl).trans
      (hF₁.symm (hS := isOpen_regular) fun _ _ => Iff.rfl) fun y hy => move_mem_regular_iff m hy.2
    simpa using h2
  obtain ⟨F₁, -, hF₁⟩ := h1 F F.toMetricBundle.isIdentification_refl.toIsIdentification
  refine ⟨frameOfMoves hF₁, isIdentification_frameOfMoves hF₁ rfl, fun T' F' hT => ?_⟩
  obtain ⟨F₂, h2, h3⟩ := h1 F' hT
  obtain ⟨V, hV, hV1⟩ := exists_isCovered_bundleOfMoves h3
  obtain ⟨W, hW, hW1⟩ := (h2.symm (hS := isOpen_regular) fun _ _ => Iff.rfl).exists_isCovered
  have h4 := hT.trans (isIdentification_frameOfMoves h3 rfl).symm
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h4
  have h5 := hW.trans hV contMDiff_id.contMDiffOn
  rw [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_symm,
    ← OpenPartialHomeomorph.ofSet_univ_eq_refl] at h5
  obtain ⟨U, b, hb, -⟩ := h4.exists_isBundleMap_of_cover (F := bundleOfMoves h3) (F' := F')
    (U := fun _ => .refl ℝ ℍ[ℝ]) isOpen_univ h5 (fun _ _ _ => rfl) fun y _ hy =>
      congrArg₂ LinearIsometryEquiv.trans (hW1 y ⟨mem_univ y, hy⟩) (hV1 y hy)
  simp only [image_univ, (isOpenQuotientMap_proj I X).surjective.range_eq,
    OpenPartialHomeomorph.ofSet_univ_eq_refl] at hb
  exact ⟨bundleOfMoves h3, U, b, hb⟩

end FurtherProofs.Orbifold
