/-
A surface capped along circles of a compact Riemann surface is a closed oriented surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The capped surface as a closed oriented surface

The way back from a capped surface to the surface is a local diffeomorphism off the finitely many
centres, so the complex orientation of the surface gives signs there; a punctured coordinate disc
is connected, so they extend over the centres.  The capped surface of a compact surface is
compact, and when connected it has a genus.

## Main results

* `Manifold.exists_orientation_of_sign_off_finite`: signs off a finite set of a surface.
* `Sutured.Slides.Capping.exists_orientation`: the capped surface is orientable.
* `Sutured.Slides.Capping.compactSpace`: the capped surface of a compact surface is compact.
* `Sutured.Slides.Capping.exists_isOfType`: a connected capped surface has a genus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Manifold

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The change from a preferred chart to itself has determinant one. -/
theorem det_tangentCoordChange_refl {a y : M} (hy : y ∈ (chartAt H a).source) :
    (tangentCoordChange I a a y).det = 1 := by
  have h : tangentCoordChange I a a y = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (by rwa [extChartAt_source])
  rw [h]
  simp [ContinuousLinearMap.det]

/-- Determinants of changes of coordinates multiply. -/
theorem det_tangentCoordChange_trans {a b c y : M} (ha : y ∈ (chartAt H a).source)
    (hb : y ∈ (chartAt H b).source) (hc : y ∈ (chartAt H c).source) :
    (tangentCoordChange I a c y).det =
      (tangentCoordChange I b c y).det * (tangentCoordChange I a b y).det := by
  have h : (tangentCoordChange I b c y).comp (tangentCoordChange I a b y) =
      tangentCoordChange I a c y := ContinuousLinearMap.ext fun v =>
    tangentCoordChange_comp (I := I) (v := v) (by
      simp only [extChartAt_source]
      exact ⟨⟨ha, hb⟩, hc⟩)
  rw [← h]
  simp [ContinuousLinearMap.det, LinearMap.det_comp]

end Coordinates

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

/-- **Signs off a finite set orient a surface.**  A function whose signs satisfy the condition of
an orientation off a finite set gives an orientation, as punctured discs are connected. -/
theorem exists_orientation_of_sign_off_finite {Q : Set M} (hQ : Q.Finite) (ε : M → ℝ)
    (h : ∀ x₀ ∉ Q, ∀ᶠ x in 𝓝 x₀, 0 < ε x * ε x₀ * (tangentCoordChange 𝓘(ℝ, ℂ) x x₀ x).det) :
    Nonempty (Orientation 𝓘(ℝ, ℂ) M) := by
  classical
  -- a punctured neighbourhood of each point with one sign
  have key : ∀ q : M, ∃ V ∈ 𝓝 q, V ∩ Q ⊆ {q} ∧ V ⊆ (chartAt ℂ q).source ∧ ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ x ∈ V \ {q}, 0 < ε x * σ * (tangentCoordChange 𝓘(ℝ, ℂ) x q x).det := by
    intro q
    set c := chartAt ℂ q
    have hO : c.source ∩ (Q \ {q})ᶜ ∈ 𝓝 q :=
      (c.open_source.inter (hQ.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
        ⟨mem_chart_source ℂ q, fun h => h.2 rfl⟩
    obtain ⟨r, hr, hrO⟩ : ∃ r > 0, Metric.ball (c q) r ⊆
        c.target ∩ c.symm ⁻¹' (c.source ∩ (Q \ {q})ᶜ) := by
      refine Metric.mem_nhds_iff.1 (inter_mem (c.open_target.mem_nhds
        (c.map_source (mem_chart_source ℂ q))) ?_)
      refine (c.continuousAt_symm (c.map_source (mem_chart_source ℂ q))).preimage_mem_nhds ?_
      rwa [c.left_inv (mem_chart_source ℂ q)]
    set V := c.symm '' Metric.ball (c q) r
    have hVo : IsOpen V := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (hrO.trans inter_subset_left)
    have hqV : q ∈ V := ⟨c q, Metric.mem_ball_self hr, c.left_inv (mem_chart_source ℂ q)⟩
    have hVs : V ⊆ c.source ∩ (Q \ {q})ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hrO hw).2
    have hVc : IsPreconnected (V \ {q}) :=
      isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hVo
        ((convex_ball _ _).isPreconnected.image _
          (c.continuousOn_symm.mono (hrO.trans inter_subset_left)))
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton q)
    set s : M → ℝ := fun x => ε x * (tangentCoordChange 𝓘(ℝ, ℂ) x q x).det
    have hnQ : ∀ x ∈ V \ {q}, x ∉ Q := fun x hx hxQ => (hVs hx.1).2 ⟨hxQ, hx.2⟩
    have hlocal : ∀ x₀ ∈ V \ {q}, ∀ᶠ x in 𝓝 x₀, 0 < s x * s x₀ := fun x₀ hx₀ => by
      filter_upwards [h x₀ (hnQ x₀ hx₀),
        eventually_det_tangentCoordChange_mul_pos (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ x₀)
          (hVs hx₀.1).1,
        (chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀),
        c.open_source.mem_nhds (hVs hx₀.1).1] with x h1 h2 hx hxq
      have ht := det_tangentCoordChange_trans (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ x) hx hxq
      simp only [s, ht]
      linarith [mul_pos h1 h2]
    have hne : ∀ x ∈ V \ {q}, s x ≠ 0 := fun x hx h0 => by
      have := (hlocal x hx).self_of_nhds
      simp [h0] at this
    have hopen : IsOpen (V \ {q}) := hVo.sdiff isClosed_singleton
    have hsets : ∀ e : ℝ, e ≠ 0 → IsOpen {x ∈ V \ {q} | 0 < e * s x} := fun e he =>
      isOpen_iff_mem_nhds.2 fun x₀ hx₀ => by
        filter_upwards [hopen.mem_nhds hx₀.1, hlocal x₀ hx₀.1] with x hx hxx
        refine ⟨hx, ?_⟩
        rcases lt_or_gt_of_ne (hne x₀ hx₀.1) with h0 | h0
        · have := neg_of_mul_pos_left hx₀.2 h0.le
          exact mul_pos_of_neg_of_neg this (neg_of_mul_pos_left hxx h0.le)
        · have := pos_of_mul_pos_left hx₀.2 h0.le
          exact mul_pos this (pos_of_mul_pos_left hxx h0.le)
    obtain ⟨σ, hσ, hσV⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ x ∈ V \ {q}, 0 < σ * s x := by
      by_contra! hcon
      obtain ⟨a, ha, ha'⟩ := hcon 1 one_ne_zero
      obtain ⟨b, hb, hb'⟩ := hcon (-1) (by norm_num)
      obtain ⟨x, -, hx1, hx2⟩ := hVc _ _ (hsets 1 one_ne_zero) (hsets (-1) (by norm_num))
        (fun x hx => (lt_or_gt_of_ne (hne x hx)).symm.imp
          (fun h0 => ⟨hx, by linarith⟩) fun h0 => ⟨hx, by linarith⟩)
        ⟨b, hb, hb, by linarith [(hne b hb).symm.lt_of_le (a := (0 : ℝ)) (by linarith)]⟩
        ⟨a, ha, ha, by linarith [(hne a ha).lt_of_le (b := (0 : ℝ)) (by linarith)]⟩
      linarith [hx1.2, hx2.2]
    exact ⟨V, hVo.mem_nhds hqV, fun x hx => by_contra fun hxq => (hVs hx.1).2 ⟨hx.2, hxq⟩,
      fun x hx => (hVs hx).1, σ, hσ, fun x hx => (hσV x hx).trans_eq (by simp only [s]; ring)⟩
  choose V hV hVQ hVs σ hσ hσV using key
  obtain ⟨o, -⟩ := Orientation.exists_of_sign (I := 𝓘(ℝ, ℂ)) (M := M) (finBasis ℝ ℂ).orientation
    (fun x => if x ∈ Q then σ x else ε x) fun x₀ => by
      by_cases hx₀ : x₀ ∈ Q
      · filter_upwards [hV x₀] with x hx
        rw [if_pos hx₀]
        rcases eq_or_ne x x₀ with rfl | hne
        · rw [if_pos hx₀, det_tangentCoordChange_refl (mem_chart_source ℂ x), mul_one]
          exact mul_self_pos.2 (hσ x)
        · rw [if_neg fun hxQ => hne (hVQ x₀ ⟨hx, hxQ⟩)]
          exact hσV x₀ x ⟨hx, hne⟩
      · filter_upwards [h x₀ hx₀, hQ.isClosed.isOpen_compl.mem_nhds hx₀] with x hx hxQ
        rwa [if_neg hx₀, if_neg hxQ]
  exact ⟨o⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] in
/-- An embedded circle of a surface has dense complement. -/
theorem dense_compl_range_of_isEmbedding {γ : Circle → M} (hγ : Topology.IsEmbedding γ) :
    Dense (range γ)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  set c := chartAt ℂ x
  set g : ℂ → ℂ := fun w => ((invFun γ (c.symm w) : Circle) : ℂ)
  set O := c '' (interior (range γ) ∩ c.source)
  have hO : IsOpen O := c.isOpen_image_of_subset_source (isOpen_interior.inter c.open_source)
    inter_subset_right
  have hmaps : ∀ w ∈ O, w ∈ c.target ∧ c.symm w ∈ range γ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨c.map_source hy.2, by rw [c.left_inv hy.2]; exact interior_subset hy.1⟩
  have hgc : ContinuousOn g O := by
    refine Continuous.comp_continuousOn continuous_subtype_val (hγ.continuousOn_iff.2 ?_)
    refine (c.continuousOn_symm.mono fun w hw => (hmaps w hw).1).congr fun w hw => ?_
    exact invFun_eq (hmaps w hw).2
  have hgi : InjOn g O := fun a ha b hb hab => by
    refine c.symm.injOn (hmaps a ha).1 (hmaps b hb).1 ?_
    rw [← invFun_eq (hmaps a ha).2, ← invFun_eq (hmaps b hb).2, Subtype.ext hab]
  have hopen := Brouwer.isOpen_image_of_injOn hO hgc hgi
  have hsub : g '' O ⊆ interior (Metric.sphere (0 : ℂ) 1) :=
    interior_maximal (fun _ ⟨w, _, hw⟩ => hw ▸ (invFun γ (c.symm w)).2) hopen
  rw [interior_sphere (0 : ℂ) one_ne_zero] at hsub
  exact hsub (mem_image_of_mem g (mem_image_of_mem c ⟨hx, mem_chart_source ℂ x⟩))

end Manifold

namespace Sutured.Slides.Capping

open FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}
  {γ : Fin n → Circle → X} (C : Capping γ)

/-- **A capped surface is orientable**, by the complex orientation of the surface. -/
theorem exists_orientation [Nonempty X] :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) C.Surface) := by
  let D : C.Surface → ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (capBack C)
  refine Manifold.exists_orientation_of_sign_off_finite (finite_range C.centre)
    (fun z => (D z).det) fun z₀ hz₀ => ?_
  have hg := contMDiffAt_capBack C hz₀
  let K : C.Surface → ℂ →L[ℝ] ℂ :=
    inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id (capBack C) D z₀
  have hK : ContinuousAt (fun z => (K z).det) z₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hg.mfderiv_const (m := 0) (by simp)).continuousAt
  have heq : ∀ z, z ∈ (chartAt ℂ z₀).source → capBack C z ∈ (chartAt ℂ (capBack C z₀)).source →
      (K z).det = (tangentCoordChange 𝓘(ℝ, ℂ) (capBack C z) (capBack C z₀) (capBack C z)).det *
        ((D z).det * (tangentCoordChange 𝓘(ℝ, ℂ) z₀ z z).det) := fun z hz hgz => by
    simp only [K, inTangentCoordinates_eq id (capBack C) D (x₀ := z₀) hz hgz]
    simp [ContinuousLinearMap.det, LinearMap.det_comp, tangentCoordChange]
  have hz₀' : (K z₀).det = (D z₀).det := by
    rw [heq z₀ (mem_chart_source ℂ z₀) (mem_chart_source ℂ _),
      Manifold.det_tangentCoordChange_refl (mem_chart_source ℂ _),
      Manifold.det_tangentCoordChange_refl (mem_chart_source ℂ _), one_mul, mul_one]
  have hne : (D z₀).det ≠ 0 := fun h0 =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
      (LinearMap.ker_eq_bot.2 (bijective_mfderiv_capBack C hz₀).1)
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < (K z).det * (D z₀).det :=
    (hK.mul continuousAt_const).eventually (lt_mem_nhds (by
      show 0 < (K z₀).det * (D z₀).det
      rw [hz₀']
      exact mul_self_pos.2 hne))
  filter_upwards [hpos, (chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀),
    hg.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (capBack C z₀)).open_source.mem_nhds (mem_chart_source ℂ _))] with z hp hz hgz
  rw [heq z hz hgz] at hp
  have hX := StableMappingClass.Moduli.det_tangentCoordChange_real_pos X
    (mem_chart_source ℂ (capBack C z)) hgz
  have hinv := Manifold.det_tangentCoordChange_mul_det (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ z) hz
  set a := (tangentCoordChange 𝓘(ℝ, ℂ) z₀ z z).det
  set b := (tangentCoordChange 𝓘(ℝ, ℂ) z z₀ z).det
  have h1 : 0 < (D z).det * (D z₀).det * a :=
    pos_of_mul_pos_right (by linarith) hX.le
  have h2 : 0 < (D z).det * (D z₀).det * b * (a * a) := by
    calc (0 : ℝ) < (D z).det * (D z₀).det * a := h1
      _ = _ := by rw [← mul_one ((D z).det * (D z₀).det * a), ← hinv]; ring
  exact pos_of_mul_pos_left h2 (mul_self_nonneg a)

omit [RiemannSurface X] in
/-- **The capped surface of a compact surface is compact.** -/
theorem compactSpace [CompactSpace X] : CompactSpace C.Surface := by
  set U : Set X := ⋃ i, C.band i '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  have hU : IsOpen U :=
    isOpen_iUnion fun i => C.isOpenMap_band i _ (isOpen_univ.prod isOpen_Ioo)
  have hUγ : Uᶜ ⊆ (⋃ i, range (γ i))ᶜ := by
    refine compl_subset_compl.2 (iUnion_subset fun i => ?_)
    rw [← C.range_core i]
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨mem_univ _, by norm_num⟩⟩
  refine ⟨((hU.isClosed_compl.isCompact.image_of_continuousOn
    (C.contMDiffOn_incl.continuousOn.mono hUγ)).union (isCompact_iUnion fun p =>
      (isCompact_closedBall (0 : ℂ) 1).image (C.contMDiff_cap p).continuous)).of_isClosed_subset
    isClosed_univ fun z _ => ?_⟩
  by_cases hz : z ∈ range C.centre
  · obtain ⟨p, rfl⟩ := hz
    exact Or.inr (mem_iUnion.2 ⟨p, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  obtain ⟨x, hx, rfl⟩ : z ∈ C.incl '' (⋃ i, range (γ i))ᶜ := by rw [C.image_incl]; exact hz
  by_cases hxU : x ∈ U
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hxU
    obtain ⟨t, s⟩ := q
    have hs : s ≠ 0 := fun h => hx (mem_iUnion.2 ⟨i, (C.band_mem_circle_iff i).2 h⟩)
    have hb : (bif decide (0 < s) then |s| else -|s|) = s := by
      rcases hs.lt_or_gt with h | h <;>
        simp [h, h.le.not_gt, abs_of_neg, abs_of_pos]
    refine Or.inr (mem_iUnion.2 ⟨(i, decide (0 < s)), capPolar (t, |s|), ?_, ?_⟩)
    · rw [mem_closedBall_zero_iff, norm_capPolar, abs_abs]
      exact (abs_lt.2 hq.2).le
    · rw [← C.incl_band i _ t _ (abs_pos.2 hs), hb]
  · exact Or.inl (mem_image_of_mem _ hxU)

/-- **A connected capped surface of a compact surface has a genus.** -/
theorem exists_isOfType [CompactSpace X] [Nonempty X] [ConnectedSpace C.Surface] :
    ∃ g : ℕ, _root_.Surface.IsOfType C.Surface g 0 0 := by
  have := C.compactSpace
  obtain ⟨o⟩ := C.exists_orientation
  have hmem : ∀ x : C.Surface, chartAt ℂ x x ∈ StableMappingClass.Moduli.planeCoords.source :=
    fun _ => mem_univ _
  obtain ⟨hψ, hψ'⟩ := StableMappingClass.Moduli.contMDiffOn_planeCoords
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface hmem
  let Q := Manifold.ModelChange StableMappingClass.Moduli.planeCoords C.Surface hmem
  obtain ⟨oQ, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 Q ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oQ Ψ).exists
  have e : C.Surface ≃ₜ Manifold.OverHalfSpace 2 Q := Φ.toHomeomorph.trans Ψ.toHomeomorph
  have := e.t2Space
  have := e.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 Q) :=
    e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ : Nonempty C.Surface := inferInstance
  obtain ⟨g, hg⟩ := _root_.Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (e x)
  refine ⟨g, hg.of_homeomorph (Homeomorph.trans ?_ e.symm)⟩
  exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (e x))).trans
    (Homeomorph.Set.univ _)

end Sutured.Slides.Capping

end
