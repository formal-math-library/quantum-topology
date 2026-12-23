/-
2-handles attached along tubes in the boundary, with rounded corners.
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HandleUnion
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OpenHandle
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Rounding

/-!
# 2-handles with rounded corners

A 2-handle that is attached without corners, along a half tube, gives the same 4-manifold as the
handle `D² × D²` glued along a solid torus `S¹ × D²` in the boundary, once the corners are rounded:
the old manifold is pushed out of the half-balls of radius `1` in the half tubes, whose place the
handle takes.

## Main definitions

* `FurtherNotions.RelativeHandlebody.makeRoom`: the push of the old manifold.
* `FurtherNotions.RelativeHandlebody.roundedHandle`: the handle `D² × D²` in the new manifold.

## Main results

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_isHandleUnion`: the new manifold is
  the union of the old one and of handles `D² × D²`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open Rounding

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}

/-! ### Making room for the handles -/

open Classical in
/-- The map of `B` that pushes everything out of the half-balls of radius `1` in the half tubes. -/
def makeRoom (T : Fin n → Circle × EuclideanHalfSpace 3 → B) (x : B) : B :=
  if hx : ∃ (p : Fin n × Circle × EuclideanHalfSpace 3), T p.1 p.2 = x then
    T hx.choose.1 (hx.choose.2.1, unpress hx.choose.2.2) else x

variable {T : Fin n → Circle × EuclideanHalfSpace 3 → B}

/-- The map on a half tube. -/
theorem makeRoom_apply (hT : IsHalfTubeFamily T) (i : Fin n) (u : Circle)
    (y : EuclideanHalfSpace 3) : makeRoom T (T i (u, y)) = T i (u, unpress y) := by
  have hx : ∃ (p : Fin n × Circle × EuclideanHalfSpace 3), T p.1 p.2 = T i (u, y) :=
    ⟨(i, u, y), rfl⟩
  rw [makeRoom, dif_pos hx]
  have h : hx.choose = (i, u, y) := by
    obtain ⟨h1, h2⟩ := hT.injective _ _ _ _ hx.choose_spec
    exact Prod.ext h1 h2
  rw [h]

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- Outside the half tubes nothing moves. -/
theorem makeRoom_of_forall_ne {x : B} (hx : ∀ i p, T i p ≠ x) : makeRoom T x = x :=
  dif_neg fun ⟨_, hp⟩ => hx _ _ hp

/-- The half-balls of squared radius `r` in the half tubes. -/
def innerTubes (T : Fin n → Circle × EuclideanHalfSpace 3 → B) (r : ℝ) : Set B :=
  {x | ∃ i u y, ‖y.1‖ ^ 2 ≤ r ∧ T i (u, y) = x}

/-- Outside the half-balls of squared radius `2` nothing moves. -/
theorem makeRoom_of_notMem (hT : IsHalfTubeFamily T) {x : B} (hx : x ∉ innerTubes T 2) :
    makeRoom T x = x := by
  by_cases h : ∃ i p, T i p = x
  · obtain ⟨i, ⟨u, y⟩, rfl⟩ := h
    rw [makeRoom_apply hT, unpress_of_le]
    by_contra hy
    exact hx ⟨i, u, y, (not_le.1 hy).le, rfl⟩
  · push Not at h
    exact makeRoom_of_forall_ne h

/-- The half-balls in the half tubes make up a compact set. -/
theorem isCompact_innerTubes (hT : IsHalfTubeFamily T) (r : ℝ) : IsCompact (innerTubes T r) := by
  have h0 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj 0).continuous
  have h1 : IsCompact {y : EuclideanHalfSpace 3 | ‖y.1‖ ^ 2 ≤ r} := by
    have h2 : IsCompact {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ^ 2 ≤ r} := by
      refine (isCompact_closedBall 0 (√r)).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const) fun y hy => ?_
      exact mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le hy)
    exact h0.isClosedEmbedding_subtypeVal.isCompact_preimage h2
  have h2 : innerTubes T r = ⋃ i, T i '' (univ ×ˢ {y : EuclideanHalfSpace 3 | ‖y.1‖ ^ 2 ≤ r}) := by
    ext x
    simp [innerTubes]
  rw [h2]
  exact isCompact_iUnion fun i =>
    (isCompact_univ.prod h1).image (hT.isLocalDiffeomorph i).contMDiff.continuous

/-- Near a point outside the half-balls of squared radius `2` nothing moves. -/
theorem makeRoom_eventuallyEq [T2Space B] (hT : IsHalfTubeFamily T) {x : B}
    (hx : x ∉ innerTubes T 2) : makeRoom T =ᶠ[𝓝 x] id := by
  filter_upwards [(isCompact_innerTubes hT 2).isClosed.isOpen_compl.mem_nhds hx] with z hz
  exact makeRoom_of_notMem hT hz

/-- The map that makes room is continuous. -/
theorem continuous_makeRoom [T2Space B] (hT : IsHalfTubeFamily T) : Continuous (makeRoom T) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ innerTubes T 2
  · obtain ⟨i, u, y, -, rfl⟩ := hx
    have h1 : IsOpenEmbedding (T i) := .of_continuous_injective_isOpenMap
      (hT.isLocalDiffeomorph i).contMDiff.continuous (fun p q h => (hT.injective _ _ _ _ h).2)
      (hT.isLocalDiffeomorph i).isOpenMap
    rw [← h1.continuousAt_iff]
    have h2 : makeRoom T ∘ T i = T i ∘ Prod.map id unpress := by
      ext ⟨u, y⟩
      exact makeRoom_apply hT i u y
    rw [h2]
    exact (h1.continuous.comp (continuous_id.prodMap continuous_unpress)).continuousAt
  · exact continuousAt_id.congr (makeRoom_eventuallyEq hT hx).symm

/-- The map that makes room is injective. -/
theorem injective_makeRoom (hT : IsHalfTubeFamily T) : Injective (makeRoom T) := by
  have hu : Injective unpress := fun y z h =>
    Subtype.ext (by rw [← press_unpress y, h, press_unpress])
  have key : ∀ i u y x, (∀ j p, T j p ≠ x) → makeRoom T (T i (u, y)) ≠ makeRoom T x := by
    intro i u y x hx h
    rw [makeRoom_apply hT, makeRoom_of_forall_ne hx] at h
    exact hx _ _ h
  intro x x' h
  by_cases hx : ∃ i p, T i p = x <;> by_cases hx' : ∃ i p, T i p = x'
  · obtain ⟨i, ⟨u, y⟩, rfl⟩ := hx
    obtain ⟨j, ⟨v, z⟩, rfl⟩ := hx'
    rw [makeRoom_apply hT, makeRoom_apply hT] at h
    obtain ⟨rfl, h1⟩ := hT.injective _ _ _ _ h
    rw [Prod.ext_iff] at h1
    rw [show u = v from h1.1, hu h1.2]
  · obtain ⟨i, ⟨u, y⟩, rfl⟩ := hx
    push Not at hx'
    exact absurd h (key i u y x' hx')
  · obtain ⟨i, ⟨u, y⟩, rfl⟩ := hx'
    push Not at hx
    exact absurd h.symm (key i u y x hx)
  · push Not at hx hx'
    rwa [makeRoom_of_forall_ne hx, makeRoom_of_forall_ne hx'] at h

/-- The image of the map consists of the points outside the open half-balls. -/
theorem mem_range_makeRoom_iff (hT : IsHalfTubeFamily T) {x : B} :
    x ∈ range (makeRoom T) ↔ ∀ i u y, T i (u, y) = x → 1 ≤ ‖y.1‖ ^ 2 := by
  constructor
  · rintro ⟨x, rfl⟩ i u y h
    by_cases hx : ∃ i p, T i p = x
    · obtain ⟨j, ⟨v, z⟩, rfl⟩ := hx
      rw [makeRoom_apply hT] at h
      obtain ⟨-, h1⟩ := hT.injective _ _ _ _ h
      rw [show y = unpress z from congrArg Prod.snd h1]
      exact one_le_norm_unpress z
    · push Not at hx
      rw [makeRoom_of_forall_ne hx] at h
      exact absurd h (hx _ _)
  · intro h
    by_cases hx : ∃ i p, T i p = x
    · obtain ⟨i, ⟨u, y⟩, rfl⟩ := hx
      have h1 := h i u y rfl
      have h2 : 0 ≤ press y.1 0 := by
        rw [press_apply_zero]
        exact mul_nonneg y.2 (rise_nonneg_iff.2 h1)
      exact ⟨T i (u, ⟨press y.1, h2⟩), by rw [makeRoom_apply hT, unpress_eq rfl h1]⟩
    · push Not at hx
      exact ⟨x, makeRoom_of_forall_ne hx⟩

/-- The image of the map does not meet the attaching circles. -/
theorem makeRoom_notMem (hT : IsHalfTubeFamily T) (x : B) : makeRoom T x ∉ attachingCircles T := by
  rintro ⟨i, u, h⟩
  have h1 := (mem_range_makeRoom_iff hT).1 ⟨x, rfl⟩ i u _ h
  norm_num at h1

/-- The map that makes room is closed. -/
theorem isClosedMap_makeRoom [T2Space B] (hT : IsHalfTubeFamily T) : IsClosedMap (makeRoom T) := by
  intro C hC
  let U : Set B := ⋃ i, T i '' (univ ×ˢ {y : EuclideanHalfSpace 3 | ‖y.1‖ ^ 2 < 3})
  have hU : IsOpen U := isOpen_iUnion fun i => (hT.isLocalDiffeomorph i).isOpenMap _
    (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
  have h1 : makeRoom T '' C = makeRoom T '' (C ∩ innerTubes T 3) ∪ (C \ U) := by
    have h2 : C = C ∩ innerTubes T 3 ∪ C \ U := by
      rw [sdiff_eq, ← inter_union_distrib_left, eq_comm, inter_eq_left]
      intro x _
      by_cases hx : x ∈ U
      · obtain ⟨i, ⟨u, y⟩, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 hx
        exact Or.inl ⟨i, u, y, le_of_lt hy, rfl⟩
      · exact Or.inr hx
    conv_lhs => rw [h2, image_union]
    refine congrArg _ ((image_congr fun x hx => makeRoom_of_notMem hT ?_).trans (image_id _))
    rintro ⟨i, u, y, hy, rfl⟩
    exact hx.2 (mem_iUnion.2 ⟨i, (u, y), ⟨mem_univ _, show ‖y.1‖ ^ 2 < 3 by linarith⟩, rfl⟩)
  rw [h1]
  refine IsClosed.union ?_ (hC.sdiff hU)
  exact (((isCompact_innerTubes hT 3).inter_left hC).image (continuous_makeRoom hT)).isClosed

/-! ### The old manifold in the new one -/

variable {f : B → X} {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- The open part of a handle does not meet the old manifold. -/
theorem handle_ne_of_norm_lt (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h) {a : ℂ}
    (ha : ‖a‖ < 1) (i : Fin n) (v : Kirby.UnknotZeroTrace.Disc) (x : B) :
    h i (a, v) ≠ f (makeRoom T x) := by
  intro e
  by_cases h0 : a = 0
  · rw [h0] at e
    exact hX.handle_zero_ne (makeRoom_notMem hT x) i v e
  · rw [hX.handle_eq_of_ne_zero h0] at e
    have hb : ‖(bowl ‖a‖ v.val).1‖ = ‖a‖ := by rw [norm_bowl, abs_norm]
    have h1 := hX.injOn (fun h => h0 ?_) (makeRoom_notMem hT x) e
    · have h2 := (mem_range_makeRoom_iff hT).1 ⟨x, rfl⟩ _ _ _ h1
      rw [hb] at h2
      nlinarith [norm_nonneg a]
    · rw [hT.apply_mem_attachingCircles_iff, ← norm_eq_zero, hb, norm_eq_zero] at h
      exact h

/-- Open sets off the attaching circles are open in the new manifold. -/
theorem isOpen_image_of_disjoint (hX : IsTwoHandleAttachment T f h) {U : Set B} (hU : IsOpen U)
    (hd : U ⊆ (attachingCircles T)ᶜ) : IsOpen (f '' U) := by
  have hf : IsLocalHomeomorphOn f (attachingCircles T)ᶜ :=
    IsLocalDiffeomorphOn.isLocalHomeomorphOn fun x => hX.isLocalDiffeomorphAt x x.2
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← hf.map_nhds_eq (hd hx)]
  exact Filter.image_mem_map (hU.mem_nhds hx)

/-- After making room the old manifold is a closed part of the new one. -/
theorem isClosedEmbedding_comp_makeRoom [T2Space B] (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) : IsClosedEmbedding (f ∘ makeRoom T) := by
  refine .of_continuous_injective_isClosedMap ?_ ?_ ?_
  · refine continuous_iff_continuousAt.2 fun x => ?_
    exact (hX.isLocalDiffeomorphAt _ (makeRoom_notMem hT x)).contMDiffAt.continuousAt.comp
      (continuous_makeRoom hT).continuousAt
  · intro x x' hx
    exact injective_makeRoom hT (hX.injOn (makeRoom_notMem hT x) (makeRoom_notMem hT x') hx)
  · intro C hC
    have hD := isClosedMap_makeRoom hT C hC
    have h1 : (f ∘ makeRoom T '' C)ᶜ = f '' ((attachingCircles T)ᶜ \ makeRoom T '' C) ∪
        ⋃ i, h i '' (ball 0 1 ×ˢ univ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
        · refine Or.inl ⟨b, ⟨hb, ?_⟩, rfl⟩
          rintro ⟨c, hc, rfl⟩
          exact hx ⟨c, hc, rfl⟩
        · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨mem_ball_self one_pos, mem_univ _⟩, rfl⟩)
      · rintro (⟨b, ⟨hb, hb'⟩, rfl⟩ | hx) ⟨c, hc, e⟩
        · exact hb' ⟨c, hc, hX.injOn (makeRoom_notMem hT c) hb e⟩
        · obtain ⟨i, ⟨a, v⟩, ⟨ha, -⟩, rfl⟩ := mem_iUnion.1 hx
          exact handle_ne_of_norm_lt hT hX (mem_ball_zero_iff.1 ha) i v c e.symm
    rw [← isOpen_compl_iff, h1]
    refine IsOpen.union ?_ (isOpen_iUnion fun i => (hX.handle_isLocalDiffeomorph i).isOpenMap _
      (isOpen_ball.prod isOpen_univ))
    exact isOpen_image_of_disjoint hX
      (hT.isClosed_attachingCircles.isOpen_compl.sdiff hD) sdiff_subset

/-- Off the unit circle in the boundary the map `unpress` is smooth with bijective differential. -/
theorem contMDiffAt_unpress {y : EuclideanHalfSpace 3} (hy : y.1 0 ≠ 0 ∨ ‖y.1‖ ≠ 1) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ unpress y ∧ Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) unpress y) := by
  obtain ⟨L, hL, hLi, h⟩ := exists_ambient_unpress hy
  have h1 := contMDiffAt_of_ambient hL h
  refine ⟨h1, ?_⟩
  have hv : ∀ z : EuclideanHalfSpace 3, HasMFDerivAt (𝓡∂ 3) (𝓡 3)
      (fun z : EuclideanHalfSpace 3 => z.1) z
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := fun z => mfderiv_val_halfSpace z ▸
      ((contMDiff_val_halfSpace (k := 1) z).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := (hv _).comp y (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := ((hL.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y
    (hv y)).congr_of_eventuallyEq h
  have h4 := hasMFDerivAt_unique h2 h3
  have h5 : ∀ v, mfderiv (𝓡∂ 3) (𝓡∂ 3) unpress y v = fderiv ℝ L y.1 v := fun v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v) h4
  rw [show ⇑(mfderiv (𝓡∂ 3) (𝓡∂ 3) unpress y) = fderiv ℝ L y.1 from funext h5]
  exact ⟨hLi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ L y.1).toLinearMap)).1 hLi⟩

/-- Off the corners the old manifold lies smoothly in the new one. -/
theorem contMDiffAt_comp_makeRoom [T2Space B] (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) {x : B} (hx : x ∉ cornerTori T) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (f ∘ makeRoom T) x ∧
      Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (f ∘ makeRoom T) x) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases h : ∃ i p, T i p = x
  · obtain ⟨i, ⟨u, y⟩, rfl⟩ := h
    have hy : y.1 0 ≠ 0 ∨ ‖y.1‖ ≠ 1 := by
      by_contra h
      push Not at h
      exact hx ⟨i, u, y, h.1, h.2, rfl⟩
    obtain ⟨h1, h2⟩ := contMDiffAt_unpress hy
    have h3 := (hT.isLocalDiffeomorph i (u, unpress y)).comp (𝓡∂ 4) X (hX.isLocalDiffeomorphAt _
      (makeRoom_apply hT i u y ▸ makeRoom_notMem hT _))
    have h4 : (f ∘ makeRoom T) ∘ T i = (f ∘ T i) ∘ Prod.map id unpress := by
      ext ⟨u, y⟩
      exact congrArg f (makeRoom_apply hT i u y)
    have h5 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 3)) ((𝓡 1).prod (𝓡∂ 3)) ∞
        (Prod.map (id : Circle → Circle) unpress) (u, y) := contMDiffAt_id.prodMap h1
    have h6 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (f ∘ makeRoom T) (T i (u, y)) := by
      rw [← (hT.isLocalDiffeomorph i (u, y)).contMDiffAt_comp_iff, h4]
      exact ContMDiffAt.comp (g := f ∘ T i) (u, y) h3.contMDiffAt h5
    refine ⟨h6, ?_⟩
    refine Manifold.bijective_mfderiv_of_comp_isLocalDiffeomorphAt
      (hT.isLocalDiffeomorph i (u, y)) hn (h6.mdifferentiableAt hn) ?_
    have h7 := (hasMFDerivAt_id (I := 𝓡 1) u).prodMap (p := (u, y))
      (h1.mdifferentiableAt hn).hasMFDerivAt
    rw [h4, mfderiv_comp (u, y) (g := f ∘ T i) (h3.mdifferentiableAt hn) (h5.mdifferentiableAt hn),
      h7.mfderiv]
    refine (h3.bijective_mfderiv (by simp)).comp (Bijective.prodMap ?_ h2)
    rw [mfderiv_id]
    exact bijective_id
  · have h0 : x ∉ innerTubes T 2 := fun ⟨i, u, y, _, e⟩ => h ⟨i, (u, y), e⟩
    have h1 : f ∘ makeRoom T =ᶠ[𝓝 x] f := (makeRoom_eventuallyEq hT h0).fun_comp f
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x :=
      hX.isLocalDiffeomorphAt x fun ⟨i, u, e⟩ => h ⟨i, _, e⟩
    refine ⟨h2.contMDiffAt.congr_of_eventuallyEq h1, ?_⟩
    rw [h1.mfderiv_eq]
    exact h2.bijective_mfderiv (by simp)

/-- Off the corners the old manifold lies in the new one with its orientation. -/
theorem preservesAt_comp_makeRoom [T2Space B] [IsManifold (𝓡∂ 4) 1 B] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) B} {oX : Manifold.Orientation (𝓡∂ 4) X}
    (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h)
    (ho : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x) {x : B} (hx : x ∉ cornerTori T) :
    o.PreservesAt oX (f ∘ makeRoom T) x := by
  have key : ∀ x ∉ innerTubes T 2, o.PreservesAt oX (f ∘ makeRoom T) x := by
    intro x hx
    refine (ho x ?_).congr_of_eventuallyEq ((makeRoom_eventuallyEq hT hx).fun_comp f).symm
    rintro ⟨i, u, e⟩
    exact hx ⟨i, u, _, by norm_num, e⟩
  by_cases h0 : x ∈ innerTubes T 2
  · obtain ⟨i, u, y, -, rfl⟩ := h0
    -- the half-line over the point
    have hy : ∀ t : ℝ,
        0 ≤ (y.1 + |t| • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      intro t
      have h1 : 0 ≤ y.1 0 := y.2
      simpa using add_nonneg h1 (abs_nonneg t)
    let c : ℝ → EuclideanHalfSpace 3 := fun t => ⟨y.1 + |t| • EuclideanSpace.single 0 1, hy t⟩
    have hc0 : c 0 = y := Subtype.ext (by simp [c])
    have hct : ∀ t, (c t).1 0 = y.1 0 + |t| := fun t => by simp [c]
    have hc : Continuous c := by
      refine continuous_induced_rng.2 ?_
      exact continuous_const.add (continuous_abs.smul continuous_const)
    have hU : IsPreconnected (range fun t => T i (u, c t)) :=
      isPreconnected_range ((hT.isLocalDiffeomorph i).contMDiff.continuous.comp
        (continuous_const.prodMk hc))
    have hU' : ∀ z ∈ range fun t => T i (u, c t), z ∉ cornerTori T := by
      rintro _ ⟨t, rfl⟩ ⟨j, v, w, h1, h2, h3⟩
      obtain ⟨-, h4⟩ := hT.injective _ _ _ _ h3
      have h5 : w = c t := congrArg Prod.snd h4
      subst h5
      rw [hct] at h1
      have h6 : 0 ≤ y.1 0 := y.2
      have h7 : t = 0 := abs_eq_zero.1 (by linarith [abs_nonneg t])
      subst h7
      rw [hc0] at h2
      exact hx ⟨i, u, y, by simpa using h1, h2, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected hU
      (fun z hz => (contMDiffAt_comp_makeRoom hT hX (hU' z hz)).1.of_le (by simp))
      (fun z hz => (contMDiffAt_comp_makeRoom hT hX (hU' z hz)).2) ⟨2, rfl⟩ (key _ ?_)
      ⟨0, congrArg (fun y => T i (u, y)) hc0⟩
    rintro ⟨j, v, w, h1, h3⟩
    obtain ⟨-, h4⟩ := hT.injective _ _ _ _ h3
    have h5 : w = c 2 := congrArg Prod.snd h4
    subst h5
    have h6 := norm_sq_eq_add (c 2).1
    have h7 : 0 ≤ y.1 0 := y.2
    rw [hct, abs_of_pos two_pos] at h6
    nlinarith [sq_nonneg ((c 2).1 1), sq_nonneg ((c 2).1 2)]
  · exact key x h0

/-! ### The handles -/

/-- The handles are embedded disjointly. -/
theorem IsTwoHandleAttachment.eq_of_handle_eq (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) {i j : Fin n} {p q : ℂ × Kirby.UnknotZeroTrace.Disc}
    (e : h i p = h j q) : i = j ∧ p = q := by
  obtain ⟨a, v⟩ := p
  obtain ⟨b, w⟩ := q
  have hn : ∀ {a : ℂ}, a ≠ 0 → ∀ i u (v : Kirby.UnknotZeroTrace.Disc),
      T i (u, bowl ‖a‖ v.val) ∉ attachingCircles T := fun ha i u v => by
    rw [hT.apply_mem_attachingCircles_iff]
    exact bowl_ne_zero (norm_ne_zero_iff.2 ha) _
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb] at e ⊢
    obtain ⟨h1, h2⟩ := hX.cocore_injective _ _ _ _ e
    exact ⟨h1, by rw [h2]⟩
  · rw [ha, hX.handle_eq_of_ne_zero hb] at e
    exact absurd e (hX.handle_zero_ne (hn hb _ _ _) _ _)
  · rw [hb, hX.handle_eq_of_ne_zero ha] at e
    exact absurd e.symm (hX.handle_zero_ne (hn ha _ _ _) _ _)
  · rw [hX.handle_eq_of_ne_zero ha, hX.handle_eq_of_ne_zero hb] at e
    obtain ⟨h1, h2⟩ := hT.injective _ _ _ _ (hX.injOn (hn ha _ _ _) (hn hb _ _ _) e)
    rw [Prod.ext_iff] at h2
    have h3 : bowl ‖a‖ v.val = bowl ‖b‖ w.val := h2.2
    have h4 : ‖a‖ = ‖b‖ := by
      have h5 := congrArg (fun y : EuclideanHalfSpace 3 => ‖y.1‖) h3
      simpa only [norm_bowl, abs_norm] using h5
    refine ⟨h1, Prod.ext ?_ (Kirby.UnknotZeroTrace.Disc.ext ?_)⟩
    · rw [← Complex.norm_mul_exp_arg_mul_I a, ← Complex.norm_mul_exp_arg_mul_I b, h4,
        ← Circle.coe_exp, ← Circle.coe_exp, show Circle.exp a.arg = Circle.exp b.arg from h2.1]
    · rw [← discPoint_bowl (norm_pos_iff.2 ha) v.norm_val_le, h3,
        discPoint_bowl (norm_pos_iff.2 hb) w.norm_val_le]

/-- The handle `D² × D²` in the new manifold: its second coordinate is the point of the disc of the
handle `ℂ × D²` when the first one is zero, and the point of the boundary under it when the first
one has norm one. -/
def roundedHandle (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X) (i : Fin n) (q : ℂ × ℂ) : X :=
  h i (q.1, Kirby.UnknotZeroTrace.toDisc (Complex.orthonormalBasisOneI.repr (unround q).2))

/-- The half-sphere over the disc in the boundary, in the coordinates of the handle. -/
theorem unpress_floorPoint (u : Circle) {b : ℂ} (hb : ‖b‖ ≤ 1) : unpress (floorPoint b) =
    bowl 1 (Complex.orthonormalBasisOneI.repr (unround (u, b)).2) := by
  have hq : ((u : ℂ), b) ∈ bidisc := mem_bidisc.2 ⟨u.norm_coe.le, hb⟩
  set v := (unround (u, b)).2 with hv
  have h1 : ‖(bowl 1 (Complex.orthonormalBasisOneI.repr v)).1‖ ^ 2 = 1 := by
    rw [norm_bowl, abs_one, one_pow]
  have h2 : b = (2 / (1 + ‖v‖ ^ 2)) • v := by
    have h3 : (roundOff (unround (u, b))).2 = b := by rw [roundOff_unround hq]
    rw [← h3, roundOff, fst_unround hq, discFactor, u.norm_coe, ← hv]
    norm_num
  refine unpress_eq ?_ h1.ge
  ext i
  by_cases hi : i = 0
  · rw [hi, press_apply_zero, h1, rise_of_le (by norm_num)]
    simp [floorPoint]
  · rw [press_apply_of_ne hi]
    have h4 : ‖Complex.orthonormalBasisOneI.repr v‖ = ‖v‖ := LinearIsometryEquiv.norm_map _ _
    fin_cases i
    · exact absurd rfl hi
    · have h5 := congrArg Complex.re h2
      rw [Complex.smul_re, smul_eq_mul] at h5
      simp [bowl, floorPoint, h4, h5]
      ring
    · have h5 := congrArg Complex.im h2
      rw [Complex.smul_im, smul_eq_mul] at h5
      simp [bowl, floorPoint, h4, h5]
      ring

/-- On `∂D² × D²` the handle lies on the tube in the boundary of the old manifold. -/
theorem roundedHandle_coe (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h) (i : Fin n)
    (u : Circle) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    roundedHandle h i (u, b) = f (makeRoom T (T i (u, floorPoint b))) := by
  have hq : ((u : ℂ), b) ∈ bidisc := mem_bidisc.2 ⟨u.norm_coe.le, hb⟩
  have hv : ‖Complex.orthonormalBasisOneI.repr (unround (u, b)).2‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_bidisc.1 (unround_mem hq)).2
  have h1 := hX.handle_eq i u 1 (Kirby.UnknotZeroTrace.toDisc
    (Complex.orthonormalBasisOneI.repr (unround (u, b)).2)) one_pos
  rw [Kirby.UnknotZeroTrace.val_toDisc hv, ← unpress_floorPoint u hb, ← makeRoom_apply hT,
    Complex.ofReal_one, one_mul] at h1
  exact h1

/-- Off the corner the handle is smooth up to the boundary, with bijective differential. -/
theorem isLocalDiffeomorphWithinAt_roundedHandle (hX : IsTwoHandleAttachment T f h) (i : Fin n)
    {q : ℂ × ℂ} (hq : q ∈ bidisc) (hq1 : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) (roundedHandle h i) bidisc q := by
  obtain ⟨L, hL, hLi, hl⟩ := exists_ambient_unround hq hq1
  let E := Complex.orthonormalBasisOneI.repr
  let G : ℂ × ℂ → ℂ × Kirby.UnknotZeroTrace.Disc := fun q =>
    (q.1, Kirby.UnknotZeroTrace.toDisc (E (unround q).2))
  have hE : ∀ z ∈ bidisc, ‖E (unround z).2‖ ≤ 1 := fun z hz => by
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_bidisc.1 (unround_mem hz)).2
  have hG : ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) ∞ G bidisc q := by
    refine ContMDiffWithinAt.prodMk (contDiff_fst.contMDiff q).contMDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun z => E (L z).2) q :=
      E.contDiff.contDiffAt.comp q (contDiffAt_snd.comp q hL)
    have h2 : {z | z ∈ bidisc ∧ unround z = L z} ∈ 𝓝[bidisc] q := by
      filter_upwards [self_mem_nhdsWithin, hl] with z h3 h4 using ⟨h3, h4⟩
    have h3 := Kirby.UnknotZeroTrace.contMDiffWithinAt_toDisc_comp
      (s := {z | z ∈ bidisc ∧ unround z = L z}) h1 (fun z hz => by
        rw [← hz.2]
        exact hE z hz.1) (mem_of_mem_nhdsWithin hq h2)
    refine (h3.congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin h2
    · rw [hz.2]
    · rw [hl.self_of_nhdsWithin hq]
  have hh := hX.handle_isLocalDiffeomorph i (G q)
  have hA := (hG.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  refine ⟨hh.contMDiffAt.comp_contMDiffWithinAt q hG, _,
    (hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt q hA, ?_⟩
  refine (hh.bijective_mfderiv (by simp)).comp ?_
  -- the differential, read in the plane
  have hv : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2))
      (fun p : ℂ × Kirby.UnknotZeroTrace.Disc => (p.1, p.2.val)) (G q) :=
    ((contMDiff_fst (n := 1)).prodMk_space ((Kirby.UnknotZeroTrace.Disc.contMDiff_val.of_le
      (by simp)).comp contMDiff_snd)).mdifferentiableAt one_ne_zero
  let E' : (ℂ × ℂ) ≃L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr E.toContinuousLinearEquiv
  have h1 := hv.hasMFDerivAt.comp_hasMFDerivWithinAt q hA
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) (E' ∘ L) bidisc q
      ((E' : (ℂ × ℂ) →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2)).comp (fderiv ℝ L q)) :=
    (E'.hasFDerivAt.comp q
      (hL.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt.hasMFDerivWithinAt
  have h3 : (fun p : ℂ × Kirby.UnknotZeroTrace.Disc => (p.1, p.2.val)) ∘ G =ᶠ[𝓝[bidisc] q]
      E' ∘ L := by
    filter_upwards [self_mem_nhdsWithin, hl] with z hz hz'
    rw [comp_apply, comp_apply, ← hz']
    exact Prod.ext (fst_unround hz).symm (Kirby.UnknotZeroTrace.val_toDisc (hE z hz))
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) bidisc q := by
    refine (uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _)) ?_ q
      hq).uniqueMDiffWithinAt
    rw [bidisc, interior_prod_eq, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).prod (nonempty_ball.2 one_pos)
  have h4 := hu.eq h2 (h1.congr_of_eventuallyEq h3.symm (h3.self_of_nhdsWithin hq).symm)
  let A : ℂ × ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) G bidisc q
  have hAi : Injective A := fun v w e => by
    refine hLi (E'.injective ?_)
    have h5 := fun v => congrArg (fun D : ℂ × ℂ →L[ℝ] ℂ × EuclideanSpace ℝ (Fin 2) => D v) h4
    exact (h5 v).trans ((congrArg (mfderiv (𝓘(ℝ, ℂ).prod (𝓡∂ 2))
      𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) (fun p : ℂ × Kirby.UnknotZeroTrace.Disc =>
        (p.1, p.2.val)) (G q)) e).trans (h5 w).symm)
  exact ⟨hAi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    E'.toLinearEquiv.finrank_eq).1 hAi⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- The handle `D² × D²` is the part of the handle `ℂ × D²` over the unit disc. -/
theorem mem_image_roundedHandle (i : Fin n) {a : ℂ} (ha : ‖a‖ ≤ 1)
    (v : Kirby.UnknotZeroTrace.Disc) : h i (a, v) ∈ roundedHandle h i '' bidisc := by
  have h1 : ‖Complex.orthonormalBasisOneI.repr.symm v.val‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact v.norm_val_le
  have h2 : (a, Complex.orthonormalBasisOneI.repr.symm v.val) ∈ bidisc := mem_bidisc.2 ⟨ha, h1⟩
  refine ⟨_, mapsTo_roundOff h2, congrArg (h i) (Prod.ext rfl (Kirby.UnknotZeroTrace.Disc.ext ?_))⟩
  simp only [unround_roundOff h2, LinearIsometryEquiv.apply_symm_apply]
  exact Kirby.UnknotZeroTrace.val_toDisc v.norm_val_le

/-- **The usual picture.**  The 4-manifold that arises by attaching 2-handles along half tubes is
the union of the old one and of handles `D² × D²`, glued along the tubes in the boundary. -/
theorem IsTwoHandleAttachment.exists_isHandleUnion [T2Space B] [IsManifold (𝓡∂ 4) 1 B]
    [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) B}
    {oX : Manifold.Orientation (𝓡∂ 4) X} (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h) (ho : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x) :
    ∃ g η, IsHandleUnion T g η ∧ ∀ x ∉ cornerTori T, o.PreservesAt oX g x := by
  have hE : ∀ z ∈ bidisc, ‖Complex.orthonormalBasisOneI.repr (unround z).2‖ ≤ 1 := fun z hz => by
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_bidisc.1 (unround_mem hz)).2
  have hg := isClosedEmbedding_comp_makeRoom hT hX
  refine ⟨f ∘ makeRoom T, roundedHandle h, ⟨hg, fun i => ?_, ?_, ?_, ?_,
    fun x hx => (contMDiffAt_comp_makeRoom hT hX hx).1,
    fun x hx => (contMDiffAt_comp_makeRoom hT hX hx).2,
    fun i q => isLocalDiffeomorphWithinAt_roundedHandle hX i⟩,
    fun x hx => preservesAt_comp_makeRoom hT hX ho hx⟩
  · refine (hX.handle_isLocalDiffeomorph i).contMDiff.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ?_)
    refine Kirby.UnknotZeroTrace.Disc.isEmbedding_val.isInducing.continuousOn_iff.2 ?_
    refine (Complex.orthonormalBasisOneI.repr.continuous.comp_continuousOn
      (continuous_snd.comp_continuousOn continuousOn_unround)).congr fun z hz => ?_
    exact Kirby.UnknotZeroTrace.val_toDisc (hE z hz)
  · intro i j p hp q hq e
    obtain ⟨h1, h2⟩ := hX.eq_of_handle_eq hT e
    rw [Prod.ext_iff] at h2
    refine ⟨h1, ?_⟩
    have h3 := congrArg Kirby.UnknotZeroTrace.Disc.val h2.2
    simp only [Kirby.UnknotZeroTrace.val_toDisc (hE p hp),
      Kirby.UnknotZeroTrace.val_toDisc (hE q hq)] at h3
    rw [← roundOff_unround hp, ← roundOff_unround hq]
    refine congrArg _ (Prod.ext ?_ (Complex.orthonormalBasisOneI.repr.injective h3))
    rw [fst_unround hp, fst_unround hq]
    exact h2.1
  · intro x i q hq
    constructor
    · intro e
      rcases (mem_bidisc.1 hq).1.lt_or_eq with h1 | h1
      · exact absurd e.symm (handle_ne_of_norm_lt hT hX h1 i _ x)
      · let u : Circle := ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩
        refine ⟨u, rfl, hg.injective ?_⟩
        rw [e]
        exact (roundedHandle_coe hT hX i u (mem_bidisc.1 hq).2).symm
    · rintro ⟨u, hu, rfl⟩
      have h1 := roundedHandle_coe hT hX i u (mem_bidisc.1 hq).2
      rw [hu] at h1
      exact h1.symm
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
    · by_cases h1 : b ∈ range (makeRoom T)
      · obtain ⟨c, rfl⟩ := h1
        exact Or.inl ⟨c, rfl⟩
      · rw [mem_range_makeRoom_iff hT] at h1
        push Not at h1
        obtain ⟨i, u, y, rfl, hy⟩ := h1
        have hy0 : y.1 ≠ 0 := fun h => hb ((hT.apply_mem_attachingCircles_iff).2 h)
        have h2 := hX.handle_eq i u ‖y.1‖ (Kirby.UnknotZeroTrace.toDisc (discPoint y))
          (norm_pos_iff.2 hy0)
        rw [Kirby.UnknotZeroTrace.val_toDisc (norm_discPoint_le y), bowl_discPoint hy0] at h2
        rw [← h2]
        refine Or.inr (mem_iUnion.2 ⟨i, mem_image_roundedHandle i ?_ _⟩)
        rw [norm_mul, u.norm_coe, mul_one, Complex.norm_real, norm_norm]
        nlinarith [norm_nonneg y.1]
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_roundedHandle i (by simp) v⟩)

end FurtherNotions.RelativeHandlebody

end
