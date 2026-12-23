/-
Vector fields tangent to a link and the unit fields of its bifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Field
import Canon.Lemmas.InstantonFloer.Admissible.SingularFields
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Vector fields tangent to a link

A vector field of a three-manifold without zeros that is tangent to a link can be moved, keeping its
values on the link and without zeros on the way, to one that near the link is tangent to the levels
of two functions cutting out the link.  Such a field lifts to the charts of the bifold and can be
scaled there to length one.  Conversely the charts carry every unit field of the bifold to a field
tangent to the link.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_levelField`: the field tangent to the levels.
* `GaugeAnalysis.TwistedLinkAtlas.exists_bifold_unitField`: the unit fields are the fields tangent to
  the link, up to homotopy and positive factors.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel Bundle
open InstantonFloer.Admissible (UnitField)
open FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Set Y} {f g : Y → ℝ}
  {X W V : (y : Y) → TangentSpace (𝓡 3) y}

/-- A segment that avoids zero does so nearby. -/
theorem eventually_segment_ne_zero {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : T → E} {y : T} (hu : ContinuousAt u y) (hv : ContinuousAt v y)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u y + s • v y ≠ 0) :
    ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u z + s • v z ≠ 0 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have h1 : ContinuousAt (fun z : T × ℝ => (1 - z.2) • u z.1 + z.2 • v z.1) (y, s) :=
    ((continuousAt_const.sub continuousAt_snd).smul (hu.comp continuousAt_fst)).add
      (continuousAt_snd.smul (hv.comp continuousAt_fst))
  exact h1.eventually_ne (h s hs)

/-- The points at which the segment between two continuous fields avoids zero form an open set. -/
theorem isOpen_setOf_segment
    (hX : Continuous fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y))
    (hW : Continuous fun y => (⟨y, W y⟩ : TangentBundle (𝓡 3) Y)) :
    IsOpen {y | ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • X y + s • W y ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  let e := trivializationAt (Coord 3) (TangentSpace (𝓡 3) : Y → Type _) y
  have hb : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have key {z} (hz : z ∈ e.baseSet) (s : ℝ) :
      (1 - s) • (e ⟨z, X z⟩).2 + s • (e ⟨z, W z⟩).2 =
        e.continuousLinearEquivAt ℝ z hz ((1 - s) • X z + s • W z) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ z hz, e.apply_eq_prod_continuousLinearEquivAt ℝ z
      hz, map_add, map_smul, map_smul]
  have hc {F : Y → TangentBundle (𝓡 3) Y} (hF : Continuous F) (h : (F y).1 = y) :
      ContinuousAt (fun z => (e (F z)).2) y :=
    continuous_snd.continuousAt.comp
      ((e.continuousAt (e.mem_source.2 (h.symm ▸ hb : (F y).1 ∈ e.baseSet))).comp hF.continuousAt)
  filter_upwards [eventually_segment_ne_zero (hc hX rfl) (hc hW rfl) fun s hs h =>
      hy s hs ((map_eq_zero_iff _ (e.continuousLinearEquivAt ℝ y hb).injective).1
        ((key hb s).symm.trans h)),
    e.open_baseSet.mem_nhds hb] with z hz hzb s hs h0
  exact hz s hs ((key hzb s).trans ((congrArg _ h0).trans (map_zero _)))

/-- The part of a field along the first coordinate of a box. -/
def axisPart (b : LinkBox o K f g) (X : (y : Y) → TangentSpace (𝓡 3) y) (y : Y) :
    TangentSpace (𝓡 3) y :=
  (mfderiv (𝓡 3) (𝓡 3) b.φ.symm (b.φ y) (pt (fieldCoord b.φ X (b.φ y) 0) 0 0) : Coord 3)

theorem contMDiffOn_axisPart (b : LinkBox o K f g)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y)) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, axisPart b X y⟩ : TangentBundle (𝓡 3) Y)) b.φ.source := by
  have h1 := b.isPos.smooth_symm.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    b.φ.open_target.uniqueMDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun r => pt (fieldCoord b.φ X r 0) 0 0) b.φ.target := by
    refine contDiffOn_euclidean.2 fun k => ?_
    fin_cases k
    exacts [contDiffOn_euclidean.1 (contDiffOn_fieldCoord b.isPos hX) 0, contDiffOn_const,
      contDiffOn_const]
  have h3 : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun r => (⟨r, pt (fieldCoord b.φ X r 0) 0 0⟩ : TangentBundle (𝓡 3) (Coord 3)))
      b.φ.target := fun r hr => contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (h2 r hr)
  refine ((h1.comp h3 fun r hr => hr).comp b.isPos.smooth fun y hy => b.φ.map_source hy).congr
    fun y hy => ?_
  rw [Function.comp_apply, Function.comp_apply, tangentMapWithin,
    mfderivWithin_of_isOpen b.φ.open_target (b.φ.map_source hy)]
  exact congrArg (fun q => (⟨q, axisPart b X y⟩ : TangentBundle (𝓡 3) Y)) (b.φ.left_inv hy).symm

/-- The last two components of a field in a box are its derivatives of the two functions. -/
theorem fieldCoord_eq_mfderiv (b : LinkBox o K f g) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {y : Y} (hy : y ∈ b.φ.source) :
    fieldCoord b.φ X (b.φ y) 1 = (mfderiv (𝓡 3) 𝓘(ℝ) f y (X y) : ℝ) ∧
      fieldCoord b.φ X (b.φ y) 2 = (mfderiv (𝓡 3) 𝓘(ℝ) g y (X y) : ℝ) := by
  have hr := b.φ.map_source hy
  have h {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) {k : Fin 3}
      (hk : ∀ y ∈ b.φ.source, b.φ y k = F y) :
      fieldCoord b.φ X (b.φ y) k = (mfderiv (𝓡 3) 𝓘(ℝ) F y (X y) : ℝ) :=
    ((mfderiv_coord b.isPos hF hk hr _).symm.trans (congrArg _ (mfderiv_symm_fieldCoord b.isPos
      hr))).trans (congrArg (fun q => (mfderiv (𝓡 3) 𝓘(ℝ) F q (X q) : ℝ)) (b.φ.left_inv hy))
  exact ⟨h hf fun y hy => (b.coord y hy).1, h hg fun y hy => (b.coord y hy).2⟩

/-- The part of a field along the first coordinate is tangent to the levels of the functions. -/
theorem mfderiv_axisPart (b : LinkBox o K f g) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {y : Y} (hy : y ∈ b.φ.source) :
    mfderiv (𝓡 3) 𝓘(ℝ) f y (axisPart b X y) = 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ) g y (axisPart b X y) = 0 := by
  have hr := b.φ.map_source hy
  have h {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F) {k : Fin 3}
      (hk : ∀ y ∈ b.φ.source, b.φ y k = F y) :
      (mfderiv (𝓡 3) 𝓘(ℝ) F y (axisPart b X y) : ℝ) = pt (fieldCoord b.φ X (b.φ y) 0) 0 0 k :=
    (congrArg (fun q => (mfderiv (𝓡 3) 𝓘(ℝ) F q : Coord 3 →L[ℝ] ℝ) (axisPart b X y))
      (b.φ.left_inv hy)).symm.trans (mfderiv_coord b.isPos hF hk hr _)
  exact ⟨h hf fun y hy => (b.coord y hy).1, h hg fun y hy => (b.coord y hy).2⟩

/-- A vector tangent to the levels is its part along the first coordinate. -/
theorem axisPart_eq (b : LinkBox o K f g) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {y : Y} (hy : y ∈ b.φ.source)
    (h : mfderiv (𝓡 3) 𝓘(ℝ) f y (X y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (X y) = 0) :
    axisPart b X y = X y := by
  have h1 := fieldCoord_eq_mfderiv (X := X) b hf hg hy
  have h2 : pt (fieldCoord b.φ X (b.φ y) 0) 0 0 = fieldCoord b.φ X (b.φ y) := by
    ext k
    fin_cases k
    exacts [rfl, (h1.1.trans h.1).symm, (h1.2.trans h.2).symm]
  exact (congrArg _ h2).trans ((mfderiv_symm_fieldCoord b.isPos (b.φ.map_source hy)).trans
    (congrArg (fun q => (X q : Coord 3)) (b.φ.left_inv hy)))

/-- **A field tangent to the levels.**  A field tangent to a link is on the link equal to a field
which near the link is tangent to the levels of the two functions that cut out the link. -/
theorem exists_levelField [T2Space Y] [CompactSpace Y] (hK : IsClosed K)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p ∈ K, ∃ b : LinkBox o K f g, p ∈ b.φ.source)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y))
    (ht : ∀ p ∈ K, mfderiv (𝓡 3) 𝓘(ℝ) f p (X p) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g p (X p) = 0) :
    ∃ W : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ p ∈ K, W p = X p) ∧ ∀ p ∈ K, ∀ᶠ y in 𝓝 p,
        mfderiv (𝓡 3) 𝓘(ℝ) f y (W y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (W y) = 0 := by
  obtain ⟨N, hN, hKN, hNG⟩ := normal_exists_closure_subset hK
    (isOpen_iUnion fun b : LinkBox o K f g => b.φ.open_source)
    fun p hp => mem_iUnion.2 (hcov p hp)
  let t (y : Y) : Set (TangentSpace (𝓡 3) y) := {v | (y ∈ closure N →
    mfderiv (𝓡 3) 𝓘(ℝ) f y v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y v = 0) ∧ (y ∈ K → v = X y)}
  obtain ⟨W, hW⟩ : ∃ W : Cₛ^∞⟮𝓡 3; Coord 3, (TangentSpace (𝓡 3) : Y → Type _)⟯, ∀ y, W y ∈ t y := by
    refine exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤) _ t
      (fun y v hv w hw a b _ _ hab => ⟨fun hy => ?_, fun hy => ?_⟩) fun p => ?_
    · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, (hv.1 hy).1, (hv.1 hy).2,
        (hw.1 hy).1, (hw.1 hy).2]
      simp
    · rw [hv.2 hy, hw.2 hy, ← add_smul, hab, one_smul]
    · by_cases hp : p ∈ closure N
      · obtain ⟨b, hb⟩ := mem_iUnion.1 (hNG hp)
        exact ⟨b.φ.source, b.φ.open_source.mem_nhds hb, axisPart b X, contMDiffOn_axisPart b hX,
          fun y hy => ⟨fun _ => mfderiv_axisPart b hf hg hy,
            fun hyK => axisPart_eq b hf hg hy (ht y hyK)⟩⟩
      · exact ⟨(closure N)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hp, fun _ => 0,
          (contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : Y → Type _)).contMDiffOn,
          fun y hy => ⟨fun h => absurd h hy, fun h => absurd (subset_closure (hKN h)) hy⟩⟩
  exact ⟨W, W.contMDiff, fun p hp => (hW p).2 hp, fun p hp =>
    eventually_of_mem (hN.mem_nhds (hKN hp)) fun y hy => (hW y).1 (subset_closure hy)⟩

/-- **Moving a field near a closed set.**  A field without zeros can be replaced by one that near a
closed set is a given field with the same values there; on the way no zeros appear. -/
theorem exists_field_segment [T2Space Y] [CompactSpace Y] (hK : IsClosed K)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y))
    (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, W y⟩ : TangentBundle (𝓡 3) Y))
    (h0 : ∀ y, X y ≠ 0) (hXW : ∀ p ∈ K, W p = X p) :
    ∃ V : (y : Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (1 - s) • X y + s • V y ≠ 0) ∧
        ∀ p ∈ K, ∀ᶠ y in 𝓝 p, V y = W y := by
  have hO := isOpen_setOf_segment hX.continuous hW.continuous
  set O : Set Y := {y | ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • X y + s • W y ≠ 0}
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hK (disjoint_compl_left_iff.2 fun p hp s _ h => h0 p (by
      rwa [hXW p hp, ← add_smul, sub_add_cancel, one_smul] at h))
  refine ⟨fun y => (1 - ρ y) • X y + ρ y • W y, ?_, fun s hs y => ?_, fun p hp => ?_⟩
  · exact ((contMDiff_const.sub ρ.contMDiff).smul_section hX).add_section
      (ρ.contMDiff.smul_section hW)
  · have e : (1 - s) • X y + s • ((1 - ρ y) • X y + ρ y • W y) =
        (1 - s * ρ y) • X y + (s * ρ y) • W y := by module
    rw [e]
    by_cases hy : y ∈ O
    · exact hy _ ⟨mul_nonneg hs.1 (hρ y).1, mul_le_one₀ hs.2 (hρ y).1 (hρ y).2⟩
    · simpa [hρ0.self_of_nhdsSet y hy] using h0 y
  · filter_upwards [hρ1.filter_mono (nhds_le_nhdsSet hp)] with y hy
    simp [hy]

/-- The derivative of the chart of a box, through its coordinates. -/
theorem mfderiv_boxChart_apply (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3}
    (hx : x ∈ boxDomain i) (v : Coord 3) :
    (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x v : Coord 3) =
      mfderiv (𝓡 3) (𝓡 3) (boxCoord i).symm (boxMap i x) (fderiv ℝ (boxMap i) x v) := by
  rw [show boxChart i = (boxCoord i).symm ∘ boxMap i from rfl, mfderiv_comp x
    (((isPos_boxCoord i).smooth_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((boxCoord i).open_target.mem_nhds (boxMap_mem i hx)))
    ((contDiff_boxMap i).differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- On the axis the squaring map keeps the vectors along the axis. -/
theorem fderiv_sq_apply_of_axis (x : Coord 3) {v : Coord 3} (h : v 1 = 0 ∧ v 2 = 0) :
    fderiv ℝ WebAtlas.sq x v = v := by
  rw [fderiv_sq_apply, h.1, h.2]
  ext k
  fin_cases k
  · rfl
  · simp [h.1]
  · simp [h.2]

/-- The charts carry the components of a field tangent to the levels to the field, also at the
singular points. -/
theorem mfderiv_boxChart_boxField_of_level (i : LinkBox o K f g ⊕ FreeBox o K)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hV : ∀ p ∈ K, mfderiv (𝓡 3) 𝓘(ℝ) f p (V p) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g p (V p) = 0)
    {x : Coord 3} (hx : x ∈ boxDomain i) :
    mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (boxField V i x) = V (boxChart i x) := by
  by_cases hfree : IsFree (boxAxes i) x
  · exact mfderiv_boxChart_boxField i hx hfree
  cases i with
  | inr b => exact absurd (WebAtlas.isFree_iff.2 fun k hk => by simp [boxAxes] at hk) hfree
  | inl b =>
    have ht : WebAtlas.sq x ∈ b.φ.target := boxMap_mem (.inl b) hx
    have hp : b.φ.symm (WebAtlas.sq x) ∈ K := (boxChart_mem_iff (.inl b) hx).2 hfree
    have h1 := fieldCoord_eq_mfderiv (X := V) b hf hg (b.φ.map_target ht)
    rw [b.φ.right_inv ht, (hV _ hp).1, (hV _ hp).2] at h1
    rw [boxField, if_neg hfree]
    exact (mfderiv_boxChart_apply _ hx _).trans ((congrArg _ (fderiv_sq_apply_of_axis x h1)).trans
      (mfderiv_symm_fieldCoord (V := V) b.isPos ht))

section Converse

variable {hcov : ∀ p, ∃ i : LinkBox o K f g ⊕ FreeBox o K, ∃ x ∈ boxDomain i, boxChart i x = p}
  {m : BifoldMetric (linkAtlas hcov)} (ξ : UnitField m)

/-- At a singular point of a box a unit field has the direction of the singular line. -/
theorem toFun_eq_of_not_isFree {b : LinkBox o K f g} {x : Coord 3} (hx : x ∈ boxDomain (.inl b))
    (h : ¬ IsFree (boxAxes (.inl b)) x) :
    (x 1 = 0 ∧ x 2 = 0) ∧ ξ.toFun (.inl b) x 1 = 0 ∧ ξ.toFun (.inl b) x 2 = 0 := by
  have h0 : x 1 = 0 ∧ x 2 = 0 := by_contra fun h1 => h ((isFree_axes_iff x).2 h1)
  let s : Fin 3 → ℤˣ := ![1, -1, -1]
  have hs : s ∈ signGroup ((linkAtlas hcov).axes (.inl b)) :=
    ⟨fun k hk => by fin_cases k <;> simp_all [linkAtlas, boxAxes, s], by decide⟩
  have hsx : signAct s x = x := by
    ext k
    fin_cases k <;> simp [signAct, s, h0.1, h0.2]
  exact ⟨h0, Supplements.toFun_eq_zero ξ hs hx hsx rfl,
    Supplements.toFun_eq_zero ξ hs hx hsx rfl⟩

/-- The charts carry a unit field to one vector at each point of the manifold. -/
theorem mfderiv_boxChart_toFun_eq {i j : LinkBox o K f g ⊕ FreeBox o K} {x y : Coord 3}
    (hx : x ∈ boxDomain i) (hy : y ∈ boxDomain j) (h : boxChart i x = boxChart j y) :
    (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (ξ.toFun i x) : Coord 3) =
      mfderiv (𝓡 3) (𝓡 3) (boxChart j) y (ξ.toFun j y) := by
  obtain ⟨U, ψ, hU, hxU, hUi, rfl, hψ⟩ := (linkAtlas hcov).exists_lift i j x hx y hy h
  rw [← ξ.fderiv_lift i j U ψ ⟨hU, hUi, hψ⟩ x hxU]
  have e : boxChart j ∘ ψ =ᶠ[𝓝 x] boxChart i := eventually_of_mem (hU.mem_nhds hxU) hψ.2.2
  have hd {i : LinkBox o K f g ⊕ FreeBox o K} {x : Coord 3} (hx : x ∈ boxDomain i) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (boxChart i) x :=
    ((contMDiffOn_boxChart i).mdifferentiableOn (by simp)).mdifferentiableAt
      ((isOpen_boxDomain i).mem_nhds hx)
  refine (DFunLike.congr_fun e.mfderiv_eq (ξ.toFun i x)).symm.trans ?_
  rw [mfderiv_comp x (hd (hψ.1 hxU)) ((hψ.2.1.contDiffAt (hU.mem_nhds hxU)).differentiableAt
    (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- The vectors to which the charts carry a unit field are not zero. -/
theorem mfderiv_boxChart_toFun_ne_zero (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3}
    (hx : x ∈ boxDomain i) :
    (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (ξ.toFun i x) : Coord 3) ≠ 0 := by
  have h0 : ξ.toFun i x ≠ 0 := fun h => by simpa [h] using ξ.unit i x hx
  by_cases hfree : IsFree (boxAxes i) x
  · exact (map_ne_zero_iff _ (bijective_mfderiv_boxChart i hx hfree).1).2 h0
  cases i with
  | inr b => exact absurd (WebAtlas.isFree_iff.2 fun k hk => by simp [boxAxes] at hk) hfree
  | inl b =>
    rw [mfderiv_boxChart_apply _ hx, show boxMap (.inl b : LinkBox o K f g ⊕ FreeBox o K) =
      WebAtlas.sq from rfl, fderiv_sq_apply_of_axis x (toFun_eq_of_not_isFree ξ hx hfree).2]
    exact (map_ne_zero_iff _ (bijective_mfderiv_symm b.isPos.smooth b.isPos.smooth_symm
      (boxMap_mem (.inl b) hx)).1).2 h0

/-- On the link these vectors are tangent to the link. -/
theorem mfderiv_mfderiv_boxChart_toFun {F : Y → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F)
    (h0 : ∀ q ∈ K, F q = 0) (i : LinkBox o K f g ⊕ FreeBox o K) {x : Coord 3}
    (hx : x ∈ boxDomain i) (hp : boxChart i x ∈ K) :
    mfderiv (𝓡 3) 𝓘(ℝ) F (boxChart i x)
      (mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (ξ.toFun i x)) = 0 := by
  cases i with
  | inr b => exact absurd hp (b.notMem x hx)
  | inl b =>
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K)) x :=
      ((contMDiffOn_boxChart _).mdifferentiableOn (by simp)).mdifferentiableAt
        ((isOpen_boxDomain _).mem_nhds hx)
    have hc := mfderiv_comp x (hF.mdifferentiableAt (by simp)) hd
    obtain ⟨hx0, hξ⟩ := toFun_eq_of_not_isFree ξ hx ((boxChart_mem_iff (.inl b) hx).1 hp)
    set v := ξ.toFun (.inl b) x
    have hG : DifferentiableAt ℝ (F ∘ boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K)) x :=
      ((hF.mdifferentiableAt (by simp)).comp x hd).differentiableAt
    have hl : ∀ᶠ t in 𝓝 (0 : ℝ),
        (F ∘ boxChart (.inl b : LinkBox o K f g ⊕ FreeBox o K)) (x + t • v) = 0 := by
      have h1 : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
      filter_upwards [h1.eventually ((isOpen_boxDomain (.inl b)).mem_nhds (by simpa using hx))]
        with t ht
      refine h0 _ ((boxChart_mem_iff (.inl b) ht).2 fun h => (isFree_axes_iff _).1 h ?_)
      simp [hx0.1, hx0.2, hξ.1, hξ.2]
    exact (DFunLike.congr_fun (hc.symm.trans mfderiv_eq_fderiv) v).trans
      (hG.lineDeriv_eq_fderiv.symm.trans ((EventuallyEq.deriv_eq hl).trans (deriv_const _ _)))

/-- **A unit field comes from a field tangent to the link**: its components in the boxes are those
of a continuous vector field of the manifold that has no zeros and is tangent to the link along it.
-/
theorem exists_field_of_unitField :
    ∃ V : (y : Y) → TangentSpace (𝓡 3) y,
      Continuous (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) ∧ (∀ y, V y ≠ 0) ∧
      (∀ F : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F → (∀ q ∈ K, F q = 0) →
        ∀ p ∈ K, mfderiv (𝓡 3) 𝓘(ℝ) F p (V p) = 0) ∧
      ∀ i, ∀ x ∈ boxDomain i,
        mfderiv (𝓡 3) (𝓡 3) (boxChart i) x (ξ.toFun i x) = V (boxChart i x) := by
  have hcov' := hcov
  choose i x hx he using hcov'
  let V (p : Y) : TangentSpace (𝓡 3) p :=
    (mfderiv (𝓡 3) (𝓡 3) (boxChart (i p)) (x p) (ξ.toFun (i p) (x p)) : Coord 3)
  have hV {j y} (hy : y ∈ boxDomain j) :
      mfderiv (𝓡 3) (𝓡 3) (boxChart j) y (ξ.toFun j y) = V (boxChart j y) :=
    mfderiv_boxChart_toFun_eq ξ hy (hx _) (he _).symm
  refine ⟨V, continuous_iff_continuousAt.2 fun p => ?_, fun p => ?_, fun F hF h0 p hp => ?_,
    fun j y hy => hV hy⟩
  · rw [← he p]
    have hle : 𝓝 (boxChart (i p) (x p)) ≤ map (boxChart (i p)) (𝓝 (x p)) := fun s hs => by
      obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1
        (inter_mem hs ((isOpen_boxDomain (i p)).mem_nhds (hx p)))
      exact mem_of_superset (((linkAtlas hcov).isOpen_image (i p) U hUo
        (hU.trans inter_subset_right)).mem_nhds (mem_image_of_mem _ hxU))
          (image_subset_iff.2 fun q hq => (hU hq).1)
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) hle
    have h1 := (contMDiffOn_boxChart (i p)).continuousOn_tangentMapWithin (by simp)
      (isOpen_boxDomain (i p)).uniqueMDiffOn
    have h2 : ContinuousOn (fun q => (⟨q, ξ.toFun (i p) q⟩ : TangentBundle (𝓡 3) (Coord 3)))
        (boxDomain (i p)) := ContMDiffOn.continuousOn (I := 𝓡 3) (I' := (𝓡 3).tangent) (n := ∞)
      fun q hq => contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (ξ.contDiffOn_toFun _ q hq)
    refine ((h1.comp h2 fun q hq => hq).continuousAt
      ((isOpen_boxDomain (i p)).mem_nhds (hx p))).congr ?_
    filter_upwards [(isOpen_boxDomain (i p)).mem_nhds (hx p)] with q hq
    rw [Function.comp_apply, Function.comp_apply, tangentMapWithin,
      mfderivWithin_of_isOpen (isOpen_boxDomain (i p)) hq, hV hq]
  · exact mfderiv_boxChart_toFun_ne_zero ξ (i p) (hx p)
  · have h := mfderiv_mfderiv_boxChart_toFun ξ hF h0 (i p) (hx p) ((he p).symm ▸ hp)
    rwa [hV (hx p), he p] at h

end Converse

/-- **Unit fields are the fields tangent to the link.**  Every link `K` in a compact oriented
three-manifold has a bifold atlas on which the unit fields of every metric are, up to homotopy and
positive factors, the vector fields of the manifold that have no zeros and are tangent to `K` along
`K`.  Here a field is tangent to `K` if it kills the functions that vanish on `K`.

* The charts carry every unit field to a continuous field of this kind.
* Every smooth field `X` of this kind is joined to another one, `V`, by a segment of fields without
  zeros that agree with `X` on `K`, and the charts carry some unit field to a positive multiple of
  `V`. -/
theorem exists_bifold_unitField [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hK : InstantonFloer.IsSmoothLink K) :
    ∃ A : BifoldAtlas 3 (𝓡 3) Y K, IsPositiveAtlas o A ∧ A.IsOriented ∧
      (∀ i, Convex ℝ (A.domain i)) ∧ Nonempty (BifoldMetric A) ∧ ∀ m : BifoldMetric A,
      (∀ ξ : UnitField m, ∃ V : (y : Y) → TangentSpace (𝓡 3) y,
        Continuous (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) ∧ (∀ y, V y ≠ 0) ∧
        (∀ F : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F → (∀ q ∈ K, F q = 0) →
          ∀ p ∈ K, mfderiv (𝓡 3) 𝓘(ℝ) F p (V p) = 0) ∧
        ∀ i, ∀ x ∈ A.domain i,
          mfderiv (𝓡 3) (𝓡 3) (A.chart i) x (ξ.toFun i x) = V (A.chart i x)) ∧
      ∀ X : (y : Y) → TangentSpace (𝓡 3) y,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y)) →
        (∀ y, X y ≠ 0) →
        (∀ F : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F → (∀ q ∈ K, F q = 0) →
          ∀ p ∈ K, mfderiv (𝓡 3) 𝓘(ℝ) F p (X p) = 0) →
        ∃ (ξ : UnitField m) (V : (y : Y) → TangentSpace (𝓡 3) y),
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) Y)) ∧
          (∀ p ∈ K, V p = X p) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (1 - s) • X y + s • V y ≠ 0) ∧
          ∀ i, ∀ x ∈ A.domain i, ∃ c > (0 : ℝ),
            mfderiv (𝓡 3) (𝓡 3) (A.chart i) x (ξ.toFun i x) = c • V (A.chart i x) := by
  obtain ⟨f, g, hf, hg, hcov⟩ := exists_boxCover o hK
  have hKc : IsClosed K := by
    obtain ⟨n, c, hc, -, hU⟩ := hK
    exact hU ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc i).isEmbedding.continuous).isClosed
  have hbox : ∀ p ∈ K, ∃ b : LinkBox o K f g, p ∈ b.φ.source := fun p hp => by
    obtain ⟨b | b, x, hx, rfl⟩ := hcov p
    · exact ⟨b, b.φ.map_target (boxMap_mem (.inl b) hx)⟩
    · exact absurd hp (b.notMem x hx)
  have hzero : ∀ p ∈ K, f p = 0 ∧ g p = 0 := fun p hp => by
    obtain ⟨b, hb⟩ := hbox p hp
    rw [← (b.coord p hb).1, ← (b.coord p hb).2]
    exact (b.mem_iff p hb).1 hp
  refine ⟨linkAtlas hcov, isPositive_linkAtlas hcov,
    isOriented_of_isPositiveAtlas (isPositive_linkAtlas hcov), fun i => convex_boxDomain i,
    nonempty_metric_linkAtlas hcov, fun m => ⟨exists_field_of_unitField, fun X hX h0 ht => ?_⟩⟩
  obtain ⟨W, hW, hWX, hWl⟩ := exists_levelField hKc hf hg hbox hX fun p hp =>
    ⟨ht f hf (fun q hq => (hzero q hq).1) p hp, ht g hg (fun q hq => (hzero q hq).2) p hp⟩
  obtain ⟨V, hV, hseg, hVW⟩ := exists_field_segment hKc hX hW h0 hWX
  have hl : ∀ p ∈ K, ∀ᶠ y in 𝓝 p,
      mfderiv (𝓡 3) 𝓘(ℝ) f y (V y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (V y) = 0 := fun p hp => by
    filter_upwards [hVW p hp, hWl p hp] with y h1 h2
    rwa [h1]
  have hV0 : ∀ y, V y ≠ 0 := fun y h => hseg 1 (right_mem_Icc.2 zero_le_one) y (by simp [h])
  let η := normalisedField m (boxField V) (fun i => contDiffOn_boxField i hf hg hV hl)
    (fun i _ hx => boxField_ne_zero i hV0 hx)
    fun _ _ _ _ h _ hr => fderiv_lift_boxField hf hg hV hl hcov h hr
  refine ⟨Supplements.unitFieldEquiv.symm η, V, hV,
    fun p hp => (hVW p hp).self_of_nhds.trans (hWX p hp), hseg, fun i x hx =>
      ⟨_, inv_pos.2 (Real.sqrt_pos.2 (sum_gram_pos m hx (boxField_ne_zero i hV0 hx))), ?_⟩⟩
  refine (map_smul _ _ _).trans (congrArg _ ?_)
  exact mfderiv_boxChart_boxField_of_level i hf hg (fun p hp => (hl p hp).self_of_nhds) hx

end GaugeAnalysis.TwistedLinkAtlas

end
