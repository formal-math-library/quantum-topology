import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Lemmas.Manifold.HalfPlaneAtlas
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The closed strip as a surface, and framed curves over it

The closed strip `ℝ × [0, 1]` is a smooth surface with two boundary lines.  Its thickening is the
part `{(p, r) | p₁ ∈ [0, 1]}` of the space `ℝ² × ℝ`, so curves in it, and vector fields along
them, can be described by their coordinates in space.  This file gives the surface, the
translation of points and vectors, and the velocities of curves.

## Main definitions and results

* `Published.Links.BoxTangle.Strip`: the strip, with its atlas.
* `Published.Links.BoxTangle.Strip.isBoundaryPoint_iff`: its boundary.
* `Published.Links.BoxTangle.Strip.framedPoint`: the framed point with given coordinates.
* `Published.Links.BoxTangle.Strip.contMDiffOn_framedPoint`: smooth framed curves.
* `Published.Links.BoxTangle.Strip.derivWithin_incl`: the velocity of a curve, read in space.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Published.Links.BoxTangle

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [CompleteSpace E] [CompleteSpace E']
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {s : Set X}

/-- **Lifts of tangent vectors through a map with bijective differentials.**  If the tangent
vectors `F` are the images of the tangent vectors `G` under the differential of `f`, and `F` and
the base points of `G` depend smoothly on a parameter, then so does `G`. -/
theorem contMDiffOn_of_tangentMap {f : M → N} (hf : ContMDiff I J ∞ f)
    (hd : ∀ y, Function.Bijective (mfderiv I J f y)) {G : X → TangentBundle I M}
    {F : X → TangentBundle J N} (hGF : ∀ x ∈ s, tangentMap I J f (G x) = F x)
    (hG : ContMDiffOn K I ∞ (fun x => (G x).proj) s) (hF : ContMDiffOn K J.tangent ∞ F s) :
    ContMDiffOn K I.tangent ∞ G s := by
  intro x₀ hx₀
  have hG := hG x₀ hx₀
  have hF := hF x₀ hx₀
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hG, ?_⟩
  set y₀ := (G x₀).proj with hy₀
  set e := trivializationAt E (TangentSpace I : M → Type _) y₀ with he
  set e' := trivializationAt E' (TangentSpace J : N → Type _) (f y₀) with he'
  -- the differential in the two trivialisations
  set A : M → E →L[ℝ] E' := inTangentCoordinates I J id f (mfderiv I J f) y₀ with hA
  have hAc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ A y₀ :=
    (hf.contMDiffAt).mfderiv_const (m := ∞) (by simp)
  have hey : ∀ᶠ x in 𝓝[s] x₀, (G x).proj ∈ e.baseSet ∧ f (G x).proj ∈ e'.baseSet := by
    refine hG.continuousWithinAt.eventually_mem (s := e.baseSet ∩ f ⁻¹' e'.baseSet)
      (Filter.inter_mem
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' y₀)) ?_)
    exact hf.continuous.continuousAt.preimage_mem_nhds
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))
  have hy₀e : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  have hy₀e' : f y₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y₀)
  have hinv : (A y₀).IsInvertible := by
    have hB : Function.Bijective (A y₀) := by
      rw [show A y₀ = ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J) y₀
        y₀ (f y₀) (f y₀) (mfderiv I J f y₀) from rfl,
        ContinuousLinearMap.inCoordinates_eq hy₀e hy₀e']
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
      exact (ContinuousLinearEquiv.bijective _).comp
        ((hd y₀).comp (ContinuousLinearEquiv.bijective _))
    exact ⟨ContinuousLinearEquiv.ofBijective (A y₀) (LinearMap.ker_eq_bot.2 hB.1)
      (LinearMap.range_eq_top.2 hB.2), rfl⟩
  have hev : ∀ᶠ M' in 𝓝 (A y₀), M'.IsInvertible := by
    obtain ⟨B, hB⟩ := hinv
    rw [← hB]
    exact Filter.mem_of_superset (ContinuousLinearEquiv.isOpen.mem_nhds ⟨B, rfl⟩)
      (by rintro _ ⟨B', rfl⟩; exact ⟨B', rfl⟩)
  have hAi : ∀ᶠ x in 𝓝[s] x₀, (A (G x).proj).IsInvertible :=
    ((hAc.continuousAt.comp_continuousWithinAt hG.continuousWithinAt).eventually hev)
  have hFc : ContMDiffWithinAt K 𝓘(ℝ, E') ∞ (fun x => (e' (F x)).2) s x₀ := by
    have h := (Bundle.contMDiffWithinAt_totalSpace.1 hF).2
    rwa [← hGF x₀ hx₀] at h
  have hAG : ContMDiffWithinAt K 𝓘(ℝ, E →L[ℝ] E') ∞ (fun x => A (G x).proj) s x₀ :=
    ContMDiffAt.comp_contMDiffWithinAt x₀ (g := A) (f := fun x => (G x).proj) hAc hG
  have hsol : ContMDiffWithinAt K 𝓘(ℝ, E) ∞ (fun x => (A (G x).proj).inverse (e' (F x)).2) s x₀ :=
    (ContMDiffAt.comp_contMDiffWithinAt x₀ (f := fun x => A (G x).proj)
      (g := ContinuousLinearMap.inverse) (hinv.contDiffAt_map_inverse (n := ∞)).contMDiffAt
      hAG).clm_apply hFc
  have key : ∀ x, (G x).proj ∈ e.baseSet → f (G x).proj ∈ e'.baseSet →
      (A (G x).proj).IsInvertible → x ∈ s →
      (e (G x)).2 = (A (G x).proj).inverse (e' (F x)).2 := by
    rintro x hx hx' ⟨B, hB⟩ hxs
    have key : A (G x).proj (e (G x)).2 = (e' (F x)).2 := by
      rw [← hGF x hxs, ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx (G x).2]
      show (e'.continuousLinearMapAt ℝ (f (G x).proj)) (mfderiv I J f (G x).proj
        ((e.symmL ℝ (G x).proj) (e.continuousLinearMapAt ℝ _ (G x).2))) = _
      rw [e.symmL_continuousLinearMapAt hx,
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e' hx']
      rfl
    rw [← key, ← hB, ContinuousLinearMap.inverse_equiv]
    simp
  refine hsol.congr_of_eventuallyEq ?_ (key x₀ hy₀e hy₀e' hinv hx₀)
  filter_upwards [hey, hAi, self_mem_nhdsWithin] with x ⟨hx, hx'⟩ hxi hxs
  exact key x hx hx' hxi hxs

end Lift

/-! ### The strip -/

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed strip `ℝ × [0, 1]`, as a subset of the plane. -/
def stripSet : Set Plane := {p | p 1 ∈ Icc (0 : ℝ) 1}

/-- The coordinates of the plane in which the lower edge (`false`) or the upper edge (`true`) of
the strip is the line of the points with first coordinate zero. -/
def edgeCoord (b : Bool) : Plane ≃ₜ Plane where
  toFun p := !₂[bif b then 1 - p 1 else p 1, p 0]
  invFun q := !₂[q 1, bif b then 1 - q 0 else q 0]
  left_inv p := by ext i; fin_cases i <;> cases b <;> simp
  right_inv p := by ext i; fin_cases i <;> cases b <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> cases b <;> simp <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> cases b <;> simp <;> fun_prop

/-- The coordinates at an edge are smooth. -/
theorem contDiff_edgeCoord (b : Bool) : ContDiff ℝ ∞ (edgeCoord b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> cases b <;> simp [edgeCoord] <;> fun_prop

/-- The inverse of the coordinates at an edge is smooth. -/
theorem contDiff_edgeCoord_symm (b : Bool) : ContDiff ℝ ∞ (edgeCoord b).symm := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> cases b <;> simp [edgeCoord] <;> fun_prop

/-- The linear part of the inverse of `edgeCoord b`. -/
def edgeLin (b : Bool) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := !₂[v 1, bif b then - v 0 else v 0]
      invFun v := !₂[bif b then - v 1 else v 1, v 0]
      left_inv v := by ext i; fin_cases i <;> cases b <;> simp
      right_inv v := by ext i; fin_cases i <;> cases b <;> simp
      map_add' u v := by ext i; fin_cases i <;> cases b <;> simp [add_comm]
      map_smul' c v := by ext i; fin_cases i <;> cases b <;> simp }

/-- The differential of the inverse of the coordinates at an edge. -/
theorem hasFDerivAt_edgeCoord_symm (b : Bool) (q : Plane) :
    HasFDerivAt (edgeCoord b).symm (edgeLin b : Plane →L[ℝ] Plane) q := by
  have h : ⇑(edgeCoord b).symm = fun q => edgeLin b q + !₂[0, bif b then 1 else 0] := by
    funext q
    ext i
    fin_cases i <;> cases b <;> simp [edgeCoord, edgeLin, sub_eq_neg_add]
  rw [h]
  exact (edgeLin b).hasFDerivAt.add_const _

/-- The strip is flattened onto the half-plane near one of its edges. -/
def stripChart (b : Bool) (p : stripSet) (hp : edgeCoord b p 0 < 1) :
    Manifold.HalfPlaneChart (.id ℝ Plane) (.id ℝ Plane) stripSet p where
  toFlat := (edgeCoord b).toOpenPartialHomeomorph.restrOpen {p | edgeCoord b p 0 < 1}
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (edgeCoord b).continuous) continuous_const)
  mem_source := by simpa using hp
  contDiffOn := (contDiff_edgeCoord b).contDiffOn
  contDiffOn_symm := (contDiff_edgeCoord_symm b).contDiffOn
  proj_incl _ := rfl
  image_eq := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hpF⟩, rfl⟩
      refine ⟨OpenPartialHomeomorph.map_source _ hp, rfl, ?_⟩
      cases b
      · exact hpF.1
      · exact sub_nonneg.2 hpF.2
    · rintro ⟨hq, -, h0⟩
      refine ⟨_, ⟨OpenPartialHomeomorph.map_target _ hq, ?_⟩, OpenPartialHomeomorph.right_inv _ hq⟩
      have h1 : edgeCoord b ((edgeCoord b).symm q) 0 < 1 := hq.2
      rw [Homeomorph.apply_symm_apply] at h1
      have h0 : 0 ≤ q 0 := h0
      cases b
      · exact ⟨h0, h1.le⟩
      · exact ⟨sub_nonneg.2 h1.le, sub_le_self 1 h0⟩

/-- The edge of the strip near which the chart at a point flattens it: the upper one for the
points of the upper edge, and the lower one for all other points. -/
def side (p : Plane) : Bool := decide (1 ≤ p 1)

/-- A point lies in the domain of the chart that is chosen there. -/
theorem edgeCoord_side_lt (p : Plane) : edgeCoord (side p) p 0 < 1 := by
  by_cases h : 1 ≤ p 1
  · have : side p = true := decide_eq_true h
    rw [this]
    show 1 - p 1 < 1
    linarith
  · have : side p = false := decide_eq_false h
    rw [this]
    exact not_le.1 h

/-- The flattening chart of the strip at a point. -/
def stripAtlas (p : stripSet) : Manifold.HalfPlaneChart (.id ℝ Plane) (.id ℝ Plane) stripSet p :=
  stripChart (side p) p (edgeCoord_side_lt p)

/-- The closed strip `ℝ × [0, 1]`, a surface with two boundary lines. -/
def Strip : Type := stripSet

instance : TopologicalSpace Strip := inferInstanceAs (TopologicalSpace stripSet)

instance : ChartedSpace (EuclideanHalfSpace 2) Strip := Manifold.halfPlaneChartedSpace stripAtlas

instance : IsManifold (𝓡∂ 2) ∞ Strip := Manifold.isManifold_halfPlaneChartedSpace stripAtlas

namespace Strip

/-- The inclusion of the strip in the plane. -/
def val (p : Strip) : Plane := Subtype.val (p := (· ∈ stripSet)) p

/-- The inclusion of the strip in the plane is injective. -/
theorem val_injective : Function.Injective val := Subtype.val_injective

/-- The points of the strip have second coordinate between zero and one. -/
theorem val_mem (p : Strip) : p.val 1 ∈ Icc (0 : ℝ) 1 := Subtype.prop (p := (· ∈ stripSet)) p

/-- The inclusion of the strip in the plane is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ val :=
  Manifold.contMDiff_val_halfPlaneChartedSpace stripAtlas

/-- The boundary of the strip consists of its lower and its upper edge. -/
theorem isBoundaryPoint_iff {p : Strip} :
    (𝓡∂ 2).IsBoundaryPoint p ↔ p.val 1 = 0 ∨ p.val 1 = 1 := by
  have h := Manifold.boundary_halfPlaneChartedSpace stripAtlas (C := {q | q 1 = 0 ∨ q 1 = 1})
    fun x => by
      have hx := x.2
      show edgeCoord (side x) x 0 = 0 ↔ x.1 1 = 0 ∨ x.1 1 = 1
      by_cases h : 1 ≤ x.1 1
      · have h1 : x.1 1 = 1 := le_antisymm hx.2 h
        rw [show side x = true from decide_eq_true h]
        show 1 - x.1 1 = 0 ↔ _
        simp [h1]
      · rw [show side x = false from decide_eq_false h]
        exact ⟨Or.inl, fun h' => h'.resolve_right fun h1 => h h1.ge⟩
  exact Set.ext_iff.1 h p

/-- The interior points of the strip have second coordinate strictly between zero and one. -/
theorem val_mem_Ioo {p : Strip} (hp : (𝓡∂ 2).IsInteriorPoint p) : p.val 1 ∈ Ioo (0 : ℝ) 1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_iff, not_or] at hp
  exact ⟨(val_mem p).1.lt_of_ne (Ne.symm hp.1), (val_mem p).2.lt_of_ne hp.2⟩

/-- The differential of the inclusion of the strip, in the coordinates of the chart at the
point. -/
theorem hasMFDerivAt_val (p : Strip) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Plane) val p (edgeLin (side p.val) : Plane →L[ℝ] Plane) := by
  refine ⟨contMDiff_val.continuous.continuousAt, ?_⟩
  have hz : ∀ z ∈ range (𝓡∂ 2), z ∈ (stripAtlas p).toFlat.target →
      writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, Plane) p val z = (edgeCoord (side p.val)).symm z :=
    fun z hz hz' => (stripAtlas p).chart_symm_model hz hz'
  have hx : extChartAt (𝓡∂ 2) p p ∈ (stripAtlas p).toFlat.target :=
    (stripAtlas p).chart.map_source (stripAtlas p).mem_chart_source
  refine (hasFDerivAt_edgeCoord_symm _ _).hasFDerivWithinAt.congr_of_eventuallyEq ?_
    (hz _ (mem_range_self _) hx)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((stripAtlas p).toFlat.open_target.mem_nhds hx)] with z h1 h2 using hz z h1 h2

/-- A map into the strip is smooth on a set when it is so as a map into the plane. -/
theorem contMDiffOn_of_val {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX} {X : Type*}
    [TopologicalSpace X] [ChartedSpace HX X] {s : Set X} {g : X → Strip}
    (hg : ContMDiffOn K 𝓘(ℝ, Plane) ∞ (fun x => (g x).val) s) : ContMDiffOn K (𝓡∂ 2) ∞ g s := by
  intro x hx
  have hc : ContinuousWithinAt g s x :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 (hg x hx).continuousWithinAt
  refine contMDiffWithinAt_iff_target.2 ⟨hc, ?_⟩
  have h1 : ContMDiffWithinAt K 𝓘(ℝ, Plane) ∞ (fun y => edgeCoord (side (g x).val) (g y).val) s x :=
    ((contDiff_edgeCoord _).contMDiff _).comp_contMDiffWithinAt x (hg x hx)
  refine h1.congr_of_eventuallyEq ?_ ((stripAtlas (g x)).chart_apply_val
    (stripAtlas (g x)).mem_chart_source)
  filter_upwards [hc ((stripAtlas (g x)).chart.open_source.mem_nhds
    (stripAtlas (g x)).mem_chart_source)] with y hy
  exact (stripAtlas (g x)).chart_apply_val hy

/-! ### The thickened strip -/

open Canon Canon.Skein

/-- Points of one edge of the strip have the same second coordinate. -/
theorem val_eq_of_sameBoundaryEdge {p q : Strip} (h : SameBoundaryEdge p q) :
    q.val 1 = p.val 1 := by
  have hp : p ∈ (𝓡∂ 2).boundary Strip := connectedComponentIn_nonempty_iff.1 ⟨q, h⟩
  have hc : Continuous fun r : Strip => r.val 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp contMDiff_val.continuous
  refine isPreconnected_connectedComponentIn.constant_of_mapsTo (T := ({0, 1} : Set ℝ))
    (Set.toFinite _).isDiscrete hc.continuousOn (fun r hr => ?_) h (mem_connectedComponentIn hp)
  have hr' : r ∈ (𝓡∂ 2).boundary Strip := connectedComponentIn_subset _ _ hr
  exact isBoundaryPoint_iff.1 hr'

/-- The inclusion of the thickened strip in space. -/
def incl (p : Strip × ℝ) : Plane × ℝ := (p.1.val, p.2)

/-- The inclusion of the thickened strip in space is smooth. -/
theorem contMDiff_incl : ContMDiff thickeningModel 𝓘(ℝ, Plane × ℝ) ∞ incl :=
  (contMDiff_val.comp contMDiff_fst).prodMk_space contMDiff_snd

/-- The tangent vectors of the thickened strip at a point, read in space. -/
def frame (p : Strip × ℝ) : (Plane × ℝ) ≃L[ℝ] Plane × ℝ :=
  (edgeLin (side p.1.val)).prodCongr (.refl ℝ ℝ)

/-- The differential of the inclusion of the thickened strip in space. -/
theorem mfderiv_incl (p : Strip × ℝ) (v : Plane × ℝ) :
    mfderiv thickeningModel 𝓘(ℝ, Plane × ℝ) incl p v = frame p v := by
  have h := (hasMFDerivAt_val p.1).prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.2)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine (DFunLike.congr_fun h.mfderiv v).trans ?_
  rw [(hasMFDerivAt_val p.1).mfderiv, mfderiv_id]
  rfl

/-- The point of the thickened strip with given coordinates in space; coordinates outside the
strip are moved to the nearest edge. -/
def ofSpace (q : Plane × ℝ) : Strip × ℝ :=
  (⟨!₂[q.1 0, max 0 (min 1 (q.1 1))], le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, q.2)

/-- The map `ofSpace` gives the point with these coordinates if there is one. -/
theorem incl_ofSpace {q : Plane × ℝ} (h : q.1 1 ∈ Icc (0 : ℝ) 1) : incl (ofSpace q) = q := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · rfl
  · show max 0 (min 1 (q.1 1)) = q.1 1
    rw [min_eq_right h.2, max_eq_right h.1]

/-- The map `ofSpace` gives back a point of the thickened strip from its coordinates. -/
theorem ofSpace_incl (p : Strip × ℝ) : ofSpace (incl p) = p :=
  Prod.ext (val_injective (congrArg Prod.fst (incl_ofSpace (q := incl p) (val_mem p.1)))) rfl

/-- The framed point of the thickened strip with given point and vector in space. -/
def framedPoint (q v : Plane × ℝ) : FramedPoint Strip := ⟨ofSpace q, (frame (ofSpace q)).symm v⟩

section Curve

variable {q v : ℝ → Plane × ℝ} {s : Set ℝ}

/-- A smooth curve of space with values in the thickened strip is smooth as a curve there. -/
theorem contMDiffOn_ofSpace (hq : ContDiffOn ℝ ∞ q s) (hs : ∀ t ∈ s, (q t).1 1 ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => ofSpace (q t)) s := by
  refine ContMDiffOn.prodMk (contMDiffOn_of_val ?_)
    (contDiff_snd.comp_contDiffOn hq).contMDiffOn
  exact (contDiff_fst.comp_contDiffOn hq).contMDiffOn.congr fun t ht =>
    congrArg Prod.fst (incl_ofSpace (hs t ht))

/-- A smooth vector field of space along a smooth curve of the thickened strip gives a smooth
curve of framed points. -/
theorem contMDiffOn_framedPoint (hq : ContDiffOn ℝ ∞ q s) (hv : ContDiffOn ℝ ∞ v s)
    (hs : ∀ t ∈ s, (q t).1 1 ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => framedPoint (q t) (v t)) s := by
  refine contMDiffOn_of_tangentMap contMDiff_incl (fun p => ?_)
    (F := fun t => (⟨q t, v t⟩ : TangentBundle 𝓘(ℝ, Plane × ℝ) (Plane × ℝ))) (fun t ht => ?_)
    (contMDiffOn_ofSpace hq hs)
    (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨hq.contMDiffOn, hv.contMDiffOn⟩)
  · have h : ⇑(mfderiv thickeningModel 𝓘(ℝ, Plane × ℝ) incl p) = frame p :=
      funext (mfderiv_incl p)
    rw [h]
    exact (frame p).bijective
  · exact Bundle.TotalSpace.ext (incl_ofSpace (hs t ht)) (heq_of_eq
      ((mfderiv_incl _ _).trans ((frame _).apply_symm_apply _)))

/-- The velocity of a curve in the thickened strip, read in space. -/
theorem derivWithin_incl {γ : ℝ → Strip × ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ s t) (hu : UniqueDiffWithinAt ℝ s t) :
    derivWithin (fun t => incl (γ t)) s t =
      frame (γ t) (mfderivWithin 𝓘(ℝ) thickeningModel γ s t (1 : ℝ)) := by
  have h1 := HasMFDerivAt.comp_hasMFDerivWithinAt t
    ((contMDiff_incl (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt hγ.hasMFDerivWithinAt
  obtain ⟨A, hA, hA1⟩ : ∃ A : ℝ →L[ℝ] Plane × ℝ, HasFDerivWithinAt (fun t => incl (γ t)) A s t ∧
      A 1 = frame (γ t) (mfderivWithin 𝓘(ℝ) thickeningModel γ s t (1 : ℝ)) :=
    ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1, mfderiv_incl _ _⟩
  rw [← hA1, ← hA.fderivWithin hu]
  rfl

/-- The velocity in the thickened strip of a smooth curve of space. -/
theorem mfderivWithin_ofSpace (hq : ContDiffOn ℝ ∞ q s)
    (hs : ∀ t ∈ s, (q t).1 1 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) :
    mfderivWithin 𝓘(ℝ) thickeningModel (fun t => ofSpace (q t)) s t (1 : ℝ) =
      (frame (ofSpace (q t))).symm (derivWithin q s t) := by
  refine ((frame (ofSpace (q t))).symm_apply_eq.2 ?_).symm
  rw [← derivWithin_congr (fun u hu => incl_ofSpace (hs u hu)) (incl_ofSpace (hs t ht))]
  exact derivWithin_incl ((contMDiffOn_ofSpace hq hs t ht).mdifferentiableWithinAt (by simp)) hu

/-- A smooth curve of framed points of the thickened strip, read in space. -/
theorem contDiffOn_read {G : ℝ → FramedPoint Strip}
    (hG : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ G s) :
    ContDiffOn ℝ ∞ (fun t => incl (G t).proj) s ∧
      ContDiffOn ℝ ∞ (fun t => frame (G t).proj (G t).2) s := by
  have h1 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, Plane × ℝ).tangent ∞ (fun t => tangentMap thickeningModel
      𝓘(ℝ, Plane × ℝ) incl (G t)) s :=
    (contMDiff_incl.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hG
  have h2 : ∀ t, tangentMap thickeningModel 𝓘(ℝ, Plane × ℝ) incl (G t) =
      (⟨incl (G t).proj, frame (G t).proj (G t).2⟩ : TangentBundle 𝓘(ℝ, Plane × ℝ) (Plane × ℝ)) :=
    fun t => Bundle.TotalSpace.ext rfl (heq_of_eq (mfderiv_incl _ _))
  simp only [h2] at h1
  obtain ⟨h3, h4⟩ := Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1 h1
  exact ⟨h3.contDiffOn, h4.contDiffOn⟩

end Curve

end Strip

end Published.Links.BoxTangle
