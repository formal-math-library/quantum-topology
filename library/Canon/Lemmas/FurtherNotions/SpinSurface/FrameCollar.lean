/-
Frames along the boundary of a 2-handlebody, pushed along the radii into its 0-handle.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.FrameShearHomotopy
import Canon.Lemmas.Manifold.PositiveFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.OpenFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting

/-!
# Frames at the boundary and inside the 0-handle

Let `W` be the 2-handlebody of a framed link `L` of the 3-sphere, with the map `b` of its 0-handle,
and `j : M → W` its boundary, which is the sphere surgered along `L`.  Off the tubes of radius `2`
the differential of `j` is that of `b`.  Therefore a loop of frames of `M` there, with an outward
vector put in front, is homotopic to the loop of frames that the differential of `b` makes of the
frames of the sphere, the position vector put in front, at any radius `r < 1`.  So the values of a
spin structure of `W` on the frames of `M` may be read inside the 0-handle.

## Main results

* `FurtherNotions.SpinSurface.exists_ballFrames`: frames of the ball have images in the frames of `W`;
* `FurtherNotions.SpinSurface.mfderiv_boundaryMap`: the two differentials agree off the tubes;
* `FurtherNotions.SpinSurface.homotopic_radialFrames`: the homotopy;
* `FurtherNotions.SpinSurface.apply_eq_of_eventually`: the values of a spin structure.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Module Manifold TopologicalSpace

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map that is `C¹` on a set with unique derivatives and whose differential at a point of the set
carries the orientation does so at all points of the set nearby. -/
theorem eventually_carriesOrientation_mfderivWithin {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {f : M → M'} {s : Set M} (hs : UniqueMDiffOn I s) {x₀ : M}
    (hx₀s : x₀ ∈ s) (hf : ContMDiffWithinAt I I' 1 f s x₀)
    (h : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
      (mfderivWithin I I' f s x₀)) :
    ∀ᶠ x in 𝓝[s] x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x))
      (mfderivWithin I I' f s x) := by
  have hD : ContinuousWithinAt (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x₀) s x₀ :=
    (hf.mfderivWithin_const (m := 0) le_rfl hx₀s hs).continuousWithinAt
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hfx₀ : f x₀ ∈ (chartAt H' (f x₀)).source := mem_chart_source H' (f x₀)
  have hD₀ : inTangentCoordinates I I' id f (mfderivWithin I I' f s) x₀ x₀ =
      mfderivWithin I I' f s x₀ := by
    refine (inTangentCoordinates_eq (I := I) (I' := I') id f _ (x₀ := x₀) (x := x₀) hx₀
      hfx₀).trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v :=
      tangentCoordChange_self (by rw [extChartAt_source]; exact hx₀)
    have h2 : ∀ u, tangentCoordChange I' (f x₀) (f x₀) (f x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderivWithin I I' f s x₀) h1)
  have h3 : ∀ᶠ x in 𝓝[s] x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f x₀)) (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x₀ x) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h4 : ∀ᶠ x in 𝓝[s] x₀, x ∈ (chartAt H x₀).source :=
    mem_nhdsWithin_of_mem_nhds ((chartAt H x₀).open_source.mem_nhds hx₀)
  have h5 : ∀ᶠ x in 𝓝[s] x₀, f x ∈ (chartAt H' (f x₀)).source :=
    hf.continuousWithinAt.eventually ((chartAt H' (f x₀)).open_source.mem_nhds hfx₀)
  have h6 := (o.locally_const x₀).filter_mono (nhdsWithin_le_nhds (s := s))
  have h7 := hf.continuousWithinAt.eventually (o'.locally_const (f x₀))
  filter_upwards [h3, h4, h5, h6, h7] with x hx3 hx4 hx5 hx6 hx7
  obtain ⟨B, hB, hBo⟩ := hx6
  obtain ⟨B', hB', hB'o⟩ := hx7
  have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx4' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx4
  have hDx : ∀ v, inTangentCoordinates I I' id f (mfderivWithin I I' f s) x₀ x (B v) =
      B' (mfderivWithin I I' f s x v) := fun v => by
    have h8 : tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v :=
      (tangentCoordChange_comp (I := I) (w := x) (x := x₀) (y := x) (z := x) (v := v)
        ⟨⟨hxx, hx4'⟩, hxx⟩).trans (tangentCoordChange_self hxx)
    have h9 : inTangentCoordinates I I' id f (mfderivWithin I I' f s) x₀ x (B v) =
        tangentCoordChange I' (f x) (f x₀) (f x)
          (mfderivWithin I I' f s x (tangentCoordChange I x₀ x x (B v))) :=
      congrArg (fun L : E →L[ℝ] E' => L (B v))
        (inTangentCoordinates_eq (I := I) (I' := I') id f _ (x₀ := x₀) (x := x) hx4 hx5)
    rw [h9, hB v, hB' (mfderivWithin I I' f s x v)]
    exact congrArg
      (fun u => tangentCoordChange I' (f x) (f x₀) (f x) (mfderivWithin I I' f s x u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') B B' hBo hB'o hx3 hDx

end Orientation

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- The closed ball without the tori at which corners are rounded. -/
def smoothBall (T : Knot.Tube L) : Set (EuclideanSpace ℝ (Fin 4)) :=
  closedBall 0 1 \ ⋃ i, Subtype.val '' T.boundaryTorus i

/-- Off the tori at which corners are rounded the closed ball has unique derivatives. -/
theorem uniqueMDiffOn_smoothBall (T : Knot.Tube L) : UniqueMDiffOn (𝓡 4) (smoothBall T) := by
  have hcl : IsClosed (⋃ i, Subtype.val '' T.boundaryTorus i : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [← image_iUnion, ← T.frontier_closedTube]
    exact (isClosed_frontier.isCompact.image continuous_subtype_val).isClosed
  refine ((uniqueDiffOn_convex (convex_closedBall _ _) ?_).inter hcl.isOpen_compl).uniqueMDiffOn
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, mem_ball_self one_pos⟩

/-- It lies in the closed ball. -/
theorem smoothBall_subset (T : Knot.Tube L) : smoothBall T ⊆ closedBall 0 1 := fun _ h => h.1

/-- The open ball lies in it. -/
theorem ball_subset_smoothBall (T : Knot.Tube L) : ball 0 1 ⊆ smoothBall T := fun p hp =>
  ⟨ball_subset_closedBall hp, fun h => by
    obtain ⟨i, y, -, hy⟩ := mem_iUnion.1 h
    rw [← hy, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 y.2] at hp
    exact lt_irrefl _ hp⟩

/-- So do the points of the sphere off the closed tubes. -/
theorem coe_mem_smoothBall {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube) :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ smoothBall T := by
  refine ⟨sphere_subset_closedBall x.2, fun h => ?_⟩
  obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 h
  rw [← Subtype.ext hyx, T.closedTube_eq] at hx
  exact hx (Or.inr (mem_iUnion.2 ⟨i, hy⟩))

/-- The map of the 0-handle is continuously differentiable there. -/
theorem contMDiffOn_smoothBall (hW : Kirby.IsTwoHandlebodyData oW T φ b η) :
    ContMDiffOn (𝓡 4) (𝓡∂ 4) 1 b (smoothBall T) := fun p hp =>
  ((hW.2.2.1 p hp).1.mono (smoothBall_subset T)).of_le (by simp)

/-- Its differential within the smooth ball is bijective and carries the orientation. -/
theorem carriesOrientation_ballMap (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ smoothBall T) :
    CarriesOrientation (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
      ((Manifold.Orientation.euclidean 4).toFun p) (oW.toFun (b p))
      (mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) p) := by
  have hu := uniqueMDiffOn_smoothBall T
  obtain ⟨h1, A, hA, hAb⟩ := hW.2.2.1 p hp
  have hbij : Bijective (mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) p) := by
    rw [(hA.mono (smoothBall_subset T)).mfderivWithin (hu p hp)]
    exact hAb
  refine (carriesOrientation_or_neg (E := EuclideanSpace ℝ (Fin 4))
    (E' := EuclideanSpace ℝ (Fin 4)) _ _ hbij).resolve_right fun h => ?_
  have h2 := eventually_carriesOrientation_mfderivWithin (o' := -oW) hu hp
    ((h1.mono (smoothBall_subset T)).of_le (by simp)) h
  have h3 : p ∈ closure (ball 0 1 : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [closure_ball _ one_ne_zero]
    exact hp.1
  obtain ⟨q, hq, hqb⟩ := ((mem_closure_iff_frequently.1 h3).and_eventually
    (eventually_nhdsWithin_iff.1 h2)).exists
  have h4 := hqb (ball_subset_smoothBall T hq)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hq)
    (ball_subset_smoothBall T))] at h4
  exact CarriesOrientation.not_neg (E := EuclideanSpace ℝ (Fin 4)) (E' := EuclideanSpace ℝ (Fin 4))
    (hW.2.2.2.2 q hq) h4

/-- A continuous family of points of the smooth ball and of positive frames of `ℝ⁴` has an image in
the frames of the 2-handlebody. -/
theorem exists_ballFrames (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {Y : Type*}
    [TopologicalSpace Y] (p : C(Y, EuclideanSpace ℝ (Fin 4))) (hp : ∀ y, p y ∈ smoothBall T)
    (v : C(Y, ClosedBall.PositiveFrames 4)) :
    ∃ Φ : C(Y, OrientedFrameBundle oW), ∀ y, (Φ y).1.1 = b (p y) ∧
      ∀ k, (vec (Φ y) k : EuclideanSpace ℝ (Fin 4)) =
        mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) (p y)
          ((v y).1 (finCongr finrank_euclideanSpace_fin k)) := by
  have hu := uniqueMDiffOn_smoothBall T
  have hb := contMDiffOn_smoothBall hW
  let q : Y → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) →
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) := fun y k =>
    ⟨p y, (v y).1 (finCongr finrank_euclideanSpace_fin k)⟩
  have hq : ∀ k, Continuous fun y => q y k := fun k =>
    (tangentBundleModelSpaceHomeomorph (𝓡 4)).symm.continuous.comp (p.continuous.prodMk
      ((continuous_apply (finCongr finrank_euclideanSpace_fin k)).comp
        (continuous_subtype_val.comp v.continuous)))
  have hmem : ∀ y, IsOrientedFrame oW (b (p y), fun k =>
      tangentMapWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) (q y k)) := fun y => by
    obtain ⟨A, hA, hAo⟩ := carriesOrientation_ballMap hW (hp y)
    obtain ⟨c, hc, hcv⟩ :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.exists_basis_of_det_pos (v y).2
    let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      ((c.reindex (finCongr finrank_euclideanSpace_fin.symm)).map A).reindex (finCongr rfl)
    have h1 : c'.orientation = oW.toFun (b (p y)) := by
      rw [Basis.orientation_reindex, Basis.orientation_map, Basis.orientation_reindex, hc]
      exact hAo
    have h2 : ∀ k, mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) (p y)
        ((v y).1 (finCongr finrank_euclideanSpace_fin k)) = c' k := fun k => by
      rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, hcv, hA]
      rfl
    exact ⟨c', h1, fun k => congrArg (Bundle.TotalSpace.mk (b (p y))) (h2 k)⟩
  refine ⟨⟨fun y => ⟨_, hmem y⟩, ((hb.continuousOn.comp_continuous p.continuous hp).prodMk
    (continuous_pi fun k => ?_)).subtype_mk _⟩, fun y => ⟨rfl, fun k => rfl⟩⟩
  exact (hb.continuousOn_tangentMapWithin le_rfl hu).comp_continuous (hq k) fun y => hp y

section Tubes

/-- The closed tube of radius `r` about a component is closed. -/
theorem isClosed_tube (T : Knot.Tube L) (i : Fin m) (r : ℝ) :
    IsClosed (T i '' univ ×ˢ closedBall (0 : ℂ) r) := by
  have h : T i '' univ ×ˢ closedBall (0 : ℂ) r =
      (fun x : Circle × ℂ => T i (((1 : ℤ) : ℝ) * Complex.arg (x.1 : ℂ), x.2)) ''
        univ ×ˢ closedBall (0 : ℂ) r := by
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(Circle.exp t, w), ⟨mem_univ _, hw⟩, ?_⟩
      simpa using T.apply_arg_exp i t w
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(_, w), ⟨mem_univ _, hw⟩, rfl⟩
  rw [h]
  exact ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) r)).image
    (T.continuous_apply_int_mul_arg i 1)).isClosed

/-- The complement of the open tubes of radius `2` has unique derivatives. -/
theorem uniqueMDiffWithinAt_offTubes {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ∀ i, x ∉ T i '' univ ×ˢ ball (0 : ℂ) 2) :
    UniqueMDiffWithinAt (𝓡 3) {x | ∀ i, x ∉ T i '' univ ×ˢ ball (0 : ℂ) 2} x := by
  by_cases h : ∃ i, x ∈ range (T i)
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := h
    have hw : 2 ≤ ‖w‖ := by
      by_contra hn
      exact hx i ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hn)⟩, rfl⟩
    let f : ℝ × ℂ →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
    have hf : ∀ p, f p ≤ ‖w‖ * ‖p.2‖ := fun p => real_inner_le_norm w p.2
    have hfw : ∀ (c : ℝ) (s : ℝ), f (s, c • w) = c * ‖w‖ ^ 2 := fun c s => by
      show inner ℝ w (c • w) = _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hs : UniqueDiffWithinAt ℝ {p : ℝ × ℂ | 2 ≤ ‖p.2‖} (t, w) := by
      refine (uniqueDiffWithinAt_convex (s := {p | 2 * ‖w‖ ≤ f p})
        (convex_halfSpace_ge f.isLinear _) ⟨(0, (2 : ℝ) • w), ?_⟩ (subset_closure ?_)).mono
          fun p hp => ?_
      · refine interior_maximal (t := {p | 2 * ‖w‖ < f p}) (fun p hp =>
          show 2 * ‖w‖ ≤ f p from le_of_lt (show 2 * ‖w‖ < f p from hp))
          (isOpen_lt continuous_const f.continuous) ?_
        show 2 * ‖w‖ < f (0, (2 : ℝ) • w)
        rw [hfw]
        nlinarith
      · show 2 * ‖w‖ ≤ f (t, w)
        have := hfw 1 t
        rw [one_smul, one_mul] at this
        rw [this]
        nlinarith
      · have h1 : 2 * ‖w‖ ≤ ‖w‖ * ‖p.2‖ := le_trans hp (hf p)
        exact le_of_mul_le_mul_left (by linarith) (show 0 < ‖w‖ by linarith)
    have hm := hs.uniqueMDiffWithinAt.image_denseRange
      ((T.contMDiff_self i).mdifferentiable (by simp) (t, w)).hasMFDerivAt.hasMFDerivWithinAt
      (T.mfderiv_self_bijective i (t, w)).2.denseRange
    refine hm.mono ?_
    rintro _ ⟨⟨s, v⟩, hv, rfl⟩ k ⟨⟨s', v'⟩, ⟨-, hv'⟩, e⟩
    have := (T.injective e).2.1
    subst this
    exact absurd (mem_ball_zero_iff.1 hv') (not_lt.2 hv)
  · have ho : IsOpen (⋃ i, T i '' univ ×ˢ closedBall (0 : ℂ) 2)ᶜ :=
      (isClosed_iUnion_of_finite fun i => isClosed_tube T i 2).isOpen_compl
    refine (ho.uniqueMDiffWithinAt fun hx => ?_).mono fun y hy i hi => hy (mem_iUnion.2
      ⟨i, image_mono (prod_mono_right ball_subset_closedBall) hi⟩)
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hx
    exact h ⟨i, p, hp⟩

end Tubes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W}

/-- Off the open tubes of radius `2` the inclusion of the exterior followed by the boundary map has
the differential of the map of the 0-handle. -/
theorem mfderiv_boundaryMap
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ∀ i, x ∉ T i '' univ ×ˢ ball (0 : ℂ) 2) (v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (g y)) x v : EuclideanSpace ℝ (Fin 4)) =
      mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) x
        (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          EuclideanSpace ℝ (Fin 4)) x v) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hu := uniqueMDiffWithinAt_offTubes hx
  have hmem : ∀ y, (∀ i, y ∉ T i '' univ ×ˢ ball (0 : ℂ) 2) → y ∉ T.closedTube := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hy i (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) hi)
  have h1 : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (fun y => j (g y)) x :=
    ((hj.isBoundary.1 (g x)).mdifferentiableAt one_ne_zero).comp x
      ((hg.2.2.1.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds
        (hmem x hx))).mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := 1)).mdifferentiableAt
      one_ne_zero
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | ∀ i, y ∉ T i '' univ ×ˢ ball (0 : ℂ) 2}
  have hS : ∀ y ∈ A, (y : EuclideanSpace ℝ (Fin 4)) ∈ smoothBall T := fun y hy =>
    coe_mem_smoothBall (hmem y hy)
  have h4 := mfderivWithin_comp x
    ((contMDiffOn_smoothBall hW _ (hS x hx)).mdifferentiableWithinAt one_ne_zero)
    h2.mdifferentiableWithinAt (s := A) hS hu
  have h5 := mfderivWithin_congr (I := 𝓡 3) (I' := 𝓡∂ 4) (s := A) (f := b ∘ Subtype.val)
    (f₁ := fun y => j (g y)) (fun y hy => hj.apply_eq y hy) (hj.apply_eq x hx)
  rw [mfderivWithin_eq_mfderiv hu h1] at h5
  rw [mfderivWithin_eq_mfderiv hu h2] at h4
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => D v)
    (h5.trans h4)

/-- A continuous family of frames over an open set is one of frames of the open set. -/
theorem exists_restrictFrames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J 1 N]
    {oN : Manifold.Orientation J N} (U : Opens N) {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, OrientedFrameBundle oN)) (hf : ∀ y, (f y).1.1 ∈ U) :
    ∃ f' : C(Y, OrientedFrameBundle (oN.restrictOpens U)), ∀ y, ((f' y).1.1 : N) = (f y).1.1 ∧
      ∀ k, (vec (f' y) k : E) = vec (f y) k := by
  have he := isEmbedding_push (oN.restrictOpens_preserves U) contMDiff_subtype_val
    U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have hr : ∀ y, f y ∈ range (push (oN.restrictOpens_preserves U) contMDiff_subtype_val) :=
    fun y => mem_range_push _ _ _ ⟨⟨_, hf y⟩, rfl⟩
  let f' : Y → OrientedFrameBundle (oN.restrictOpens U) := fun y => he.toHomeomorph.symm ⟨f y, hr y⟩
  have h1 : ∀ y, push (oN.restrictOpens_preserves U) contMDiff_subtype_val (f' y) = f y := fun y =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨f y, hr y⟩)
  refine ⟨⟨f', he.toHomeomorph.symm.continuous.comp (f.continuous.subtype_mk hr)⟩, fun y => ⟨?_,
    fun k => ?_⟩⟩
  · exact congrArg (fun p => p.1.1) (h1 y)
  · have h2 := congrArg (fun p => (vec p k : E)) (h1 y)
    refine Eq.trans ?_ h2
    rw [vec_pushMap, mfderiv_opens_subtype_val]
    rfl

/-- The radii of the points of a curve off the closed tubes lie in the smooth ball. -/
theorem smul_mem_smoothBall {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • (x : EuclideanSpace ℝ (Fin 4)) ∈ smoothBall T := by
  rcases ht.2.lt_or_eq with h | rfl
  · refine ball_subset_smoothBall T ?_
    rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 x.2, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact h
  · rw [one_smul]
    exact coe_mem_smoothBall hx

/-- **Frames at the boundary and inside the 0-handle.**  Let `c` be a loop of frames of the sphere
off the open tubes of radius `2` and `c'` its image in the surgered sphere.  Let `γ` complete `c'`
to a loop of frames of an open subset `U` of the handlebody.  Then `γ` is homotopic to the loop of
frames at a radius `r` that the differential of the map of the 0-handle makes of positive frames `v`
of `ℝ⁴` whose last three vectors are those of `c`, if `U` contains the image of the radii in
between. -/
theorem homotopic_radialFrames
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) {U : Opens W}
    {hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4))}
    {c : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    {c' : C(Circle, OrientedFrameBundle o)}
    (hc : ∀ z k, (c z).1.1 ∉ T k '' univ ×ˢ ball (0 : ℂ) 2) (hcc' : IsImageLoop g c c')
    {γ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))}
    (hγ : ∀ z, ((γ z).1.1 : W) = j (c' z).1.1 ∧ ∀ k,
      (vec (γ z) (Fin.cast hd k.succ) : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 3) (𝓡∂ 4) j (c' z).1.1 (vec (c' z) k))
    {v : C(Circle, ClosedBall.PositiveFrames 4)}
    (hv : ∀ z (l : Fin 3), (v z).1 l.succ =
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) (c z).1.1
          (vec (c z) (finCongr finrank_euclideanSpace_fin.symm l)))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hU : ∀ t ∈ Icc r 1, ∀ z, b (t • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∈ U) :
    ∃ δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U)),
      (∀ z, ((δ z).1.1 : W) = b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∧
        ∀ k, (vec (δ z) k : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)))
            ((v z).1 (finCongr finrank_euclideanSpace_fin k))) ∧ γ.Homotopic δ := by
  have hs : ∀ t : unitInterval, r + t * (1 - r) ∈ Icc r 1 := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  let p : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun q => (r + q.1 * (1 - r)) • ((c q.2).1.1 : EuclideanSpace ℝ (Fin 4)), by
      have h1 : Continuous fun q : unitInterval × Circle => (c q.2).1.1 :=
        continuous_fst.comp (continuous_subtype_val.comp (c.continuous.comp continuous_snd))
      have h2 : Continuous fun q : unitInterval × Circle => r + (q.1 : ℝ) * (1 - r) := by fun_prop
      exact h2.smul (continuous_subtype_val.comp h1)⟩
  have hcT : ∀ z, (c z).1.1 ∉ T.closedTube := fun z h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hc z k (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) hk)
  obtain ⟨Φ, hΦ⟩ := exists_ballFrames hW p
    (fun q => smul_mem_smoothBall (hcT q.2) ⟨hr0.trans (hs q.1).1, (hs q.1).2⟩)
    (v.comp ContinuousMap.snd)
  obtain ⟨Ψ, hΨ⟩ := exists_restrictFrames U Φ fun q => by
    rw [(hΦ q).1]
    exact hU _ (hs q.1) q.2
  have hp0 : ∀ z, p (0, z) = r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) := fun z => by
    show (r + ((0 : unitInterval) : ℝ) * (1 - r)) • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) = _
    rw [Icc.coe_zero, zero_mul, add_zero]
  have hp1 : ∀ z, p (1, z) = ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) := fun z => by
    show (r + ((1 : unitInterval) : ℝ) * (1 - r)) • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) = _
    rw [Icc.coe_one, one_mul, add_sub_cancel, one_smul]
  refine ⟨Ψ.curry 0, fun z => ⟨?_, fun k => ?_⟩, ContinuousMap.Homotopic.trans (g := Ψ.curry 1) ?_
    (ContinuousMap.Homotopic.symm ⟨⟨Ψ, fun _ => rfl, fun _ => rfl⟩⟩)⟩
  · exact (hΨ (0, z)).1.trans ((hΦ (0, z)).1.trans (congrArg b (hp0 z)))
  · refine ((hΨ (0, z)).2 k).trans (((hΦ (0, z)).2 k).trans ?_)
    have hz : r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 (c z).1.1.2, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr0]
      exact hr
    rw [hp0, mfderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz)
      (ball_subset_smoothBall T))]
    rfl
  have hbase : ∀ z, (γ z).1.1 = (Ψ (1, z)).1.1 := fun z => by
    refine Subtype.ext ((hγ z).1.trans ?_)
    rw [(hΨ (1, z)).1, (hΦ (1, z)).1, hp1]
    exact (congrArg j (hcc' z).1).trans (hj.apply_eq _ (hc z))
  refine homotopic_of_eq_off _ _ (Fin.cast hd 0) hbase fun z l hl => ?_
  obtain ⟨k, rfl⟩ :
      ∃ k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))), l = Fin.cast hd k.succ := by
    have h0 : (l : ℕ) ≠ 0 := fun h0 => hl (Fin.ext h0)
    refine ⟨⟨(l : ℕ) - 1, by have := l.isLt; omega⟩, Fin.ext ?_⟩
    show (l : ℕ) = (l : ℕ) - 1 + 1
    omega
  have hmk : ∀ {x y : U} (_ : x = y) {u w : EuclideanSpace ℝ (Fin 4)} (_ : u = w),
      (⟨x, u⟩ : TangentBundle (𝓡∂ 4) U) = ⟨y, w⟩ := by
    rintro x _ rfl u _ rfl
    rfl
  show (γ z).1.2 _ = (Ψ (1, z)).1.2 _
  rw [← totalSpaceMk_vec (γ z), ← totalSpaceMk_vec (Ψ (1, z))]
  refine hmk (hbase z) (((hγ z).2 k).trans ?_)
  have hgx : MDifferentiableAt (𝓡 3) (𝓡 3) g (c z).1.1 :=
    (hg.2.2.1.contMDiffAt (T.isClosed_closedTube.isOpen_compl.mem_nhds (hcT z))).mdifferentiableAt
      (by simp)
  have h1 : (vec (c' z) k : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) g (c z).1.1 (vec (c z) k) := by
    refine (congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : EuclideanSpace ℝ (Fin 3)))
      ((hcc' z).2 k)).trans ?_
    rw [← totalSpaceMk_vec (c z) k]
    rfl
  have h3 : (mfderiv (𝓡 3) (𝓡∂ 4) j (c' z).1.1 (vec (c' z) k) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 3) (𝓡∂ 4) j (g (c z).1.1) (mfderiv (𝓡 3) (𝓡 3) g (c z).1.1 (vec (c z) k)) := by
    rw [h1]
    exact congrArg (fun y => (mfderiv (𝓡 3) (𝓡∂ 4) j y (mfderiv (𝓡 3) (𝓡 3) g (c z).1.1
      (vec (c z) k)) : EuclideanSpace ℝ (Fin 4))) (hcc' z).1
  have h4 : (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => j (g y)) (c z).1.1 (vec (c z) k) :
      EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 3) (𝓡∂ 4) j (g (c z).1.1) (mfderiv (𝓡 3) (𝓡 3) g (c z).1.1 (vec (c z) k)) :=
    mfderiv_comp_apply _ (hj.isBoundary.1.mdifferentiableAt one_ne_zero) hgx _
  refine h3.trans (h4.symm.trans ((mfderiv_boundaryMap hg hW hj (hc z) _).trans ?_))
  refine Eq.trans ?_ (((hΨ (1, z)).2 _).trans ((hΦ (1, z)).2 _)).symm
  rw [hp1]
  exact congrArg _ (hv z (finCongr finrank_euclideanSpace_fin k)).symm

/-- **Values at the boundary and inside the 0-handle.**  A spin structure of an open subset `U` of
the handlebody has on `γ` the value that it has on the frames at the radii near `1`. -/
theorem apply_eq_of_eventually
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) {U : Opens W}
    {hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4))}
    {c : C(Circle, OrientedFrameBundle (sphereOrientation 3))}
    {c' : C(Circle, OrientedFrameBundle o)}
    (hc : ∀ z k, (c z).1.1 ∉ T k '' univ ×ˢ ball (0 : ℂ) 2) (hcc' : IsImageLoop g c c')
    {γ : C(Circle, OrientedFrameBundle (oW.restrictOpens U))}
    (hγ : ∀ z, ((γ z).1.1 : W) = j (c' z).1.1 ∧ ∀ k,
      (vec (γ z) (Fin.cast hd k.succ) : EuclideanSpace ℝ (Fin 4)) =
        mfderiv (𝓡 3) (𝓡∂ 4) j (c' z).1.1 (vec (c' z) k))
    {v : C(Circle, ClosedBall.PositiveFrames 4)}
    (hv : ∀ z (l : Fin 3), (v z).1 l.succ =
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) (c z).1.1
          (vec (c z) (finCongr finrank_euclideanSpace_fin.symm l)))
    [ConnectedSpace U] {q : OrientedFrameBundle (oW.restrictOpens U)}
    (s : SpinStructureB (oW.restrictOpens U) q) {e : ℤˣ}
    (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ δ : C(Circle, OrientedFrameBundle (oW.restrictOpens U)),
      (∀ z, ((δ z).1.1 : W) = b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∧
        ∀ k, (vec (δ z) k : EuclideanSpace ℝ (Fin 4)) =
          mfderiv (𝓡 4) (𝓡∂ 4) b (r • ((c z).1.1 : EuclideanSpace ℝ (Fin 4)))
            ((v z).1 (finCongr finrank_euclideanSpace_fin k))) →
      ∀ a, FundamentalGroup.RepresentsLoop a δ → s.1 a = e)
    {a : FundamentalGroup (OrientedFrameBundle (oW.restrictOpens U)) q}
    (ha : FundamentalGroup.RepresentsLoop a γ) : s.1 a = e := by
  have hcT : ∀ z, (c z).1.1 ∉ T.closedTube := fun z h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hc z k (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) hk)
  have hU : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ z ∈ (univ : Set Circle), t ∈ Icc (0 : ℝ) 1 →
      b (t • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    let S : Set (ℝ × Circle) := {p | p.1 ∈ Icc (0 : ℝ) 1}
    have h1 : Continuous fun p : ℝ × Circle => p.1 • ((c p.2).1.1 : EuclideanSpace ℝ (Fin 4)) :=
      continuous_fst.smul (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp (c.continuous.comp continuous_snd))))
    have h3 : ContinuousOn (fun p : ℝ × Circle => b (p.1 • ((c p.2).1.1 :
        EuclideanSpace ℝ (Fin 4)))) S := (contMDiffOn_smoothBall hW).continuousOn.comp
      h1.continuousOn fun p hp => smul_mem_smoothBall (hcT p.2) hp
    refine eventually_nhdsWithin_iff.1 ((h3 (1, z) ⟨zero_le_one, le_rfl⟩).eventually
      (U.isOpen.mem_nhds ?_))
    show b ((1 : ℝ) • ((c z).1.1 : EuclideanSpace ℝ (Fin 4))) ∈ U
    rw [one_smul]
    have h4 := hj.apply_eq _ (hc z)
    rw [← (hcc' z).1, ← (hγ z).1] at h4
    exact h4 ▸ (γ z).1.1.2
  obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.1 hU
  have h5 : ∀ᶠ r in 𝓝[<] (1 : ℝ), max 0 (1 - ε) < r ∧ r < 1 :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith))
  obtain ⟨r, hr, hr0, hr1⟩ := (h.and h5).exists
  obtain ⟨δ, hδ, hh⟩ := homotopic_radialFrames hg hW hj hc hcc' hγ hv
    ((le_max_left _ _).trans hr0.le) hr1 fun t ht z => hU (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, le_max_right 0 (1 - ε)]) z (mem_univ z)
        ⟨((le_max_left _ _).trans hr0.le).trans ht.1, ht.2⟩
  exact hr δ hδ a (ha.of_homotopic hh)

end FurtherNotions.SpinSurface
