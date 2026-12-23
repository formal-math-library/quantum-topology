/-
Pictures in the plane of the smoothings of a link.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneModel
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Circles

/-!
# Pictures of smoothings in the plane

The smoothings of a link diagram lie over curves in the plane.  These curves are the zeros of smooth
functions, and their circles are the shadows of the components of the smoothing.

## Main definitions

* `FurtherProofs.SingularCube.shadow`: the point of the complex plane under a point of space.
* `FurtherProofs.SingularCube.PlaneCurve.picture`: the equation of curves in the complex plane.

## Main results

* `FurtherProofs.SingularCube.isCircleOf_shadow_iff`
* `FurtherProofs.SingularCube.IsPlaneBase.mem_smoothing_iff`
* `FurtherProofs.SingularCube.IsPlaneBase.isPicture`
-/

open Set Filter Topology Diagram Metric Jordan
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### Disjoint closed sets -/

section Disjoint

variable {X κ : Type*} [TopologicalSpace X] [Finite κ] {J : κ → Set X}

omit [Finite κ] in
/-- A connected part of `Z` that meets the clopen part `C` of `Z` lies in it. -/
theorem subset_of_isPreconnected {S Z C : Set X} (hS : IsPreconnected S) (hSZ : S ⊆ Z)
    (hC : IsClosed C) (hC' : IsClosed (Z \ C)) (h : (S ∩ C).Nonempty) : S ⊆ C := fun y hy => by
  by_contra hyC
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hS C (Z \ C) hC hC'
    (fun z hz => or_iff_not_imp_left.2 fun h => ⟨hSZ hz, h⟩) h ⟨y, hy, hSZ hy, hyC⟩
  exact hx'.2 hx

/-- Disjoint closed sets are clopen in their union. -/
theorem isClosed_iUnion_sdiff (hJ : ∀ k, IsClosed (J k))
    (hd : Pairwise (Function.onFun Disjoint J)) (k : κ) : IsClosed ((⋃ k, J k) \ J k) := by
  have h : (⋃ k, J k) \ J k = ⋃ j : {j // j ≠ k}, J j := by
    ext z
    simp only [Set.mem_sdiff, mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun ⟨⟨j, hj⟩, hk⟩ => ⟨j, ?_, hj⟩, fun ⟨j, hjk, hj⟩ => ⟨⟨j, hj⟩, fun hk => ?_⟩⟩
    · rintro rfl
      exact hk hj
    · exact (hd hjk).le_bot ⟨hj, hk⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun j => hJ j

end Disjoint

/-- A closed curve is compact and connected. -/
theorem isCompact_of_isJordanCurve {X : Type*} [TopologicalSpace X] {J : Set X}
    (hJ : IsJordanCurve J) : IsCompact J ∧ IsPreconnected J := by
  obtain ⟨γ, hγ, -, rfl⟩ := hJ
  exact ⟨isCompact_range hγ, isPreconnected_range hγ⟩

/-! ### Shadows -/

/-- The point of the complex plane under a point of space. -/
def shadow (p : EuclideanSpace ℝ (Fin 3)) : ℂ := Complex.orthonormalBasisOneI.repr.symm (vertProj p)

/-- The shadow is continuous. -/
theorem continuous_shadow : Continuous shadow :=
  Complex.orthonormalBasisOneI.repr.symm.continuous.comp vertProjL.continuous

/-- Points with one shadow. -/
theorem shadow_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    shadow p = shadow q ↔ vertProj p = vertProj q :=
  Complex.orthonormalBasisOneI.repr.symm.injective.eq_iff

section Circles

variable {κ : Type*} [Finite κ] {A : κ → Set (EuclideanSpace ℝ (Fin 3))}

omit [Finite κ] in
/-- Disjoint sets have disjoint shadows, if their union has an embedded shadow. -/
theorem pairwise_disjoint_shadow (hd : Pairwise (Function.onFun Disjoint A))
    (hi : InjOn shadow (⋃ k, A k)) :
    Pairwise (Function.onFun Disjoint fun k => shadow '' A k) := fun k l hkl => by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  rw [hi (mem_iUnion_of_mem l hq) (mem_iUnion_of_mem k hp) hqp] at hq
  exact (hd hkl).le_bot ⟨hp, hq⟩

/-- **The circles of a shadow** of disjoint closed curves. -/
theorem isCircleOf_shadow_iff (hA : ∀ k, IsJordanCurve (A k))
    (hd : Pairwise (Function.onFun Disjoint A)) (hi : InjOn shadow (⋃ k, A k)) {C : Set ℂ} :
    IsCircleOf (shadow '' ⋃ k, A k) C ↔ ∃ k, shadow '' A k = C := by
  have hJ (k) : IsJordanCurve (shadow '' A k) := by
    obtain ⟨γ, hγ, hγi, h⟩ := hA k
    have h1 (t) : γ t ∈ ⋃ k, A k := mem_iUnion_of_mem k (h ▸ mem_range_self t)
    exact ⟨_, continuous_shadow.comp hγ, fun s t hst => hγi (hi (h1 s) (h1 t) hst),
      h ▸ range_comp _ _⟩
  have h1 (k) : IsCircleOf (⋃ k, shadow '' A k) (shadow '' A k) :=
    ⟨hJ k, subset_iUnion (fun k => shadow '' A k) k, isClosed_iUnion_sdiff
      (fun k => (hJ k).isCompact.isClosed) (pairwise_disjoint_shadow hd hi) k⟩
  rw [image_iUnion]
  refine ⟨fun hC => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hC.isJordanCurve.nonempty
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hC.subset hz)
    exact ⟨k, ((h1 k).eq_or_disjoint hC).resolve_right (not_disjoint_iff.2 ⟨z, hk, hz⟩)⟩
  · rintro ⟨k, rfl⟩
    exact h1 k

end Circles

/-! ### Pictures -/

/-- The equation of moving curves, on the complex plane. -/
def PlaneCurve.picture {ι : Type*} (C : PlaneCurve ι) (τ : ι → ℝ) (z : ℂ) : ℝ :=
  C.equation τ (Complex.orthonormalBasisOneI.repr z)

/-- The equation at the shadow of a point. -/
theorem PlaneCurve.picture_shadow {ι : Type*} (C : PlaneCurve ι) (τ : ι → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : C.picture τ (shadow p) = C.equation τ (vertProj p) :=
  congrArg _ (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)

namespace IsPlaneBase

variable {ι : Type*} [Fintype ι] {n : ℕ} {D : PlaneDiagram n}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ}
  {U H : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsColouredSystem D K c φ σ)
  (hU : IsPlaneBase D K c φ σ U H) {v : ι → ZMod 3} (hv : ∀ i, v i ≠ 2)
include h hU hv

/-- **The picture of a smoothing.** -/
theorem mem_smoothing_iff (p : EuclideanSpace ℝ (Fin 3)) : p ∈ smoothing K φ v ↔
    (planeCurve φ σ U H).picture (edgeTime v v 0) (shadow p) = 0 ∧ p 2 = H (vertProj p) := by
  rw [← h.isChartSystem.mem_edgeSurface_of_le _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
    hU.mem_edgeSurface_iff h fun i => ?_, PlaneCurve.picture_shadow]
  have h1 : ∀ j : ZMod 3, j ≠ 2 → j = 0 ∧ j = 0 ∨ j = 1 ∧ j ≠ 2 := by decide
  exact h1 (v i) (hv i)

/-- A smoothing has an embedded shadow. -/
theorem injOn_shadow : InjOn shadow (smoothing K φ v) := fun p hp q hq hpq => by
  have h1 := shadow_eq_iff.1 hpq
  exact eq_of_vertProj_eq_of_apply_two_eq h1 (by
    rw [((hU.mem_smoothing_iff h hv p).1 hp).2, h1, ((hU.mem_smoothing_iff h hv q).1 hq).2])

/-- The zeros of the picture are the shadow of the smoothing. -/
theorem picture_preimage_zero : (planeCurve φ σ U H).picture (edgeTime v v 0) ⁻¹' {0} =
    shadow '' smoothing K φ v := by
  ext z
  constructor
  · intro hz
    set y := Complex.orthonormalBasisOneI.repr z
    have h1 : vertProj !₂[y 0, y 1, H y] = y := by
      ext k
      fin_cases k <;> rfl
    have h2 : shadow !₂[y 0, y 1, H y] = z := by
      rw [shadow, h1]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    exact ⟨_, (hU.mem_smoothing_iff h hv _).2 ⟨by rwa [h2], by rw [h1]; rfl⟩, h2⟩
  · rintro ⟨p, hp, rfl⟩
    exact ((hU.mem_smoothing_iff h hv p).1 hp).1

/-- **The picture of a smoothing** is a smooth function with simple zeros. -/
theorem isPicture {κ : Type*} [Finite κ] {A : κ → Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ k, IsJordanCurve (A k)) (hd : Pairwise (Function.onFun Disjoint A))
    (hAK : ⋃ k, A k = smoothing K φ v) {R o : ℝ} (hR : ∀ x, R ≤ ‖x‖ → U x = o) :
    IsPicture (fun _ => o) ((planeCurve φ σ U H).picture (edgeTime v v 0)) := by
  set ρ := Complex.orthonormalBasisOneI.repr
  refine ⟨((hU.contDiff_equation h).comp (contDiff_const.prodMk contDiff_id)).comp ρ.contDiff,
    fun {z} hz h0 => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ : z ∈ shadow '' smoothing K φ v := hU.picture_preimage_zero h hv ▸ hz
    obtain ⟨h1, h2⟩ := (hU.mem_smoothing_iff h hv p).1 hp
    rw [PlaneCurve.picture_shadow] at h1
    obtain ⟨i, -, h3⟩ := hU.exists_apply_zero_eq h _ h1 h2 (by
      have h3 := ρ.toContinuousLinearEquiv.comp_right_fderiv (x := shadow p)
        (f := (planeCurve φ σ U H).equation (edgeTime v v 0))
      have h4 : ρ.toContinuousLinearEquiv (shadow p) = vertProj p := ρ.apply_symm_apply _
      rw [h4] at h3
      ext w
      simpa using congrArg (fun l : ℂ →L[ℝ] ℝ => l (ρ.symm w)) (h3.symm.trans h0))
    rw [edgeTime, if_pos rfl] at h3
    split_ifs at h3 <;> norm_num at h3
  · obtain ⟨R', -, -, hR'⟩ := h.exists_norm_lt
    filter_upwards [(isCompact_closedBall (0 : ℂ) (max R R')).compl_mem_cocompact] with z hz
    have hz' : max R R' ≤ ‖ρ z‖ := by
      rw [ρ.norm_map]
      exact (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
    have h1 : ∀ i, ρ z ∉ tsupport (planeBend (φ i) (σ i)) := fun i h1 => by
      obtain ⟨p, hp, h2⟩ := (h.isChartSystem.isCrossingChart i).exists_of_mem_tsupport _ h1
      exact (hR' i p (ball_subset_closedBall (mem_ball_of_le hp))).not_ge
        (h2 ▸ (le_max_right _ _).trans hz')
    exact (planeCurve_eventuallyEq h1 _).self_of_nhds.trans (hR _ ((le_max_left _ _).trans hz'))
  · refine (finite_range fun k => shadow '' A k).subset fun C hC => ?_
    have hi := hU.injOn_shadow h hv
    rw [mem_ofPred, hU.picture_preimage_zero h hv, ← hAK] at hC
    exact (isCircleOf_shadow_iff hA hd (hAK ▸ hi)).1 hC

end IsPlaneBase

end FurtherProofs.SingularCube
