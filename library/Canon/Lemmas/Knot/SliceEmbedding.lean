/-
Slice surfaces are the images of proper smooth embeddings of surfaces with boundary.
-/
import Canon.Knot.FourBallGenus
import Canon.Lemmas.AdditionalLemmas.Manifold.EndChart
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SliceChart
import Canon.Lemmas.Knot.SliceDiscOfSurface
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# Slice surfaces are properly embedded surfaces

A slice surface of a knot is a subset of `ℝ⁴` with charts of `ℝ⁴` that flatten the closed unit
ball onto a half-space and the subset onto a half-plane.  This file compares it with the usual
notion: the image of a smooth embedding of a compact surface with boundary in the ball that is
proper, so that only the boundary goes to the sphere, and transverse to the sphere.

An embedded surface with boundary is a half-plane in smooth coordinates of `ℝ⁴`.  Where it meets
the sphere, transversality makes the distance to the sphere a possible coordinate, and the ball is
a half-space in coordinates with it.

## Main results

* `Knot.exists_halfPlaneCoordinates`: the coordinates along an embedded surface with boundary.
* `Knot.exists_adaptedChart_of_norm_eq`: the coordinates at a point of the sphere.
* `Knot.exists_chartedSpace_of_adaptedChart`: a flattened subset is an embedded surface.
* `Knot.isSliceSurface_iff_exists_isSmoothEmbedding`: slice surfaces are the images of proper
  smooth embeddings.
* `Knot.isLeast_fourBallGenus_isSmoothEmbedding`: the four-ball genus is the least genus of a
  surface with a proper smooth embedding whose boundary is the knot.
-/

open Set Metric Function Filter Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Knot

/-- The derivative of the inverse of a smooth chart of space undoes that of the chart. -/
private theorem fderiv_symm_apply_fderiv
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ φ.source) (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ φ.symm (φ p) (fderiv ℝ φ p w) = w := by
  have h1 := (((hφ'.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt
    (by simp)).hasFDerivAt).comp p
    (((hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
  have h2 : id =ᶠ[𝓝 p] φ.symm ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq using (φ.left_inv hq).symm
  exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_id p)) w

section Embedding

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {j : F → EuclideanSpace ℝ (Fin 4)}

/-- If a coordinate vanishes on a surface, so does its derivative along the surface. -/
private theorem fderiv_mfderiv_apply_eq_zero {x₀ : F}
    (hj : MDifferentiableAt (𝓡∂ 2) (𝓡 4) j x₀)
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f (j x₀))
    {i : Fin 4} (h : ∀ᶠ x in 𝓝 x₀, f (j x) i = 0) (v : TangentSpace (𝓡∂ 2) x₀) :
    fderiv ℝ f (j x₀) (mfderiv (𝓡∂ 2) (𝓡 4) j x₀ v) i = 0 := by
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x => f (j x) i) x₀
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        (fderiv ℝ f (j x₀))).comp (mfderiv (𝓡∂ 2) (𝓡 4) j x₀)) :=
    HasMFDerivAt.comp x₀ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ]
      ℝ).hasFDerivAt.comp (j x₀) hf.hasFDerivAt).hasMFDerivAt hj.hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1
    ((hasMFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq h)) v

/-- Two pairs of coordinates are four coordinates. -/
private noncomputable def pairCoordinates :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl
      invFun := fun y => (!₂[y 0, y 1], !₂[y 2, y 3])
      left_inv := fun p => by ext i <;> fin_cases i <;> rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl }

/-- **Coordinates of space along an embedded surface with boundary.**  Near each of its points, a
smooth surface with boundary embedded in `ℝ⁴` is the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in smooth
coordinates, and its boundary is the line `y₀ = 0` there. -/
theorem exists_halfPlaneCoordinates (hj : IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ j) (x₀ : F) :
    ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      j x₀ ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source, q ∈ range j ↔ 0 ≤ ψ q 0 ∧ ψ q 2 = 0 ∧ ψ q 3 = 0) ∧
      ∀ x, j x ∈ ψ.source → ((𝓡∂ 2).IsBoundaryPoint x ↔ ψ (j x) 0 = 0) := by
  have h := hj.isImmersion.isImmersionAt x₀
  have hfd : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) × h.complement) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  have hfdC : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) h.complement)
      LinearMap.inr_injective
  have hdim : Module.finrank ℝ h.complement = 2 := by
    have h1 := h.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    omega
  let c : h.complement ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])
  let B : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (h.equiv.symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr c)).trans pairCoordinates
  have hval : ∀ z ∈ h.domChart.source,
      B (h.codChart (j z)) = !₂[(h.domChart z).1 0, (h.domChart z).1 1, 0, 0] := by
    intro z hz
    have hz' : z ∈ (h.domChart.extend (𝓡∂ 2)).source := by rwa [h.domChart.extend_source]
    have hmem : (h.domChart z).1 ∈ (h.domChart.extend (𝓡∂ 2)).target :=
      (h.domChart.extend (𝓡∂ 2)).map_source hz'
    have hw := h.writtenInCharts hmem
    have he : (h.domChart.extend (𝓡∂ 2)).symm (h.domChart z).1 = z :=
      (h.domChart.extend (𝓡∂ 2)).left_inv hz'
    rw [comp_apply, comp_apply, he] at hw
    rw [show h.codChart (j z) = h.equiv ((h.domChart z).1, 0) from hw]
    simp [B, pairCoordinates]
  obtain ⟨W, hW, hWe⟩ := hj.isEmbedding.isOpen_iff.1 h.domChart.open_source
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 h.domChart.open_target
  let ψ₀ := h.codChart.trans B.toHomeomorph.toOpenPartialHomeomorph
  have hs : IsOpen (W ∩ (ψ₀.source ∩ ψ₀ ⁻¹' ((fun y => !₂[y 0, y 1]) ⁻¹' O))) :=
    hW.inter (ψ₀.isOpen_inter_preimage (hO.preimage (by fun_prop)))
  have hsrc : ∀ {q}, q ∈ ψ₀.source ↔ q ∈ h.codChart.source := by simp [ψ₀]
  have hdom : ∀ {x}, j x ∈ W ↔ x ∈ h.domChart.source := fun {x} => by rw [← hWe]; rfl
  have hO' : ∀ u : EuclideanHalfSpace 2, u.1 ∈ O ↔ u ∈ h.domChart.target := fun u => by
    rw [← hOe]; rfl
  have heta : ∀ u : EuclideanSpace ℝ (Fin 2), !₂[u 0, u 1] = u := fun u => by
    ext i; fin_cases i <;> rfl
  refine ⟨ψ₀.restrOpen _ hs, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hsrc.2 h.mem_codChart_source, hdom.2 h.mem_domChart_source,
      hsrc.2 h.mem_codChart_source, ?_⟩
    show !₂[(B (h.codChart (j x₀))) 0, (B (h.codChart (j x₀))) 1] ∈ O
    rw [hval _ h.mem_domChart_source]
    show !₂[(h.domChart x₀).1 0, (h.domChart x₀).1 1] ∈ O
    rw [heta]
    exact (hO' _).2 (h.domChart.map_source h.mem_domChart_source)
  · exact B.contDiff.comp_contDiffOn ((contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)).mono fun q hq => hsrc.1 hq.1)
  · exact (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
      h.codChart_mem_maximalAtlas)).comp B.symm.contDiff.contDiffOn fun y hy => hy.1.2
  · rintro q ⟨hq, hqW, -, hqO⟩
    constructor
    · rintro ⟨z, rfl⟩
      show 0 ≤ B (h.codChart (j z)) 0 ∧ B (h.codChart (j z)) 2 = 0 ∧ B (h.codChart (j z)) 3 = 0
      rw [hval z (hdom.1 hqW)]
      exact ⟨(h.domChart z).2, rfl, rfl⟩
    · rintro ⟨h0, h2, h3⟩
      have ht : (⟨!₂[ψ₀ q 0, ψ₀ q 1], h0⟩ : EuclideanHalfSpace 2) ∈ h.domChart.target :=
        (hO' _).1 hqO
      have hz := h.domChart.map_target ht
      refine ⟨_, ψ₀.injOn (hsrc.2 (h.source_subset_preimage_source hz)) hq ?_⟩
      show B (h.codChart (j _)) = _
      rw [hval _ hz, h.domChart.right_inv ht]
      ext i
      fin_cases i
      exacts [rfl, rfl, h2.symm, h3.symm]
  · rintro x ⟨-, hxW, -⟩
    rw [AdditionalLemmas.isBoundaryPoint_iff_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      (hdom.1 hxW)]
    show _ ↔ B (h.codChart (j x)) 0 = 0
    rw [hval _ (hdom.1 hxW)]
    rfl

/-- A chart of space that flattens a region and a surface near a point restricts to a chart that
flattens them in all of its domain. -/
theorem exists_adaptedChart_of_eventually
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
    {p : EuclideanSpace ℝ (Fin 4)} {B S : Set (EuclideanSpace ℝ (Fin 4))} (hp : p ∈ φ.source)
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hB : ∀ᶠ q in 𝓝 p, 0 ≤ φ q 0 ↔ q ∈ B)
    (hS : ∀ᶠ q in 𝓝 p, 0 ≤ φ q 0 ∧ φ q 2 = 0 ∧ φ q 3 = 0 ↔ q ∈ S) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (hB.and hS)
  exact ⟨φ.restrOpen N hNo, ⟨hp, hpN⟩, hφ.mono inter_subset_left, hφ'.mono inter_subset_left,
    OpenPartialHomeomorph.IsImage.image_eq fun q hq => (hN q hq.2).1,
    OpenPartialHomeomorph.IsImage.image_eq fun q hq => (hN q hq.2).2⟩

/-- At an interior point inside the ball, an embedded surface has an adapted chart. -/
theorem exists_adaptedChart_of_norm_lt (hj : IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ j) {x₀ : F}
    (hx₀ : ¬ (𝓡∂ 2).IsBoundaryPoint x₀) (hlt : ‖j x₀‖ < 1) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      j x₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ range j) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨ψ, hp, hψ, hψ', hr, hb⟩ := exists_halfPlaneCoordinates hj x₀
  have h0 : 0 < ψ (j x₀) 0 := ((hr _ hp).1 ⟨x₀, rfl⟩).1.lt_of_ne fun h => hx₀ ((hb x₀ hp).2 h.symm)
  refine exists_adaptedChart_of_eventually hp hψ hψ' ?_ ?_
  · have hc : ContinuousAt (fun q => ψ q 0) (j x₀) :=
      (EuclideanSpace.proj (0 : Fin 4) : _ →L[ℝ] ℝ).continuous.continuousAt.comp
        (ψ.continuousAt hp)
    filter_upwards [hc.eventually_const_lt h0, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)]
      with q h1 h2
    exact iff_of_true h1.le (ball_subset_closedBall h2)
  · filter_upwards [ψ.open_source.mem_nhds hp] with q hq
    exact (hr q hq).symm

/-- At a boundary point where it leaves the ball transversally, an embedded surface in the ball
whose boundary is its part on the sphere has an adapted chart. -/
theorem exists_adaptedChart_of_norm_eq (hj : IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ j)
    (hle : ∀ x, ‖j x‖ ≤ 1) (hb : ∀ x, ‖j x‖ = 1 ↔ (𝓡∂ 2).IsBoundaryPoint x) {x₀ : F}
    (hx₀ : ‖j x₀‖ = 1) {v : TangentSpace (𝓡∂ 2) x₀}
    (hv : ⟪j x₀, (mfderiv (𝓡∂ 2) (𝓡 4) j x₀ v : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      j x₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ range j) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨ψ, hp, hψ, hψ', hr, hbd⟩ := exists_halfPlaneCoordinates hj x₀
  have hψat : ∀ q ∈ ψ.source, HasFDerivAt ψ (fderiv ℝ ψ q) q := fun q hq =>
    ((hψ.contDiffAt (ψ.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hψat' : ∀ y ∈ ψ.target, HasFDerivAt ψ.symm (fderiv ℝ ψ.symm y) y := fun y hy =>
    ((hψ'.contDiffAt (ψ.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  set p := j x₀ with hpdef
  set y₀ := ψ p with hy₀def
  have hy₀ : y₀ ∈ ψ.target := ψ.map_source hp
  have hpy : ψ.symm y₀ = p := ψ.left_inv hp
  set D := fderiv ℝ ψ p with hDdef
  set T := fderiv ℝ ψ.symm y₀ with hTdef
  have hTD : ∀ w, T (D w) = w := fderiv_symm_apply_fderiv hψ hψ' hp
  -- the half-plane lies in the ball, and its edge on the sphere
  have hin : ∀ y ∈ ψ.target, 0 ≤ y 0 → y 2 = 0 → y 3 = 0 →
      ‖ψ.symm y‖ ≤ 1 ∧ (y 0 = 0 → ‖ψ.symm y‖ = 1) := by
    intro y hy h0 h2 h3
    obtain ⟨x, hx⟩ := (hr _ (ψ.map_target hy)).2 (by rw [ψ.right_inv hy]; exact ⟨h0, h2, h3⟩)
    refine ⟨hx ▸ hle x, fun h => ?_⟩
    rw [← hx]
    refine (hb x).2 ((hbd x (hx ▸ ψ.map_target hy)).2 ?_)
    rw [hx, ψ.right_inv hy, h]
  -- the square of the norm along lines through the point
  have hline : ∀ e : EuclideanSpace ℝ (Fin 4), HasDerivAt (fun t : ℝ => ‖ψ.symm (y₀ + t • e)‖ ^ 2)
      (2 * ⟪p, T e⟫_ℝ) 0 := by
    intro e
    have h1 : HasDerivAt (fun t : ℝ => y₀ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y₀
    have h2 := ((hψat' y₀ hy₀).comp_hasDerivAt_of_eq 0 h1 (by simp)).norm_sq
    simpa [hpy] using h2
  have hmem : ∀ e : EuclideanSpace ℝ (Fin 4), ∀ᶠ t : ℝ in 𝓝 0, y₀ + t • e ∈ ψ.target := by
    intro e
    have hc : ContinuousAt (fun t : ℝ => y₀ + t • e) 0 := by fun_prop
    exact hc.eventually_mem (ψ.open_target.mem_nhds (by simpa using hy₀))
  obtain ⟨h00, h02, h03⟩ : y₀ 0 = 0 ∧ y₀ 2 = 0 ∧ y₀ 3 = 0 :=
    ⟨(hbd x₀ hp).1 ((hb x₀).1 hx₀), ((hr p hp).1 ⟨x₀, rfl⟩).2⟩
  set e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1 with he₁
  -- the edge is tangent to the sphere
  have htan : ⟪p, T e₁⟫_ℝ = 0 := by
    have h1 : (fun _ => (1 : ℝ)) =ᶠ[𝓝 0] fun t : ℝ => ‖ψ.symm (y₀ + t • e₁)‖ ^ 2 := by
      filter_upwards [hmem e₁] with t ht
      have h2 := (hin _ ht (by simp [he₁, h00]) (by simp [he₁, h02]) (by simp [he₁, h03])).2
        (by simp [he₁, h00])
      rw [h2, one_pow]
    have h3 := ((hline e₁).congr_of_eventuallyEq h1).unique (hasDerivAt_const 0 (1 : ℝ))
    linarith
  -- the half-plane enters the ball
  have hneg : ⟪p, T e₀⟫_ℝ ≤ 0 := by
    have h := (hline e₀).neg.nonneg_of_eventually_le_nhdsGT (by
      filter_upwards [(hmem e₀).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have h1 := (hin _ ht (by simpa [he₀, h00] using (mem_Ioi.1 ht0).le) (by simp [he₀, h02])
        (by simp [he₀, h03])).1
      have h2 : ‖ψ.symm (y₀ + t • e₀)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
      simpa [hpy, hx₀] using h2)
    linarith
  have hne : ⟪p, T e₀⟫_ℝ ≠ 0 := by
    intro h0
    apply hv
    set w : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡∂ 2) (𝓡 4) j x₀ v with hw
    have hcoord : ∀ i, (∀ q ∈ ψ.source, q ∈ range j → ψ q i = 0) → D w i = 0 := fun i hi =>
      fderiv_mfderiv_apply_eq_zero ((hj.contMDiff x₀).mdifferentiableAt (by simp))
        (hψat p hp).differentiableAt (by
          filter_upwards [hj.contMDiff.continuous.continuousAt.preimage_mem_nhds
            (ψ.open_source.mem_nhds hp)] with x hx using hi _ hx ⟨x, rfl⟩) v
    have hsum : D w = D w 0 • e₀ + D w 1 • e₁ := by
      ext i
      fin_cases i
      · simp [he₀, he₁]
      · simp [he₀, he₁]
      · simpa [he₀, he₁] using hcoord 2 fun q hq hq' => ((hr q hq).1 hq').2.1
      · simpa [he₀, he₁] using hcoord 3 fun q hq hq' => ((hr q hq).1 hq').2.2
    rw [← hTD w, hsum, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
      inner_smul_right, h0, htan, mul_zero, mul_zero, add_zero]
  -- near the point, the plane leaves the ball at the edge of the half-plane
  have hout : ∀ᶠ y in 𝓝 y₀, y 2 = 0 → y 3 = 0 → ‖ψ.symm y‖ ≤ 1 → 0 ≤ y 0 := by
    have hG : ∀ᶠ y in 𝓝 y₀, y ∈ ψ.target ∧ ⟪ψ.symm y, fderiv ℝ ψ.symm y e₀⟫_ℝ < 0 := by
      refine (ψ.open_target.eventually_mem hy₀).and ?_
      have hc : ContinuousAt (fun y => ⟪ψ.symm y, fderiv ℝ ψ.symm y e₀⟫_ℝ) y₀ :=
        (ψ.symm.continuousAt hy₀).inner (((hψ'.continuousOn_fderiv_of_isOpen ψ.open_target
          (by simp)).continuousAt (ψ.open_target.mem_nhds hy₀)).clm_apply continuousAt_const)
      refine hc.eventually_lt_const ?_
      show ⟪ψ.symm y₀, T e₀⟫_ℝ < 0
      rw [hpy]
      exact hneg.lt_of_ne hne
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hG
    filter_upwards [ball_mem_nhds y₀ hε] with y hy h2 h3 h1
    by_contra hlt
    rw [not_le] at hlt
    have hy' : y - y 0 • e₀ ∈ ball y₀ ε := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      refine lt_of_le_of_lt ?_ hy
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      fin_cases i <;> simp [he₀, h00, sq_nonneg]
    obtain ⟨z, hz, hzR⟩ := domain_mvt (f := fun y => ‖ψ.symm y‖ ^ 2) (s := ball y₀ ε)
      (fun z hz => (hψat' z (hball z hz).1).norm_sq.hasFDerivWithinAt) (convex_ball _ _) hy hy'
    have hzG := (hball z ((convex_ball y₀ ε).segment_subset hy hy' hz)).2
    have h4 := (hin _ (hball _ hy').1 (by simp [he₀]) (by simp [he₀, h2]) (by simp [he₀, h3])).2
      (by simp [he₀])
    have h5 : ‖ψ.symm y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    rw [h4, sub_sub_cancel_left, map_neg, map_smul] at hzR
    have h6 : (2 • (innerSL ℝ (ψ.symm z)).comp (fderiv ℝ ψ.symm z)) e₀ =
      2 * ⟪ψ.symm z, fderiv ℝ ψ.symm z e₀⟫_ℝ := by simp
    rw [h6, smul_eq_mul] at hzR
    nlinarith
  -- replace the first coordinate by the distance to the sphere
  let Φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q =>
    ψ q + (1 - ‖q‖ ^ 2 - ψ q 0) • e₀
  let π₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hΦ : ContDiffOn ℝ ∞ Φ ψ.source :=
    hψ.add (((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn.sub
      (π₀.contDiff.comp_contDiffOn hψ)).smul contDiffOn_const)
  let M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    D + (-(2 • innerSL ℝ p) - π₀.comp D).smulRight e₀
  have hM : HasFDerivAt Φ M p :=
    (hψat p hp).add ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1).sub
      (π₀.hasFDerivAt.comp p (hψat p hp))).smul_const e₀)
  have hMi : Injective M := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hMu : ∀ i, (D u + (-(2 * ⟪p, u⟫_ℝ) - D u 0) • e₀) i = 0 := fun i => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) hu
      simpa [M, π₀] using this
    have h0 : ⟪p, u⟫_ℝ = 0 := by simpa [he₀] using hMu 0
    have hDu : D u = D u 0 • e₀ := by
      ext i
      fin_cases i
      · simp [he₀]
      · simpa [he₀] using hMu 1
      · simpa [he₀] using hMu 2
      · simpa [he₀] using hMu 3
    rw [← hTD u, hDu, map_smul, inner_smul_right, mul_eq_zero, or_iff_left hne] at h0
    rw [← hTD u, hDu, h0, zero_smul, map_zero]
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo M.toLinearMap hMi).toContinuousLinearEquiv
  have hA : HasFDerivAt Φ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p := hM
  obtain ⟨φ, hpφ, -, hφΦ, hφ, hφ'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn ψ.open_source hp hΦ hA
  have h0 : ∀ q, 0 ≤ φ q 0 ↔ ‖q‖ ≤ 1 := fun q => by
    rw [hφΦ, ← sq_le_one_iff₀ (norm_nonneg q), ← sub_nonneg]
    simp [Φ, he₀]
  have h2 : ∀ q, φ q 2 = ψ q 2 := fun q => by rw [hφΦ]; simp [Φ, he₀]
  have h3 : ∀ q, φ q 3 = ψ q 3 := fun q => by rw [hφΦ]; simp [Φ, he₀]
  refine exists_adaptedChart_of_eventually hpφ hφ hφ' (Eventually.of_forall fun q => by
    rw [h0, mem_closedBall_zero_iff]) ?_
  filter_upwards [ψ.open_source.mem_nhds hp, (ψ.continuousAt hp).eventually hout] with q hq hq'
  rw [h0, h2, h3, hr q hq]
  rw [ψ.left_inv hq] at hq'
  constructor
  · rintro ⟨hn, hq2, hq3⟩
    exact ⟨hq' hq2 hq3 hn, hq2, hq3⟩
  · rintro ⟨hq0, hq2, hq3⟩
    have hn := (hin _ (ψ.map_source hq) hq0 hq2 hq3).1
    rw [ψ.left_inv hq] at hn
    exact ⟨hn, hq2, hq3⟩

end Embedding

/-- **Flattened surfaces are embedded surfaces.**  A compact set with charts of space that flatten
the ball and the set is a smooth surface with boundary.  It is embedded in the ball by the
inclusion, its boundary is its part on the sphere, and it is nowhere tangent to the sphere. -/
theorem exists_chartedSpace_of_adaptedChart {S : Set (EuclideanSpace ℝ (Fin 4))} [CompactSpace S]
    (hS : ∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) S,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ S ∧
      IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ (Subtype.val : S → EuclideanSpace ℝ (Fin 4)) ∧
      (∀ x : S, ‖(x : EuclideanSpace ℝ (Fin 4))‖ ≤ 1) ∧
      (∀ x : S, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ x ∈ (𝓡∂ 2).boundary S) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, ∃ v : TangentSpace (𝓡∂ 2) x, ⟪(x : EuclideanSpace ℝ (Fin 4)),
        (mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : S → EuclideanSpace ℝ (Fin 4)) x v :
          EuclideanSpace ℝ (Fin 4))⟫_ℝ ≠ 0 := by
  choose Φ hmem hsm hsm' hball hplane using hS
  have hcharts : ∀ x : S, ∃ e : Manifold.HalfPlaneChart flatPlaneIncl flatPlaneProj S x,
      (flatPlaneProj (e.toFlat x) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ sphere 0 1) :=
    fun x => ⟨⟨Φ x x.2, hmem x x.2, hsm x x.2, hsm' x x.2, flatPlaneProj_flatPlaneIncl, by
        rw [hplane x x.2]
        congr 1
        ext y
        change (0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0) ↔
          (flatPlaneIncl (flatPlaneProj y) = y ∧ 0 ≤ flatPlaneProj y 0)
        rw [flatPlaneIncl_flatPlaneProj_eq_iff, flatPlaneProj_apply_zero]
        tauto⟩, by
        rw [flatPlaneProj_apply_zero, mem_sphere_zero_iff_norm]
        exact IsSlice.apply_zero_eq_iff (hball x x.2) (hmem x x.2)⟩
  obtain ⟨cs, hmf, hdom, hinj, hbd⟩ := exists_chartedSpace_of_halfPlaneChart hcharts
  let _ := cs
  have hcoord : ∀ x : S, ∀ y : S, (y : EuclideanSpace ℝ (Fin 4)) ∈ (Φ x x.2).source →
      0 ≤ Φ x x.2 y 0 ∧ Φ x x.2 y 2 = 0 ∧ Φ x x.2 y 3 = 0 := fun x y hy =>
    ((hplane x x.2).le ⟨y, ⟨hy, y.2⟩, rfl⟩).2
  refine ⟨cs, hmf, HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hdom.contMDiff
    Subtype.val_injective hinj, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨z, ⟨hz, hzb⟩, e⟩ := (hball x x.2).ge
      ⟨(Φ x x.2).map_source (hmem x x.2), (hcoord x x (hmem x x.2)).1⟩
    rw [← (Φ x x.2).injOn hz (hmem x x.2) e]
    exact mem_closedBall_zero_iff.1 hzb
  · rw [hbd, mem_preimage, mem_sphere_zero_iff_norm]
  · rw [hbd] at hx
    by_contra hcon
    push Not at hcon
    set φ := Φ x x.2
    have hφ : DifferentiableAt ℝ φ x :=
      ((hsm x x.2).contDiffAt (φ.open_source.mem_nhds (hmem x x.2))).differentiableAt (by simp)
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡∂ 2) (𝓡 4) (Subtype.val : S → EuclideanSpace ℝ (Fin 4)) x
    have h0 : ∀ v, fderiv ℝ φ x (J v) 0 = 0 := fun v =>
      fderiv_chart_apply_zero_eq_zero_of_inner_eq_zero (hmem x x.2) hx hφ (hball x x.2) (hcon v)
    have hi : ∀ i, (∀ y : S, (y : EuclideanSpace ℝ (Fin 4)) ∈ φ.source → φ y i = 0) →
        ∀ v, fderiv ℝ φ x (J v) i = 0 := fun i hi =>
      fderiv_mfderiv_apply_eq_zero ((hdom.contMDiff x).mdifferentiableAt (by simp)) hφ (by
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (φ.open_source.mem_nhds (hmem x x.2))] with y hy using hi y hy)
    let l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
        ((fderiv ℝ φ x).comp J)).toLinearMap
    have hl : Injective l := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : fderiv ℝ φ x (J v) = 0 := by
        ext i
        fin_cases i
        · exact h0 v
        · exact hv
        · exact hi 2 (fun y hy => (hcoord x y hy).2.1) v
        · exact hi 3 (fun y hy => (hcoord x y hy).2.2) v
      have h2 := fderiv_symm_apply_fderiv (hsm x x.2) (hsm' x x.2) (hmem x x.2) (J v)
      rw [h1, map_zero] at h2
      exact (injective_iff_map_eq_zero J).1 (hinj x) v h2.symm
    simpa using LinearMap.finrank_le_finrank_of_injective hl

/-- **Slice surfaces are properly embedded surfaces.**  A slice surface of genus `g` of the knot
`K` is the image of a smooth embedding `j` of a compact connected orientable surface `F` of genus
`g` with one boundary circle in the closed unit ball of `ℝ⁴`, where only the boundary of `F` goes
to the unit sphere, which `j` meets transversally there, and the boundary of `F` goes onto `K`. -/
theorem isSliceSurface_iff_exists_isSmoothEmbedding
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} :
    IsSliceSurface K S g ↔ ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
      (j : F → EuclideanSpace ℝ (Fin 4)),
      Surface.IsOfType F g 1 0 ∧ IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ j ∧ (∀ x, ‖j x‖ ≤ 1) ∧
      (∀ x, ‖j x‖ = 1 ↔ x ∈ (𝓡∂ 2).boundary F) ∧
      (∀ x ∈ (𝓡∂ 2).boundary F, ∃ v : TangentSpace (𝓡∂ 2) x,
        ⟪j x, (mfderiv (𝓡∂ 2) (𝓡 4) j x v : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≠ 0) ∧
      range j = S ∧ j '' (𝓡∂ 2).boundary F = Subtype.val '' K.carrier := by
  constructor
  · rintro ⟨hS, hK, hg⟩
    have := hg.compactSpace
    obtain ⟨cs, hm, hj, hle, hb, ht⟩ := exists_chartedSpace_of_adaptedChart hS
    refine ⟨S, inferInstance, cs, hm, Subtype.val, hg, hj, hle, hb, ht, Subtype.range_coe, ?_⟩
    rw [← hK]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, mem_sphere_zero_iff_norm.2 ((hb x).2 hx)⟩
    · rintro ⟨hq, hq1⟩
      exact ⟨⟨q, hq⟩, (hb ⟨q, hq⟩).1 (mem_sphere_zero_iff_norm.1 hq1), rfl⟩
  · rintro ⟨F, _, _, _, j, hg, hj, hle, hb, ht, rfl, hK⟩
    refine ⟨?_, ?_, hg.of_homeomorph hj.isEmbedding.toHomeomorph⟩
    · rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ (𝓡∂ 2).boundary F
      · obtain ⟨v, hv⟩ := ht x hx
        exact exists_adaptedChart_of_norm_eq hj hle hb ((hb x).2 hx) hv
      · exact exists_adaptedChart_of_norm_lt hj hx ((hle x).lt_of_ne fun h => hx ((hb x).1 h))
    · rw [← hK]
      ext q
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, (hb x).1 (mem_sphere_zero_iff_norm.1 hx), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, mem_sphere_zero_iff_norm.2 ((hb x).2 hx)⟩

/-- **The four-ball genus of a knot is the least genus of a surface that it bounds in the ball**:
the least `g` for which a compact connected orientable surface `F` of genus `g` with one boundary
circle has a smooth embedding in the closed unit ball that is proper and transverse to the sphere
and carries the boundary of `F` onto the knot.  Such surfaces exist for every knot. -/
theorem isLeast_fourBallGenus_isSmoothEmbedding
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsLeast {g | ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
      (j : F → EuclideanSpace ℝ (Fin 4)),
      Surface.IsOfType F g 1 0 ∧ IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ j ∧ (∀ x, ‖j x‖ ≤ 1) ∧
      (∀ x, ‖j x‖ = 1 ↔ x ∈ (𝓡∂ 2).boundary F) ∧
      (∀ x ∈ (𝓡∂ 2).boundary F, ∃ v : TangentSpace (𝓡∂ 2) x,
        ⟪j x, (mfderiv (𝓡∂ 2) (𝓡 4) j x v : EuclideanSpace ℝ (Fin 4))⟫_ℝ ≠ 0) ∧
      j '' (𝓡∂ 2).boundary F = Subtype.val '' K.carrier} (fourBallGenus K) := by
  obtain ⟨S, g, hS⟩ := exists_isSliceSurface K
  obtain ⟨T, hT⟩ : ∃ T, IsSliceSurface K T (fourBallGenus K) :=
    Nat.sInf_mem (s := {g | ∃ S, IsSurfaceInBall K S g}) ⟨g, S, hS⟩
  obtain ⟨F, _, _, hm, j, h1, h2, h3, h4, h5, -, h6⟩ :=
    isSliceSurface_iff_exists_isSmoothEmbedding.1 hT
  refine ⟨⟨F, _, _, hm, j, h1, h2, h3, h4, h5, h6⟩, ?_⟩
  rintro g' ⟨F', _, _, hm', j', h1, h2, h3, h4, h5, h6⟩
  exact Nat.sInf_le ⟨range j', isSliceSurface_iff_exists_isSmoothEmbedding.2
    ⟨F', _, _, hm', j', h1, h2, h3, h4, h5, rfl, h6⟩⟩

end Knot
