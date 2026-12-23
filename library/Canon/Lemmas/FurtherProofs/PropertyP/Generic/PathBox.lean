/-
The box of a family of paths as a part of the manifold: functions carried to the manifold, their
derivatives, and the volume.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily

/-!
# The box of a family of paths

The coordinates of a family of paths map its box diffeomorphically to an open part of the manifold.
A smooth function with compact support in the box is so carried to a smooth function on the
manifold, and the derivatives along the frame are carried along.

## Main definitions

* `FurtherProofs.PropertyP.PathFamily.push γ f`: the function carried to the manifold.
* `FurtherProofs.PropertyP.PathFamily.boxDeriv γ k f`: the derivative along the field `k`.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_partialDiffeomorph`: the diffeomorphism.
* `FurtherProofs.PropertyP.PathFamily.contMDiff_push`,
  `FurtherProofs.PropertyP.PathFamily.frameDeriv_push`: smoothness and derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace PathFamily

variable (γ : PathFamily e G)

theorem box_subset_domain : γ.box ⊆ γ.domain := fun p hp => by
  simpa [γ.path_zero] using γ.add_path_mem (subset_closure hp) (s := 0) ⟨le_rfl, zero_le_one⟩

theorem injOn_coord_box : InjOn γ.coord γ.box := by
  simpa [γ.path_zero] using γ.injOn_coord (s := 0) ⟨le_rfl, zero_le_one⟩

/-- The vector of the coordinates which goes to the field `k` of the frame. -/
theorem mfderiv_coord_inv {p : Fin 4 → ℝ} (hp : p ∈ γ.domain) (k : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord p ((γ.matrix p)⁻¹ k) = e k (γ.coord p) :=
  map_inv_row_eq (D := (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord p).toLinearMap)
    (γ.det_matrix_ne_zero p) (γ.mfderiv_coord hp) k

/-- The differential of the coordinates is bijective where the matrix describes them. -/
theorem bijective_mfderiv_coord [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    {p : Fin 4 → ℝ} (hp : p ∈ γ.domain) :
    Function.Bijective (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord p) :=
  bijective_of_matrix (D := (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord p).toLinearMap)
    (he.toBasisAt (mem_univ (γ.coord p))) (γ.det_matrix_ne_zero p) fun i => by
      simp only [he.toBasisAt_coe]
      exact γ.mfderiv_coord hp i

/-- The inverse matrix is smooth. -/
theorem contDiff_inv_matrix (k : Fin 4) : ContDiff ℝ ∞ fun p => (γ.matrix p)⁻¹ k :=
  contDiff_pi.2 fun i => contDiffOn_univ.1 (contDiffOn_matrix_inv_apply
    (fun i j => (γ.contDiff_matrix i j).contDiffOn) (fun p _ => γ.det_matrix_ne_zero p) k i)

section Push

variable {V : Type*} [Zero V]

/-- A function on the box carried to the manifold, zero elsewhere. -/
def push (f : (Fin 4 → ℝ) → V) : M → V :=
  Function.extend (γ.box.domRestrict γ.coord) (γ.box.domRestrict f) 0

theorem push_coord (f : (Fin 4 → ℝ) → V) {p : Fin 4 → ℝ} (hp : p ∈ γ.box) :
    γ.push f (γ.coord p) = f p :=
  (injOn_iff_injective.1 γ.injOn_coord_box).extend_apply (γ.box.domRestrict f) 0 ⟨p, hp⟩

theorem push_eq_zero (f : (Fin 4 → ℝ) → V) {x : M} (hx : x ∉ γ.coord '' γ.box) :
    γ.push f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, p.2, hp⟩

end Push

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The coordinates as a diffeomorphism of the box to its image. -/
theorem exists_partialDiffeomorph (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, Fin 4 → ℝ) I (Fin 4 → ℝ) M ∞,
      Φ.source = γ.box ∧ Φ.target = γ.coord '' γ.box ∧ (Φ : (Fin 4 → ℝ) → M) = γ.coord := by
  have := FiniteDimensional.complete ℝ E
  exact exists_partialDiffeomorph_of_injOn (fun p hp => isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun q => γ.contMDiff_coord q)
    (γ.bijective_mfderiv_coord he (γ.box_subset_domain hp))) γ.injOn_coord_box γ.isOpen_box

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth function with compact support in the box. -/
structure IsBoxFunction (f : (Fin 4 → ℝ) → V) : Prop where
  contDiff : ContDiff ℝ ∞ f
  hasCompactSupport : HasCompactSupport f
  tsupport_subset : tsupport f ⊆ γ.box

/-- The derivative of a function on the box along the field `k` of the frame. -/
def boxDeriv (k : Fin 4) (f : (Fin 4 → ℝ) → V) (p : Fin 4 → ℝ) : V :=
  fderiv ℝ f p ((γ.matrix p)⁻¹ k)

variable {γ} [T2Space M] {f : (Fin 4 → ℝ) → V}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NormedSpace ℝ V] in
/-- Off the image of the support the function on the manifold vanishes near each point. -/
theorem push_eventuallyEq_zero (hc : HasCompactSupport f) (hf : tsupport f ⊆ γ.box) {x : M}
    (hx : x ∉ γ.coord '' γ.box) : γ.push f =ᶠ[𝓝 x] 0 := by
  have hK : IsClosed (γ.coord '' tsupport f) :=
    (hc.isCompact.image γ.contMDiff_coord.continuous).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_mono hf h)] with y hy
  by_cases h : y ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := h
    rw [γ.push_coord f hp]
    exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨p, h, rfl⟩
  · exact γ.push_eq_zero f h

/-- **Functions on the box become smooth functions on the manifold.** -/
theorem contMDiff_push (he : IsLocalFrameOn I E ∞ e univ) (hf : γ.IsBoxFunction f) :
    ContMDiff I 𝓘(ℝ, V) ∞ (γ.push f) := fun x => by
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨Φ, hs, ht, hΦ⟩ := γ.exists_partialDiffeomorph he
    have h1 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => f (Φ.invFun y)) x :=
      hf.contDiff.contMDiff.contMDiffAt.comp x
        (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (ht ▸ hx)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds (ht ▸ hx)] with y hy
    have h2 : γ.coord (Φ.invFun y) = y := hΦ ▸ Φ.right_inv hy
    conv_lhs => rw [← h2]
    exact γ.push_coord f (hs ▸ Φ.map_target hy)
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (push_eventuallyEq_zero hf.hasCompactSupport hf.tsupport_subset hx)

/-- **Derivatives along the frame.** -/
theorem frameDeriv_push (he : IsLocalFrameOn I E ∞ e univ) (hf : γ.IsBoxFunction f) (k : Fin 4) :
    frameDeriv e k (γ.push f) = γ.push (γ.boxDeriv k f) := by
  funext x
  by_cases hx : x ∈ γ.coord '' γ.box
  · obtain ⟨p, hp, rfl⟩ := hx
    have h1 : (fun q => γ.push f (γ.coord q)) =ᶠ[𝓝 p] f := by
      filter_upwards [γ.isOpen_box.mem_nhds hp] with q hq using γ.push_coord f hq
    have h2 : MDifferentiableAt I 𝓘(ℝ, V) (γ.push f) (γ.coord p) :=
      (contMDiff_push he hf).mdifferentiableAt (by simp)
    obtain ⟨D, hD, hDk⟩ : ∃ D : (Fin 4 → ℝ) →L[ℝ] V,
        HasFDerivAt (fun q => γ.push f (γ.coord q)) D p ∧
          D ((γ.matrix p)⁻¹ k) = frameDeriv e k (γ.push f) (γ.coord p) :=
      ⟨_, (h2.hasMFDerivAt.comp p
          ((γ.contMDiff_coord p).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt,
        congrArg (mfderiv I 𝓘(ℝ, V) (γ.push f) (γ.coord p))
          (γ.mfderiv_coord_inv (γ.box_subset_domain hp) k)⟩
    rw [γ.push_coord _ hp, boxDeriv, ← hDk, (hD.congr_of_eventuallyEq h1.symm).fderiv]
  · have h1 := push_eventuallyEq_zero hf.hasCompactSupport hf.tsupport_subset hx
    rw [γ.push_eq_zero _ hx, frameDeriv, h1.mfderiv_eq]
    exact frameDeriv_fun_const e k (0 : V) x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Derivatives of functions on the box are functions on the box. -/
theorem IsBoxFunction.boxDeriv (hf : γ.IsBoxFunction f) (k : Fin 4) :
    γ.IsBoxFunction (γ.boxDeriv k f) := by
  have hs : Function.support (γ.boxDeriv k f) ⊆ Function.support (fderiv ℝ f) := fun p hp h => by
    simp [PathFamily.boxDeriv, h] at hp
  exact ⟨(hf.contDiff.fderiv_right (by simp)).clm_apply (γ.contDiff_inv_matrix k),
    (hf.hasCompactSupport.fderiv ℝ).mono hs,
    ((closure_mono hs).trans (tsupport_fderiv_subset ℝ)).trans hf.tsupport_subset⟩

end PathFamily

end FurtherProofs.PropertyP
