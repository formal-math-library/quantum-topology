/-
Frames of a three-manifold which are constant near a loop of a layer.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.BoxDensity
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RetractFrame

/-!
# The frame near a layer

A layer of loops in a three-manifold is the product of a circle and a rectangle.  If the manifold
has a frame and the loop in the middle of the layer is a retract, then it has a frame which consists
of the coordinate fields of the layer near this loop.

## Main definitions and results

* `FurtherProofs.PropertyP.IsLayer φ`: layers of loops.
* `FurtherProofs.PropertyP.IsLayer.exists_frame`: the frame.
-/

open Set Filter Topology Real Manifold.ClosedBall
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}

/-- A frame with the orientation of an oriented frame. -/
def orientedFrame (e : OrientedFrame o)
    {f : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (h : ∀ x, frameVectors e.isFrame f x ∈ PositiveFrames 3) : OrientedFrame o where
  toFun := f
  isFrame := hf
  positive x := by
    rw [← e.positive x, Module.Basis.orientation_reindex, Module.Basis.orientation_reindex]
    refine congrArg _ (((e.isFrame.toBasisAt (mem_univ x)).orientation_eq_iff_det_pos _).2 ?_).symm
    refine lt_of_lt_of_eq (h x) ?_
    rw [Module.Basis.det_apply, Module.Basis.det_apply]
    refine congrArg Matrix.det ?_
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply, IsLocalFrameOn.toBasisAt_coe]
    exact e.isFrame.coeff_apply_of_mem (mem_univ x) (fun x => f j x) i

/-- A frame is positive in an orientation. -/
theorem exists_orientedFrame {f : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ (o : Manifold.Orientation (𝓡 3) N) (e : OrientedFrame o), e.toFun = f :=
  ⟨⟨_, Manifold.Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
    (fun y => hf.toBasisAt (mem_univ y)) fun i => by
      simp only [IsLocalFrameOn.toBasisAt_coe]
      exact (contMDiffOn_univ.1 (hf.contMDiffOn i)).continuous⟩, ⟨f, hf, fun _ => rfl⟩, rfl⟩

/-! ### Layers -/

/-- The interior of the rectangle times the line. -/
def layerDomain : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  {t | t.2 0 ∈ Ioo 0 1 ∧ t.2 1 ∈ Ioo (-(1 / 2)) (1 / 2)}

theorem isOpen_layerDomain : IsOpen layerDomain :=
  (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

theorem convex_layerDomain : Convex ℝ layerDomain := by
  have h : ∀ i, IsLinearMap ℝ fun t : ℝ × EuclideanSpace ℝ (Fin 2) => t.2 i := fun i =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ((convex_Ioo 0 1).is_linear_preimage (h 0)).inter
    ((convex_Ioo _ _).is_linear_preimage (h 1))

/-- The map `φ` is periodic in the first variable, and coordinates up to this over the interior of
the rectangle. -/
structure IsLayer (φ : ℝ × EuclideanSpace ℝ (Fin 2) → N) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ
  isLocalDiffeomorphAt (t : ℝ × EuclideanSpace ℝ (Fin 2)) : t ∈ layerDomain →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ t
  apply_add (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (m : ℤ) : φ (p + m * (2 * π), w) = φ (p, w)
  eq_of_apply_eq (t t' : ℝ × EuclideanSpace ℝ (Fin 2)) : t ∈ layerDomain → t' ∈ layerDomain →
    φ t = φ t' → t.2 = t'.2 ∧ ∃ m : ℤ, t.1 = t'.1 + m * (2 * π)

variable {φ : ℝ × EuclideanSpace ℝ (Fin 2) → N}

namespace IsLayer

variable (h : IsLayer φ)
include h

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential is periodic. -/
theorem mfderiv_add (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (p + m * (2 * π), w) v :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (p, w) v := by
  let τ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) := fun t =>
    (t.1 + m * (2 * π), t.2)
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (p, w))).add_const (m * (2 * π))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, w)))
  have h2 := ((h.contMDiff (τ (p, w))).mdifferentiableAt (by simp)).hasMFDerivAt.comp (p, w)
    h1.hasMFDerivAt
  have h3 : φ ∘ τ = φ := funext fun t => h.apply_add t.1 t.2 m
  rw [h3] at h2
  exact (DFunLike.congr_fun h2.mfderiv v).symm

/-- The coordinate fields of the layer. -/
theorem exists_field (k : Fin 3) : ∃ f : (x : N) → TangentSpace (𝓡 3) x,
    (∀ t ∈ layerDomain, f (φ t) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t (layerVec k)) ∧
    ∀ t ∈ layerDomain, ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, f x⟩ : TangentBundle (𝓡 3) N)) (φ t) := by
  refine exists_descend_field isOpen_layerDomain h.isLocalDiffeomorphAt (v := fun _ => layerVec k)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) ?_
  rintro ⟨p, w⟩ ht ⟨p', w'⟩ ht' he
  obtain ⟨h1, m, hm⟩ := h.eq_of_apply_eq _ _ ht ht' he
  obtain rfl : w = w' := h1
  obtain rfl : p = p' + m * (2 * π) := hm
  exact h.mfderiv_add p' w m _

/-- **The frame near a layer.**  Let the loop in the middle of the layer be the set of the fixed
points of a map of the manifold to it.  If the manifold has an oriented frame, then it has one which
consists of the coordinate fields of the layer near this loop, up to the order of the last two. -/
theorem exists_frame [T2Space N] [CompactSpace N] (e : OrientedFrame o) {r : N → N}
    (hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r) (hr1 : ∀ x, ∃ p : ℝ, r x = φ (p, !₂[1 / 2, 0]))
    (hr2 : ∀ p : ℝ, r (φ (p, !₂[1 / 2, 0])) = φ (p, !₂[1 / 2, 0])) :
    ∃ (e' : OrientedFrame o) (σ : Equiv.Perm (Fin 3)), σ 0 = 0 ∧
      ∀ᶠ w in 𝓝 !₂[(1 / 2 : ℝ), 0], ∀ p i, e'.toFun i (φ (p, w)) =
        mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (p, w) (layerVec (σ i)) := by
  choose f hf hfs using h.exists_field
  set w₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0] with hw₀
  have hw : ∀ p, (p, w₀) ∈ layerDomain := fun p => by constructor <;> norm_num [hw₀]
  let J : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := layerJacobian e φ
  have hJ0 : ∀ t ∈ layerDomain, J t ≠ 0 := fun t ht =>
    layerJacobian_ne_zero
      ((h.isLocalDiffeomorphAt t ht).mfderivToContinuousLinearEquiv (by simp)).injective
  have hJ : Continuous J := Continuous.matrix_det (continuous_pi fun a => continuous_pi fun i =>
    (contDiff_layerCoeff h.contMDiff (layerVec i) a).continuous)
  -- the order of the fields
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = 0 ∧ ∀ x ∈ φ '' layerDomain,
      frameVectors e.isFrame (fun i => f (σ i)) x ∈ PositiveFrames 3 := by
    have hdet : ∀ (σ : Equiv.Perm (Fin 3)), ∀ t ∈ layerDomain, (Matrix.of fun i j =>
        frameVectors e.isFrame (fun i => f (σ i)) (φ t) i j).det = Equiv.Perm.sign σ * J t :=
      fun σ t ht => by
      refine Eq.trans ?_ ((Matrix.det_permute σ (Matrix.of fun i j =>
        layerCoeff e φ t (layerVec i) j)).trans (congrArg _ (Matrix.det_transpose _)))
      refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
      exact congrArg (e.isFrame.coeff j (φ t)) (hf (σ i) t ht)
    have hsign : ∀ t ∈ layerDomain, ∀ t' ∈ layerDomain, 0 < J t → 0 < J t' :=
      fun t ht t' ht' h => by
      by_contra h'
      obtain ⟨s, hs, hs0⟩ := convex_layerDomain.isPreconnected.intermediate_value ht' ht
        hJ.continuousOn ⟨not_lt.1 h', h.le⟩
      exact hJ0 s hs hs0
    by_cases h : 0 < J (0, w₀)
    · refine ⟨1, rfl, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_positiveFrames_iff, hdet 1 t ht]
      simpa using hsign _ (hw 0) t ht h
    · refine ⟨Equiv.swap 1 2, by decide, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_positiveFrames_iff, hdet _ t ht, Equiv.Perm.sign_swap (by decide)]
      have h1 := lt_of_le_of_ne (not_lt.1 fun h1 => h (hsign t ht _ (hw 0) h1)) (hJ0 t ht)
      simpa using h1
  have hV : IsOpen (φ '' layerDomain) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨t, ht, rfl⟩
    exact image_mem_nhds isOpen_layerDomain h.isLocalDiffeomorphAt ht)
  obtain ⟨e', he', hpos, hC⟩ := exists_frame_eventually_eq e.isFrame hV (f := fun i => f (σ i))
    (fun i => by
      rintro _ ⟨t, ht, rfl⟩
      exact hfs _ t ht) hσpos hr (fun x => by
      obtain ⟨p, hp⟩ := hr1 x
      exact ⟨_, hw p, hp.symm⟩)
    (isCompact_Icc.image (h.contMDiff.continuous.comp (Continuous.prodMk_left w₀))) (by
      rintro _ ⟨p, -, rfl⟩
      exact hr2 p)
  refine ⟨orientedFrame e he' hpos, σ, hσ, ?_⟩
  have h1 : ∀ p ∈ Icc 0 (2 * π), ∀ᶠ z : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (w₀, p),
      (z.2, z.1) ∈ layerDomain ∧ ∀ i, e' i (φ (z.2, z.1)) = f (σ i) (φ (z.2, z.1)) :=
    fun p hp => by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (z.2, z.1) := by fun_prop
    have hc' : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => φ (z.2, z.1)) (𝓝 (w₀, p))
        (𝓝 (φ (p, w₀))) := (h.contMDiff.continuous.comp hc).tendsto _
    have hC' : ∀ᶠ x in 𝓝 (φ (p, w₀)), ∀ i, e' i x = f (σ i) x :=
      hC.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hp))
    exact (hc.continuousAt.eventually (isOpen_layerDomain.mem_nhds (hw p))).and
      (hc'.eventually hC')
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := fun w p =>
    (p, w) ∈ layerDomain ∧ ∀ i, e' i (φ (p, w)) = f (σ i) (φ (p, w))) h1] with w hw p i
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos p 0
  obtain ⟨h2, h3⟩ := hw _ ⟨hm.1, (hm.2.trans_eq (zero_add _)).le⟩
  rw [zsmul_eq_mul] at h2 h3
  exact (congrArg (fun x => (e' i x : EuclideanSpace ℝ (Fin 3))) (h.apply_add p w m).symm).trans
    (((h3 i).trans (hf _ _ h2)).trans (h.mfderiv_add p w m _))

end IsLayer

end FurtherProofs.PropertyP
