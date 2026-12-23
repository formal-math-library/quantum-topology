/-
A transverse surface near one point of a cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Analysis.Complex.Basic

/-!
# One sheet

Near a point where it crosses a cocore transversely, off its boundary, a surface is the graph of
a smooth function over a disc of the core, with one sign of orientation.

## Main definitions

* `Lasagna.HandleChart.IsSheetAt`: a graph which is the surface in a box of the chart.

## Main results

* `Lasagna.HandleChart.exists_isSheetAt`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The determinant of two vectors of the plane in the standard basis. -/
theorem det_basisOneI (u v : ℂ) :
    Complex.basisOneI.det ![u, v] = u.re * v.im - u.im * v.re := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  ring

/-- Transporting and reindexing the orientation of a basis. -/
theorem orientation_map_reindex {V : Type*} [AddCommGroup V] [Module ℝ V] (A : ℂ ≃ₗ[ℝ] V)
    {n : ℕ} (h : n = 2) {n' : ℕ} (h' : n = n') (h'' : n' = 2)
    (b : Basis (Fin 2) ℝ ℂ) :
    _root_.Orientation.reindex ℝ V (finCongr h'')
      (_root_.Orientation.reindex ℝ V (finCongr h')
        (_root_.Orientation.map (Fin n) A
          (_root_.Orientation.reindex ℝ ℂ (finCongr h).symm b.orientation))) =
      (b.map A).orientation := by
  subst h
  subst h'
  rw [Basis.orientation_map]
  simp

namespace HandleChart

variable (H : HandleChart o g η T)

/-- The surface `S` is, in the box of radii `ε` and `δ` at `(0, x)` in the `i`-th chart, the
graph of `z`, with field `ν` and with the orientation of the sign `d`. -/
structure IsSheetAt (i : Fin m) (S : Surface (𝓡∂ 4) W) (x : ℂ) (ε δ d : ℝ) (z : ℂ → ℂ)
    (ν : ℂ → ℂ × ℂ) : Prop where
  /-- The box is not empty. -/
  pos : 0 < ε ∧ 0 < δ
  /-- The sign. -/
  sign : d = 1 ∨ d = -1
  /-- The graph passes through the point. -/
  apply_zero : z 0 = x
  /-- The sheet is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ z (ball 0 ε)
  /-- The field is smooth. -/
  contDiffOn_field : ContDiffOn ℝ ∞ ν (ball 0 ε)
  /-- The graph lies in the box. -/
  mem_ball : ∀ w ∈ ball (0 : ℂ) ε, z w ∈ ball x δ
  /-- The box lies in the tube. -/
  ball_subset : ε ≤ 1 ∧ ball x δ ⊆ ball (0 : ℂ) 1
  /-- The field is nowhere tangent. -/
  field_ne : ∀ w ∈ ball (0 : ℂ) ε, Manifold.graphNormalPart z w (ν w) ≠ 0
  /-- The surface in the box is the graph. -/
  carrier_iff : ∀ w ∈ ball (0 : ℂ) ε, ∀ y ∈ ball x δ, H i (w, y) ∈ S.carrier ↔ y = z w
  /-- The positive bases over the graph. -/
  frames_iff : ∀ w ∈ ball (0 : ℂ) ε,
    ∀ q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W, q.1.proj = H i (w, z w) →
      (q ∈ S.frames ↔ ∃ u v : ℂ, d * (u.re * v.im - u.im * v.re) < 0 ∧
        q = (H.push i (w, z w) (u, fderiv ℝ z w u), H.push i (w, z w) (v, fderiv ℝ z w v)))
  /-- The field over the graph. -/
  normal_iff : ∀ w ∈ ball (0 : ℂ) ε, ∀ y : TangentBundle (𝓡∂ 4) W,
    y.proj = H i (w, z w) → (y ∈ S.normal ↔ y = H.push i (w, z w) (ν w))

/-- **One sheet.**  A surface transverse to the cocores is a sheet near each of its crossings. -/
theorem exists_isSheetAt {ι : Type} {B : ι → Set W} {S : Surface (𝓡∂ 4) W}
    (hT : H.IsTransverse B S.frames) (i : Fin m) {x : ℂ} (hx : ‖x‖ < 1)
    (hc : H i (0, x) ∈ S.carrier) (hb : H i (0, x) ∉ S.boundary) :
    ∃ ε δ d z ν, H.IsSheetAt i S x ε δ d z ν := by
  obtain ⟨X, _, _, _, _, _, oX, j, μ, hj, hinj, hdj, hμ, hμp, hμn, hcar, hbdy, hfr, hnor⟩ :=
    S.exists_parametrization'
  obtain ⟨s₀, hs₀⟩ := hcar.subset hc
  have hint : (𝓡∂ 2).IsInteriorPoint s₀ := by
    by_contra hn
    rw [hbdy, ← hs₀] at hb
    exact hb (mem_image_of_mem j (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint s₀).2 hn))
  have hdom : IsOpen handleDomain := isOpen_ball.prod isOpen_ball
  have hx0 : ((0, x) : ℂ × ℂ) ∈ handleDomain :=
    ⟨mem_ball_self two_pos, mem_ball_zero_iff.2 hx⟩
  have hinjH : InjOn (H i) handleDomain := fun a ha b hb' e => (H.injective' i i a ha b hb' e).2
  have hopH : IsOpen (H i '' handleDomain) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hdom fun q hq => H.isLocalDiffeomorphAt' i q hq
  let inv : W → ℂ × ℂ := invFunOn (H i) handleDomain
  set N : Set X := j ⁻¹' (H i '' handleDomain)
  have hN : IsOpen N := hopH.preimage hj.continuous
  have hs₀N : s₀ ∈ N := by
    show j s₀ ∈ H i '' handleDomain
    rw [hs₀]
    exact mem_image_of_mem _ hx0
  let F : X → ℂ × ℂ := fun s => inv (j s)
  have hF : ∀ s ∈ N, F s ∈ handleDomain ∧ H i (F s) = j s := fun s hs => invFunOn_pos hs
  have hFs : ∀ s ∈ N, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ F s := fun s hs => by
    obtain ⟨q, hq, hqe⟩ := id hs
    have h := (Manifold.isLocalDiffeomorphAt_invFunOn hdom hinjH hq
      (H.isLocalDiffeomorphAt' i q hq)).contMDiffAt
    rw [hqe] at h
    exact h.comp s (hj s)
  have hF₀ : F s₀ = (0, x) := by
    show inv (j s₀) = _
    rw [hs₀]
    exact hinjH (invFunOn_mem (mem_image_of_mem _ hx0)) hx0 (invFunOn_eq (mem_image_of_mem _ hx0))
  -- the chain rule along the chart
  have hchain : ∀ s ∈ N, ∀ v,
      (⟨j s, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s v⟩ : TangentBundle (𝓡∂ 4) W) =
        H.push i (F s) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) F s v) := fun s hs v => by
    have he : j =ᶠ[𝓝 s] H i ∘ F :=
      Filter.eventually_of_mem (hN.mem_nhds hs) fun s' hs' => (hF s' hs').2.symm
    have h1 := mfderiv_comp_apply s
      ((H.isLocalDiffeomorphAt' i _ (hF s hs).1).mdifferentiableAt (by simp))
      ((hFs s hs).mdifferentiableAt (by simp)) v
    exact Bundle.TotalSpace.ext (hF s hs).2.symm
      (heq_of_eq ((DFunLike.congr_fun he.mfderiv_eq v).trans h1))
  let f : X → ℂ := fun s => (F s).1
  have hfs : ∀ s ∈ N, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f s := fun s hs =>
    ((contMDiff_iff_contDiff.2 contDiff_fst).contMDiffAt).comp s (hFs s hs)
  have hfd : ∀ s ∈ N, ∀ v, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s v =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) F s v).1 := fun s hs v => by
    rw [show f = (Prod.fst : ℂ × ℂ → ℂ) ∘ F from rfl, mfderiv_comp_apply s
      differentiableAt_fst.mdifferentiableAt ((hFs s hs).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_fst]
    rfl
  -- transversality makes it a local diffeomorphism
  have hbij : Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s₀) := by
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s₀).toLinearMap
    have hsurj : Surjective A := fun c => by
      let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₀) :=
        (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s₀)).adjustToOrientation
          (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s₀)
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s₀))
      have htop := hT.2 _ (hfr ▸ ⟨s₀, b, Basis.orientation_adjustToOrientation _ _, rfl⟩ :
        ((⟨j s₀, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s₀ (b 0)⟩ : TangentBundle (𝓡∂ 4) W),
          (⟨j s₀, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s₀ (b 1)⟩ : TangentBundle (𝓡∂ 4) W)) ∈ S.frames)
        i x hx hs₀
      let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (0, x)
      have hD : Injective D :=
        ((H.isLocalDiffeomorphAt' i _ hx0).mfderivToContinuousLinearEquiv (by simp)).injective
      have hb' : ∀ v, (mfderiv (𝓡∂ 2) (𝓡∂ 4) j s₀ v : EuclideanSpace ℝ (Fin 4)) =
          D (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) F s₀ v) := fun v => by
        have h := congrArg (fun q : TangentBundle (𝓡∂ 4) W => (q.2 : EuclideanSpace ℝ (Fin 4)))
          (hchain s₀ hs₀N v)
        rw [hF₀] at h
        exact h
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.1
        (htop.ge (Submodule.mem_top (x := D (c, 0))))
      obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hy₁
      obtain ⟨e, rfl⟩ : ∃ e, D ((0 : ℂ), e) = y₂ := by
        let P : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
          D.toLinearMap.comp (LinearMap.inr ℝ ℂ ℂ)
        exact (Submodule.span_le.2 (range_subset_iff.2 fun v => LinearMap.mem_range_self P v) hy₂ :)
      refine ⟨α • b 0 + β • b 1, ?_⟩
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f s₀ (α • b 0 + β • b 1) = c
      let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) F s₀
      have h : α • M (b 0) + β • M (b 1) + ((0 : ℂ), e) = (c, 0) := hD (by
        rw [map_add, map_add, map_smul, map_smul, show D (M (b 0)) = _ from (hb' (b 0)).symm,
          show D (M (b 1)) = _ from (hb' (b 1)).symm]
        exact hy)
      rw [hfd _ hs₀N]
      show (M (α • b 0 + β • b 1)).1 = c
      rw [show M (α • b 0 + β • b 1) = α • M (b 0) + β • M (b 1) from
        (map_add M _ _).trans (congrArg₂ (· + ·) (M.map_smul α _) (M.map_smul β _))]
      simpa using congrArg Prod.fst h
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]) (f := A)).2 hsurj, hsurj⟩
  obtain ⟨Φ, hΦs, hΦf⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    hint (Filter.eventually_of_mem (hN.mem_nhds hs₀N) hfs) hbij
  -- the surface near the point
  obtain ⟨G, hG, hGN⟩ := (hj.continuous.isClosedEmbedding hinj).isInducing.isOpen_iff.1
    (Φ.open_source.inter hN)
  have hGx : ((0, x) : ℂ × ℂ) ∈ handleDomain ∩ H i ⁻¹' G := by
    refine ⟨hx0, ?_⟩
    show H i (0, x) ∈ G
    rw [← hs₀]
    exact (hGN.ge ⟨hΦs, hs₀N⟩ : s₀ ∈ j ⁻¹' G)
  have hHc : ContinuousOn (H i) handleDomain := fun q hq =>
    (H.isLocalDiffeomorphAt' i q hq).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨δ₀, hδ₀, hbox⟩ := Metric.isOpen_iff.1 (hHc.isOpen_inter_preimage hdom hG) _ hGx
  set δ := min δ₀ (1 - ‖x‖)
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.2 hx)
  have hball : ball x δ ⊆ ball (0 : ℂ) 1 := ball_subset_ball' (by
    rw [dist_zero_right]
    linarith [min_le_right δ₀ (1 - ‖x‖)])
  have hf₀ : Φ s₀ = 0 := by
    rw [← hΦf hΦs]
    exact congrArg Prod.fst hF₀
  have hsymm : Φ.symm 0 = s₀ := by rw [← hf₀]; exact Φ.left_inv hΦs
  have h0t : (0 : ℂ) ∈ Φ.target := hf₀ ▸ Φ.map_source hΦs
  let z : ℂ → ℂ := fun w => (F (Φ.symm w)).2
  have hz₀ : z 0 = x := by show (F (Φ.symm 0)).2 = x; rw [hsymm, hF₀]
  have hsym : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
  have hTN : IsOpen (Φ.target ∩ Φ.symm ⁻¹' N) :=
    hsym.continuousOn.isOpen_inter_preimage Φ.open_target hN
  have hzc : ContDiffOn ℝ ∞ z (Φ.target ∩ Φ.symm ⁻¹' N) := fun w hw =>
    (contMDiffAt_iff_contDiffAt.1 (((contMDiff_iff_contDiff.2 contDiff_snd).contMDiffAt).comp w
      ((hFs _ hw.2).comp w (hsym.contMDiffAt (Φ.open_target.mem_nhds hw.1))))).contDiffWithinAt
  obtain ⟨ε₀, hε₀, hε⟩ : ∃ ε₀ > 0, ∀ w ∈ ball (0 : ℂ) ε₀,
      w ∈ Φ.target ∩ Φ.symm ⁻¹' N ∧ z w ∈ ball x δ := by
    obtain ⟨ε₀, hε₀, h⟩ := Metric.isOpen_iff.1 (hzc.continuousOn.isOpen_inter_preimage hTN
      (isOpen_ball (x := x) (ε := δ))) 0
      ⟨⟨h0t, by rw [mem_preimage, hsymm]; exact hs₀N⟩, by
        rw [mem_preimage, hz₀]; exact mem_ball_self hδ⟩
    exact ⟨ε₀, hε₀, fun w hw => h hw⟩
  set ε := min (min ε₀ δ) 1
  have hε1 : ball (0 : ℂ) ε ⊆ ball 0 ε₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  -- the points of the graph
  have hpt : ∀ w ∈ ball (0 : ℂ) ε, Φ.symm w ∈ N ∧ Φ.symm w ∈ Φ.source ∧
      F (Φ.symm w) = (w, z w) ∧ j (Φ.symm w) = H i (w, z w) := fun w hw => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hε w (hε1 hw)
    have h3 : Φ.symm w ∈ Φ.source := Φ.map_target h1
    have h4 : F (Φ.symm w) = (w, z w) := Prod.ext ((hΦf h3).trans (Φ.right_inv h1)) rfl
    exact ⟨h2, h3, h4, by rw [← h4, (hF _ h2).2]⟩
  have hzε : ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ z w := fun w hw =>
    (hzc.contDiffAt (hTN.mem_nhds (hε w (hε1 hw)).1)).differentiableAt (by simp)
  -- tangent vectors of the surface over the graph
  have htan : ∀ w ∈ ball (0 : ℂ) ε, ∀ v : TangentSpace (𝓡∂ 2) (Φ.symm w),
      (⟨j (Φ.symm w), mfderiv (𝓡∂ 2) (𝓡∂ 4) j (Φ.symm w) v⟩ : TangentBundle (𝓡∂ 4) W) =
        H.push i (w, z w) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) v,
          fderiv ℝ z w (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) v)) := fun w hw v => by
    obtain ⟨h2, h3, h4, -⟩ := hpt w hw
    rw [hchain _ h2 v, h4]
    have hfw : f (Φ.symm w) = w := congrArg Prod.fst h4
    have he : (fun s => (F s).2) =ᶠ[𝓝 (Φ.symm w)] z ∘ f := by
      filter_upwards [Φ.open_source.mem_nhds h3] with s hs
      show (F s).2 = (F (Φ.symm (f s))).2
      rw [show f s = Φ s from hΦf hs, show Φ.symm (Φ s) = s from Φ.left_inv hs]
    have h5 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) F (Φ.symm w) v).2 =
        fderiv ℝ z w (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) v) := by
      have ha := mfderiv_comp_apply (Φ.symm w)
        (g := (Prod.snd : ℂ × ℂ → ℂ)) differentiableAt_snd.mdifferentiableAt
        ((hFs _ h2).mdifferentiableAt (by simp)) v
      have hb' := mfderiv_comp_apply (Φ.symm w) (g := z)
        (by rw [hfw]; exact (hzε w hw).mdifferentiableAt)
        ((hfs _ h2).mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv, fderiv_snd] at ha
      rw [mfderiv_eq_fderiv, hfw] at hb'
      exact ha.symm.trans ((DFunLike.congr_fun he.mfderiv_eq v).trans hb')
    exact congrArg (H.push i (w, z w)) (Prod.ext (hfd _ h2 v).symm h5)
  have hfbij : ∀ w ∈ ball (0 : ℂ) ε, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w)) :=
    fun w hw => by
    have hl : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f (Φ.symm w) :=
      ⟨Φ, (hpt w hw).2.1, hΦf⟩
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hinv : ∀ w ∈ ball (0 : ℂ) ε, ∀ c,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Φ.symm w c) = c := by
    intro w hw c
    have he : f ∘ Φ.symm =ᶠ[𝓝 w] _root_.id := by
      filter_upwards [Φ.open_target.mem_nhds (hε w (hε1 hw)).1.1] with w' hw'
      exact (hΦf (Φ.map_target hw')).trans (Φ.right_inv hw')
    rw [← mfderiv_comp_apply w ((hfs _ (hpt w hw).1).mdifferentiableAt (by simp))
      ((hsym.contMDiffAt (Φ.open_target.mem_nhds (hε w (hε1 hw)).1.1)).mdifferentiableAt (by simp)),
      he.mfderiv_eq, mfderiv_id]
    rfl
  -- the sign
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  let o₀ : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (_root_.Orientation.reindex ℝ ℂ (finCongr h2).symm Complex.basisOneI.orientation)
  have hld : ∀ w ∈ ball (0 : ℂ) ε, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Φ.symm w := fun w hw =>
    ⟨Φ.symm, (hε w (hε1 hw)).1.1, eqOn_refl _ _⟩
  obtain ⟨d, hd, hsign⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ w ∈ ball (0 : ℂ) ε,
      ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun (Φ.symm w)) ↔
          d * ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0)).re *
              (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1)).im -
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0)).im *
              (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1)).re) < 0 := by
    have key : ∀ w ∈ ball (0 : ℂ) ε, ∀ o' : Manifold.Orientation (𝓡∂ 2) X,
        o₀.PreservesAt o' Φ.symm w →
          ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w)),
            (b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w))
                (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o'.toFun (Φ.symm w)) ↔
              0 < Complex.basisOneI.det ![mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0),
                mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1)]) ∧
            Complex.basisOneI.det ![mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0),
                mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1)] ≠ 0 := by
      intro w hw o' ⟨A, hA, hAo⟩ b
      have hAf : ∀ v, A.symm v = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) v := fun v => by
        obtain ⟨c, rfl⟩ := A.surjective v
        rw [A.symm_apply_apply, hA]
        exact (hinv w hw c).symm
      have e : (⇑A.symm ∘ ⇑b) = ![mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0),
          mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1)] := by
        funext l
        fin_cases l <;> exact hAf _
      have hor := orientation_map_reindex (V := TangentSpace (𝓡∂ 2) (Φ.symm w)) A h2 A.finrank_eq
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) Complex.basisOneI
      refine ⟨?_, ?_⟩
      · rw [← hAo, show o₀.toFun w = _root_.Orientation.reindex ℝ ℂ (finCongr h2).symm
          Complex.basisOneI.orientation from rfl]
        erw [hor]
        rw [eq_comm]
        erw [Basis.orientation_eq_iff_det_pos, Basis.det_map, e]
        rfl
      · exact fun h0 => (Basis.isUnit_det Complex.basisOneI (b.map A.symm)).ne_zero
          ((congrArg Complex.basisOneI.det e).trans h0)
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o₀ oX (by simp : (1 : WithTop ℕ∞) ≤ ∞)
      (convex_ball (0 : ℂ) ε).isPreconnected hld with h | h
    · refine ⟨-1, Or.inr rfl, fun w hw b => ?_⟩
      refine (key w hw oX (h w hw) b).1.trans ?_
      refine (Iff.of_eq (congrArg ((0 : ℝ) < ·) (det_basisOneI _ _))).trans ?_
      rw [neg_one_mul, neg_lt_zero]
    · refine ⟨1, Or.inl rfl, fun w hw b => ?_⟩
      rw [one_mul]
      refine Iff.trans ?_ (Iff.of_eq (congrArg (· < (0 : ℝ)) (det_basisOneI _ _)))
      obtain ⟨k, hne⟩ := key w hw (-oX) (h w hw) b
      set r := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun (Φ.symm w))
      have hr : _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) ((-oX).toFun (Φ.symm w)) =
            -r := by
        simp only [r, ← _root_.Orientation.reindex_neg]
        rfl
      rw [hr] at k
      constructor
      · intro hb'
        refine lt_of_le_of_ne (not_lt.1 fun h0 => ?_) hne
        exact Module.Ray.ne_neg_self r (hb'.symm.trans (k.2 h0))
      · intro hlt
        rcases b.orientation_eq_or_eq_neg r with h1 | h1
        · exact h1.symm
        · exact absurd (k.1 (by rw [h1]; exact (neg_neg (b.orientation : Module.Ray ℝ _)).symm)) hlt.le.not_gt
  let ν : ℂ → ℂ × ℂ := fun w =>
    (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv (μ (Φ.symm w))).2
  have hinvd : ∀ q ∈ handleDomain, ∀ v : TangentSpace (𝓡∂ 4) (H i q),
      H.push i q (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv (H i q) v) = ⟨H i q, v⟩ := fun q hq v => by
    have hl := Manifold.isLocalDiffeomorphAt_invFunOn hdom hinjH hq (H.isLocalDiffeomorphAt' i q hq)
    have hqi : inv (H i q) = q :=
      hinjH (invFunOn_mem (mem_image_of_mem _ hq)) hq (invFunOn_eq (mem_image_of_mem _ hq))
    have he : H i ∘ inv =ᶠ[𝓝 (H i q)] _root_.id :=
      Filter.eventually_of_mem (hopH.mem_nhds (mem_image_of_mem _ hq)) fun y hy => invFunOn_eq hy
    have h1 := mfderiv_comp_apply (H i q)
      (show MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (inv (H i q)) by
        rw [hqi]; exact (H.isLocalDiffeomorphAt' i q hq).mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp)) v
    rw [he.mfderiv_eq, mfderiv_id, hqi] at h1
    exact Bundle.TotalSpace.ext rfl (heq_of_eq h1.symm)
  have hν : ∀ w ∈ ball (0 : ℂ) ε, μ (Φ.symm w) = H.push i (w, z w) (ν w) := fun w hw => by
    obtain ⟨h2', -, h4, h5⟩ := hpt w hw
    have hdm : (w, z w) ∈ handleDomain := h4 ▸ (hF _ h2').1
    have hp := (hμp (Φ.symm w)).trans h5
    show μ (Φ.symm w) = H.push i (w, z w) (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv (μ (Φ.symm w))).2
    revert hp
    generalize μ (Φ.symm w) = q
    rintro hp
    obtain ⟨y, v⟩ := q
    obtain rfl : y = H i (w, z w) := hp
    exact (hinvd _ hdm v).symm
  refine ⟨ε, δ, d, z, ν, ⟨lt_min (lt_min hε₀ hδ) one_pos, hδ⟩, hd, hz₀,
    hzc.mono fun w hw => (hε w (hε1 hw)).1, ?_, fun w hw => (hε w (hε1 hw)).2,
    ⟨min_le_right _ _, hball⟩, fun w hw h0 => ?_, fun w hw y hy => ⟨fun hm => ?_, ?_⟩,
    fun w hw q hq => ?_, fun w hw q hq => ?_⟩
  · intro w hw
    obtain ⟨h2', -, h4, h5⟩ := hpt w hw
    have hdm : (w, z w) ∈ handleDomain := h4 ▸ (hF _ h2').1
    have hi : ContMDiffAt (𝓡∂ 4).tangent 𝓘(ℝ, ℂ × ℂ).tangent ∞
        (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) inv) (μ (Φ.symm w)) := by
      have hl : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv (H i '' handleDomain) := by
        rintro _ ⟨q, hq, rfl⟩
        exact (Manifold.isLocalDiffeomorphAt_invFunOn hdom hinjH hq
          (H.isLocalDiffeomorphAt' i q hq)).contMDiffAt.contMDiffWithinAt
      refine ((hl.contMDiffOn_tangentMapWithin le_rfl hopH.uniqueMDiffOn).contMDiffAt ?_
        ).congr_of_eventuallyEq ?_
      · exact (hopH.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
          (by rw [mem_preimage, hν w hw]; exact mem_image_of_mem _ hdm)
      · filter_upwards [(hopH.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
          (show μ (Φ.symm w) ∈ _ by rw [mem_preimage, hν w hw]; exact mem_image_of_mem _ hdm)]
          with q hq
        exact (tangentMapWithin_eq_tangentMap (hopH.uniqueMDiffWithinAt hq)
          ((hl.contMDiffAt (hopH.mem_nhds hq)).mdifferentiableAt (by simp))).symm
    exact ((contMDiff_snd_tangentBundle_modelSpace (ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)).contMDiffAt.comp w
      (hi.comp w ((hμ _).comp w (hsym.contMDiffAt
        (Φ.open_target.mem_nhds (hε w (hε1 hw)).1.1))))).contDiffAt.contDiffWithinAt
  · obtain ⟨u, hu⟩ := (Manifold.graphNormalPart_eq_zero_iff _ _ _).1 h0
    obtain ⟨v, hv⟩ := (hfbij w hw).2 u
    refine hμn (Φ.symm w) v ?_
    rw [hν w hw, htan w hw v, hv, hu]
  · obtain ⟨s, hs⟩ := hcar.subset hm
    have hwy : (w, y) ∈ ball ((0 : ℂ), x) δ₀ := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (((min_le_left _ _).trans (min_le_right _ _)).trans
        (min_le_left _ _)) hw, ball_subset_ball (min_le_left _ _) hy⟩
    have hsG : s ∈ Φ.source ∩ N := by
      rw [← hGN, mem_preimage, hs]
      exact (hbox hwy).2
    have e : F s = (w, y) := hinjH (hF s hsG.2).1 (hbox hwy).1 ((hF s hsG.2).2.trans hs)
    have e1 : Φ.symm w = s := by
      have ew : f s = w := congrArg Prod.fst e
      rw [← ew, hΦf hsG.1]
      exact Φ.left_inv hsG.1
    show y = (F (Φ.symm w)).2
    rw [e1, e]
  · rintro rfl
    rw [hcar, ← (hpt w hw).2.2.2]
    exact mem_range_self _
  · rw [hfr]
    constructor
    · rintro ⟨s, b, hb', rfl⟩
      obtain rfl : s = Φ.symm w := hinj (hq.trans (hpt w hw).2.2.2.symm)
      exact ⟨_, _, (hsign w hw b).1 hb', Prod.ext (htan w hw _) (htan w hw _)⟩
    · rintro ⟨u, v, huv, rfl⟩
      let A := LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w)).toLinearMap
        (hfbij w hw)
      have hli : LinearIndependent ℝ ![u, v] := by
        rw [LinearIndependent.pair_iff]
        intro a c hac
        have e1 := congrArg Complex.re hac
        have e2 := congrArg Complex.im hac
        simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          Complex.zero_re, Complex.zero_im] at e1 e2
        have hne := right_ne_zero_of_mul huv.ne
        exact ⟨(mul_eq_zero.1 (by linear_combination v.im * e1 - v.re * e2 :
          a * (u.re * v.im - u.im * v.re) = 0)).resolve_right hne,
          (mul_eq_zero.1 (by linear_combination u.re * e2 - u.im * e1 :
          c * (u.re * v.im - u.im * v.re) = 0)).resolve_right hne⟩
      let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (Φ.symm w)) :=
        (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])).map A.symm
      have hb2 : ∀ l, A (b l) = ![u, v] l := fun l =>
        (A.apply_symm_apply (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2]) l)).trans
          (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])) l)
      have e0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 0) = u := hb2 0
      have e1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (Φ.symm w) (b 1) = v := hb2 1
      refine ⟨Φ.symm w, b, (hsign w hw b).2 (by rw [e0, e1]; exact huv), ?_⟩
      exact Prod.ext
        ((congrArg (fun c : ℂ => H.push i (w, z w) (c, fderiv ℝ z w c)) e0).symm.trans
          (htan w hw _).symm)
        ((congrArg (fun c : ℂ => H.push i (w, z w) (c, fderiv ℝ z w c)) e1).symm.trans
          (htan w hw _).symm)
  · rw [hnor]
    refine ⟨?_, fun e => ⟨Φ.symm w, (hν w hw).trans e.symm⟩⟩
    rintro ⟨s, rfl⟩
    obtain rfl : s = Φ.symm w :=
      hinj ((hμp s).symm.trans (hq.trans (hpt w hw).2.2.2.symm))
    exact hν w hw

end HandleChart

end Lasagna

end
