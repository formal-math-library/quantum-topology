/-
Coordinates of a fold with positive orientation.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Field
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Normal
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Positive coordinates of a fold

Coordinates on a ball in a handle in which the surface of a filling is the paraboloid of a fold
give flat coordinates in which it is a plane.  Reflecting the coordinates `x₁` or `x₂, x₃`, which
keeps the paraboloid and the planes of the cocores, makes the coordinates positive and the
orientation of the surface that of the coordinates `x₁, x₂` of the paraboloid.

## Main results

* `Lasagna.HandleChart.flat_chart`: the flat coordinates.
* `Lasagna.HandleChart.exists_positive_coordinates`: the reflected coordinates.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m}
  {K : FoldModel.Space → ℂ × ℂ} {R : ℝ}

/-- **The flat coordinates of a fold**: those in which the paraboloid is the plane `z = 0`. -/
theorem flat_chart (hK : ContDiffOn ℝ ∞ K (ball 0 R)) (hKi : InjOn K (ball 0 R))
    (hKd : ∀ x ∈ ball (0 : FoldModel.Space) R, Bijective (fderiv ℝ K x))
    (hKm : MapsTo K (ball 0 R) handleDomain)
    (hball : ∀ x ∈ ball (0 : FoldModel.Space) R, ∀ j, H i (K x) ∉ (F.ball j).image)
    (hKs : ∀ x ∈ ball (0 : FoldModel.Space) R,
      H i (K x) ∈ F.surface.carrier ↔ x ∈ FoldModel.paraboloid) :
    IsOpen (Fold.unflatten ⁻¹' ball 0 R) ∧
      (∀ p ∈ Fold.unflatten ⁻¹' ball 0 R, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
        (H i ∘ K ∘ Fold.unflatten) p ∧
        HasFDerivAt (K ∘ Fold.unflatten)
          ((fderiv ℝ K (Fold.unflatten p)).comp (fderiv ℝ Fold.unflatten p)) p) ∧
      InjOn (H i ∘ K ∘ Fold.unflatten) (Fold.unflatten ⁻¹' ball 0 R) ∧
      (∀ p ∈ Fold.unflatten ⁻¹' ball 0 R,
        (H i ∘ K ∘ Fold.unflatten) p ∈ F.surface.carrier ↔ p.2 = 0) ∧
      ∀ w : ℂ, (w, (0 : ℂ)) ∈ Fold.unflatten ⁻¹' ball 0 R →
        (H i ∘ K ∘ Fold.unflatten) (w, 0) ∉ F.surface.boundary := by
  set U : Set (ℂ × ℂ) := Fold.unflatten ⁻¹' ball 0 R with hUdef
  have hUo : IsOpen U := isOpen_ball.preimage Fold.contDiff_unflatten.continuous
  set P : ℂ × ℂ → ℂ × ℂ := K ∘ Fold.unflatten with hP
  have hPs : ContDiffOn ℝ ∞ P U :=
    hK.comp Fold.contDiff_unflatten.contDiffOn fun x hx => hx
  have hPd : ∀ x ∈ U, HasFDerivAt P
      ((fderiv ℝ K (Fold.unflatten x)).comp (fderiv ℝ Fold.unflatten x)) x := fun x hx =>
    ((hK.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      ((Fold.contDiff_unflatten.differentiable (by simp)) x).hasFDerivAt
  have hflat : ∀ x, Injective (fderiv ℝ Fold.unflatten x) := fun x => by
    have he : Fold.flatten ∘ Fold.unflatten = id := funext Fold.flatten_unflatten
    have h := fderiv_comp x ((Fold.contDiff_flatten.differentiable (by simp)) _)
      ((Fold.contDiff_unflatten.differentiable (by simp)) x)
    rw [he, fderiv_id] at h
    intro u v huv
    have h1 := DFunLike.congr_fun h u
    have h2 := DFunLike.congr_fun h v
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, huv] at h1 h2
    exact h1.trans h2.symm
  refine ⟨hUo, fun x hx => ⟨?_, hPd x hx⟩, fun x hx y hy e => ?_, fun x hx => ?_,
    fun w hw hb => ?_⟩
  · refine IsLocalDiffeomorphAt.comp (hf := ?_) (hg := H.isLocalDiffeomorphAt' i _ (hKm hx))
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hUo.mem_nhds hx] with y hy
      exact (hPs.contDiffAt (hUo.mem_nhds hy)).contMDiffAt
    · rw [mfderiv_eq_fderiv, (hPd x hx).fderiv]
      have hinj : Injective ((fderiv ℝ K (Fold.unflatten x)).comp (fderiv ℝ Fold.unflatten x)) :=
        (hKd _ hx).1.comp (hflat x)
      let D : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
        (fderiv ℝ K (Fold.unflatten x)).comp (fderiv ℝ Fold.unflatten x)
      have hs : Surjective D :=
        LinearMap.injective_iff_surjective (f := D.toLinearMap) |>.1 hinj
      exact ⟨hinj, hs⟩
  · have := hKi hx hy (H.injOn_apply i (hKm hx) (hKm hy) e)
    rw [← Fold.flatten_unflatten x, this, Fold.flatten_unflatten]
  · conv_rhs => rw [← Fold.flatten_unflatten x]
    rw [← Fold.mem_paraboloid_iff]
    exact hKs _ hx
  · rw [F.boundary_eq'] at hb
    rcases hb with hb | hb
    · simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at hb
    · obtain ⟨j, y, -, hy⟩ := mem_iUnion.1 hb
      exact hball _ hw j ((show (F.ball j).sphereMap y = H i (K (Fold.unflatten (w, 0))) from hy) ▸
        mem_image_of_mem _ (sphere_subset_closedBall y.2))

/-- **Positive coordinates of a fold**: composed with a reflection of `x₁` or of `x₂, x₃`, which
keeps the paraboloid, the planes of the cocores and the heights, coordinates are positive and the
surface has the orientation of the coordinates `x₁, x₂` of the paraboloid. -/
theorem exists_positive_coordinates (hR : 13 / 5 < R) (hK : ContDiffOn ℝ ∞ K (ball 0 R))
    (hKi : InjOn K (ball 0 R))
    (hKd : ∀ x ∈ ball (0 : FoldModel.Space) R, Bijective (fderiv ℝ K x))
    (hKm : MapsTo K (ball 0 R) handleDomain)
    (hball : ∀ x ∈ ball (0 : FoldModel.Space) R, ∀ j, H i (K x) ∉ (F.ball j).image)
    (hKs : ∀ x ∈ ball (0 : FoldModel.Space) R,
      H i (K x) ∈ F.surface.carrier ↔ x ∈ FoldModel.paraboloid) :
    ∃ K' : FoldModel.Space → ℂ × ℂ, ContDiffOn ℝ ∞ K' (ball 0 R) ∧ InjOn K' (ball 0 R) ∧
      (∀ x ∈ ball (0 : FoldModel.Space) R, Bijective (fderiv ℝ K' x)) ∧
      (∀ x ∈ ball (0 : FoldModel.Space) R, ∃ y ∈ ball (0 : FoldModel.Space) R, K' x = K y ∧
        y 0 = x 0 ∧ (y 1 = 0 ↔ x 1 = 0) ∧ (y ∈ FoldModel.paraboloid ↔ x ∈ FoldModel.paraboloid)) ∧
      (∀ x ∈ ball (0 : FoldModel.Space) R,
        (Manifold.Orientation.euclidean 4).PreservesAt o (H i ∘ K') x) ∧
      ∀ w u v : ℂ, Fold.unflatten (w, 0) ∈ ball 0 R → 0 < u.re * v.im - u.im * v.re →
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K' ∘ Fold.unflatten) ⟨(w, 0), (u, 0)⟩,
          tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K' ∘ Fold.unflatten) ⟨(w, 0), (v, 0)⟩) ∈
            F.surface.frames := by
  obtain ⟨hUo, hfl, hqi, hplane, hoff⟩ := flat_chart hK hKi hKd hKm hball hKs
  set U : Set (ℂ × ℂ) := Fold.unflatten ⁻¹' ball 0 R with hUdef
  -- the disc of the paraboloid in the ball is connected
  have hsq : ∀ w : ℂ, ‖Fold.unflatten (w, 0)‖ ^ 2 =
      (13 / 5 - 5 * (w.re ^ 2 + w.im ^ 2)) ^ 2 + (w.re ^ 2 + w.im ^ 2) := fun w => by
    rw [FoldModel.norm_sq]
    simp [Fold.unflatten]
    ring
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ U := by
    refine mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_)
    rw [hsq]
    simp
    nlinarith
  have hstar : StarConvex ℝ (0 : ℂ) {w : ℂ | (w, (0 : ℂ)) ∈ U} := by
    refine starConvex_zero_iff.2 fun w hw t ht0 ht1 => ?_
    refine mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_)
    have hw' := pow_lt_pow_left₀ (mem_ball_zero_iff.1 hw) (norm_nonneg _) two_ne_zero
    rw [hsq] at hw' ⊢
    set s := w.re ^ 2 + w.im ^ 2
    have e : (t • w).re ^ 2 + (t • w).im ^ 2 = t ^ 2 * s := by simp [s]; ring
    rw [e]
    have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have h2 : (13 / 5 : ℝ) ^ 2 < R ^ 2 := pow_lt_pow_left₀ hR (by norm_num) two_ne_zero
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.2 h1)) (sq_nonneg s),
      mul_le_mul_of_nonneg_left hw'.le (sq_nonneg t),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)]
  obtain ⟨ε, hε, hsign⟩ := F.surface.exists_sign_of_plane hUo (fun p hp => (hfl p hp).1) hqi
    hplane hoff (hstar.isPathConnected h0).isConnected.isPreconnected
  -- the sign of the coordinates
  have hql : ∀ x ∈ ball (0 : FoldModel.Space) R,
      IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ (H i ∘ K) x := fun x hx => by
    refine IsLocalDiffeomorphAt.comp (hf := ?_) (hg := H.isLocalDiffeomorphAt' i _ (hKm hx))
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (hK.contDiffAt (isOpen_ball.mem_nhds hy)).contMDiffAt
    · rw [mfderiv_eq_fderiv]
      exact hKd x hx
  obtain ⟨s, hs, hor⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x ∈ ball (0 : FoldModel.Space) R,
      (s = 1 → (Manifold.Orientation.euclidean 4).PreservesAt o (H i ∘ K) x) ∧
        (s = -1 → (Manifold.Orientation.euclidean 4).PreservesAt (-o) (H i ∘ K) x) := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.Orientation.euclidean 4) o (n := ∞) (by simp)
      (convex_ball (0 : FoldModel.Space) R).isPreconnected hql with h | h
    · exact ⟨1, Or.inl rfl, fun y hy => ⟨fun _ => h y hy, fun e => by norm_num at e⟩⟩
    · exact ⟨-1, Or.inr rfl, fun y hy => ⟨fun e => by norm_num at e, fun _ => h y hy⟩⟩
  set t : ℝ := s * ε with ht
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [ht]
  -- the reflection
  let c : Fin 4 → ℝ := ![1, s, t, t]
  have hcc : ∀ j, c j * c j = 1 := fun j => by fin_cases j <;> simp [c, hss, htt]
  let M : FoldModel.Space →L[ℝ] FoldModel.Space := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, s * x 1, t * x 2, t * x 3]
      map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun a x => by ext j; fin_cases j <;> simp <;> ring }
  have hMc : ∀ x j, M x j = c j * x j := fun x j => by
    show (!₂[x 0, s * x 1, t * x 2, t * x 3] : FoldModel.Space) j = _
    fin_cases j <;> simp [c]
  have hMM : ∀ x, M (M x) = x := fun x => by
    ext j
    rw [hMc, hMc, ← mul_assoc, hcc, one_mul]
  have hMn : ∀ x, ‖M x‖ = ‖x‖ := fun x => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMc, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, sq (c j), hcc, one_mul]
  have hMball : MapsTo M (ball 0 R) (ball 0 R) := fun x hx => by
    rw [mem_ball_zero_iff, hMn]
    exact mem_ball_zero_iff.1 hx
  have hKMd : ∀ x ∈ ball (0 : FoldModel.Space) R,
      HasFDerivAt (K ∘ M) ((fderiv ℝ K (M x)).comp M) x := fun x hx =>
    ((hK.contDiffAt (isOpen_ball.mem_nhds (hMball hx))).differentiableAt
      (by simp)).hasFDerivAt.comp x M.hasFDerivAt
  -- the reflection in flat coordinates
  let ℓ : ℂ × ℂ →L[ℝ] ℂ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun p => (⟨s * p.1.re, t * p.1.im⟩, ⟨p.2.re, t * p.2.im⟩)
      map_add' := fun p p' => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [mul_add]
      map_smul' := fun a p => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring }
  have hℓ : ∀ p, ℓ p = (⟨s * p.1.re, t * p.1.im⟩, ⟨p.2.re, t * p.2.im⟩) := fun p => rfl
  have hℓ0 : ∀ w : ℂ, ℓ (w, 0) = (⟨s * w.re, t * w.im⟩, 0) := fun w => by
    rw [hℓ]
    simp [Complex.ext_iff]
  have hMflat : M ∘ Fold.unflatten = Fold.unflatten ∘ ℓ := funext fun p => by
    ext j
    have hs2 : ∀ a : ℝ, (s * a) ^ 2 = a ^ 2 := fun a => by rw [mul_pow, sq s, hss, one_mul]
    have ht2 : ∀ a : ℝ, (t * a) ^ 2 = a ^ 2 := fun a => by rw [mul_pow, sq t, htt, one_mul]
    rw [comp_apply, comp_apply, hMc]
    fin_cases j <;> simp [c, Fold.unflatten, hℓ, hs2, ht2]
  refine ⟨K ∘ M, hK.comp M.contDiff.contDiffOn hMball, ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun w u v hw hdet => ?_⟩
  · intro x hx y hy e
    have h := congrArg M (hKi (hMball hx) (hMball hy) e)
    rwa [hMM, hMM] at h
  · rw [(hKMd x hx).fderiv]
    exact (hKd _ (hMball hx)).comp ((Function.Involutive.bijective fun y => hMM y : Bijective M))
  · refine ⟨M x, hMball hx, rfl, by simp [hMc, c], by
      simp [hMc, c]; intro h; rw [h] at hss; norm_num at hss, ?_⟩
    have h0 : t ≠ 0 := fun h => by simp [h] at htt
    simp [FoldModel.paraboloid, hMc, c, mul_pow, sq s, sq t, hss, htt, h0]
  · show (Manifold.Orientation.euclidean 4).PreservesAt o ((H i ∘ K) ∘ M) x
    have hd := hql (M x) (hMball hx)
    rcases hs with rfl | rfl
    · refine Manifold.Orientation.PreservesAt.comp ((hor _ (hMball hx)).1 rfl) ?_
        (hd.mdifferentiableAt (by simp)) M.differentiableAt.mdifferentiableAt
      refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
      rw [show (fun j => fderiv ℝ M x (EuclideanSpace.single j (1 : ℝ))) =
        fun j => c j • EuclideanSpace.single j (1 : ℝ) from funext fun j => by
          rw [M.fderiv]; ext i; simp [hMc, PiLp.single_apply]
          split_ifs with h <;> simp [h]]
      rw [show (fun j => c j • EuclideanSpace.single j (1 : ℝ)) =
        fun j => c j • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j from funext fun j => by simp,
        AlternatingMap.map_smul_univ, Module.Basis.det_self]
      simp [c, Fin.prod_univ_four, htt]
    · refine Manifold.Orientation.PreservesAt.comp ((hor _ (hMball hx)).2 rfl).of_neg_right ?_
        (hd.mdifferentiableAt (by simp)) M.differentiableAt.mdifferentiableAt
      refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
      rw [show (fun j => fderiv ℝ M x (EuclideanSpace.single j (1 : ℝ))) =
        fun j => c j • EuclideanSpace.single j (1 : ℝ) from funext fun j => by
          rw [M.fderiv]; ext i; simp [hMc, PiLp.single_apply]
          split_ifs with h <;> simp [h]]
      rw [show (fun j => c j • EuclideanSpace.single j (1 : ℝ)) =
        fun j => c j • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j from funext fun j => by simp,
        AlternatingMap.map_smul_univ, Module.Basis.det_self]
      simp [c, Fin.prod_univ_four, htt]
  · have he : H i ∘ (K ∘ M) ∘ Fold.unflatten = (H i ∘ K ∘ Fold.unflatten) ∘ ℓ := by
      rw [comp_assoc K, hMflat]
      rfl
    have hw' : ℓ (w, 0) ∈ U := by
      show (Fold.unflatten ∘ ℓ) (w, 0) ∈ ball 0 R
      rw [← hMflat]
      exact hMball hw
    have key : ∀ z : ℂ, tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ (K ∘ M) ∘ Fold.unflatten)
        ⟨(w, 0), (z, 0)⟩ = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K ∘ Fold.unflatten)
          ⟨((⟨s * w.re, t * w.im⟩ : ℂ), (0 : ℂ)), ((⟨s * z.re, t * z.im⟩ : ℂ), (0 : ℂ))⟩ :=
      fun z => by
      rw [he, tangentMap_comp_at (⟨(w, 0), (z, 0)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
        ((hfl _ hw').1.mdifferentiableAt (by simp)) ℓ.differentiableAt.mdifferentiableAt]
      congr 1
      refine Bundle.TotalSpace.ext (hℓ0 w) (heq_of_eq ?_)
      show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ℓ (w, 0) (z, 0) = _
      rw [mfderiv_eq_fderiv, ℓ.fderiv]
      exact hℓ0 z
    rw [key, key]
    refine hsign _ (by rw [← hℓ0]; exact hw') _ _ ?_
    have : ε * (s * u.re * (t * v.im) - t * u.im * (s * v.re)) =
        (ε * ε) * (s * s) * (u.re * v.im - u.im * v.re) := by rw [ht]; ring
    rw [this, hss]
    rcases hε with rfl | rfl <;> simpa using hdet

end HandleChart

end Lasagna

end
