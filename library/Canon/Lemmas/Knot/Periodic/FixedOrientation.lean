/-
Maps of finite order whose fixed points form a knot preserve orientation.
-/
import Canon.Lemmas.Knot.Periodic.RotationFrame
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Periodic maps whose fixed points form a knot

A diffeomorphism of finite order of a connected oriented 3-manifold whose fixed points form a knot
preserves orientation.  Its differential at a point of the knot has finite order and fixes only the
direction of the knot, so its determinant is positive.

## Main results

* `FurtherNotions.PeriodicLinks.det_pos_of_fixed_line`: a linear map of finite order of a space of
  dimension three that fixes the vectors of one line only has positive determinant.
* `FurtherNotions.PeriodicLinks.det_pos_of_fixedPoints_eq`: the differential at a point of the knot.
* `FurtherNotions.PeriodicLinks.preserves_of_fixedPoints_eq`: the map preserves orientation.
-/

open Set Filter Function Module Knot
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PeriodicLinks

/-- A linear map of finite order of a real vector space of dimension three whose fixed vectors form
a line has positive determinant. -/
theorem det_pos_of_fixed_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3) {A : E →ₗ[ℝ] E} {n : ℕ} (hn : n ≠ 0)
    (hA : A ^ n = 1) {v : E} (hv : v ≠ 0) (hAv : A v = v)
    (hline : ∀ u, A u = u → ∃ c : ℝ, u = c • v) : 0 < A.det := by
  by_contra hd
  have h0 : A.det ≠ 0 := fun h => by
    have h1 := congrArg LinearMap.det hA
    rw [map_pow, h, zero_pow hn, map_one] at h1
    exact zero_ne_one h1
  have hneg : A.det < 0 := lt_of_le_of_ne (not_lt.1 hd) h0
  obtain ⟨L, k, -, -, hL⟩ := LinearMap.exists_rotation_coordinates hdim (A := -A) (n := 2 * n)
    (by omega) (by rw [(even_two_mul n).neg_pow, mul_comm, pow_mul, hA, one_pow])
    (by rw [← neg_one_smul ℝ A, LinearMap.det_smul, hdim]; linarith)
    (fun h => hv (by
      have h1 := LinearMap.congr_fun h v
      rw [LinearMap.neg_apply, hAv, Module.End.one_apply, neg_eq_iff_add_eq_zero,
        ← two_smul ℝ] at h1
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero))
  have h1 := hL v
  rw [LinearMap.neg_apply, hAv, map_neg] at h1
  have hv1 : (L v).1 = 0 := self_eq_neg.1 (congrArg Prod.fst h1).symm
  have h2 : -(L v).2 = _ * (L v).2 := congrArg Prod.snd h1
  have hv2 : (L v).2 ≠ 0 := fun h => hv (L.injective (by rw [map_zero]; exact Prod.ext hv1 h))
  obtain ⟨c, hc⟩ := hline (L.symm (0, Complex.I * (L v).2)) (neg_injective (L.injective (by
    rw [← LinearMap.neg_apply, hL, map_neg, L.apply_symm_apply]
    refine Prod.ext (by simp) ?_
    show _ * (Complex.I * (L v).2) = -(Complex.I * (L v).2)
    rw [mul_left_comm, ← h2, mul_neg])))
  have h3 := congrArg (fun u => (L u).2) hc
  simp only [L.apply_symm_apply, map_smul, Prod.smul_snd, Complex.real_smul] at h3
  have h4 := congrArg Complex.im (mul_right_cancel₀ hv2 h3)
  simp at h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} {g : M → M} {p : ℕ}

/-- The differential of a map of finite order whose fixed points form a knot has positive
determinant at the points of the knot. -/
theorem det_pos_of_fixedPoints_eq (T : Tube K) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hp : p ≠ 0)
    (hper : g^[p] = id) (hfix : fixedPoints g = K.carrier) (t : ℝ)
    {A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) g (T 0 (t, 0)) v) : 0 < LinearMap.det A.toLinearMap := by
  set x := T 0 (t, 0) with hx
  have hK : ∀ s : ℝ, g (T 0 (s, 0)) = T 0 (s, 0) :=
    fun s => hfix.ge ((T.mem_carrier_iff_snd_eq_zero _).2 rfl)
  obtain ⟨ψ, B, hB, hBp, hxψ, hψx, hψs, hψi, hmaps, heq⟩ :=
    Manifold.PeriodicMap.exists_linear_chart hg hp hper (hK t)
  obtain rfl : A = B := ContinuousLinearMap.ext fun v => (hA v).trans (hB v).symm
  -- the tube read in the linear chart
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q => ψ (T 0 q) with hF
  have hTev : ∀ᶠ q in 𝓝 (t, (0 : ℂ)), T 0 q ∈ ψ.source :=
    (T.continuous 0).continuousAt.eventually_mem (ψ.open_source.mem_nhds hxψ)
  have hFd : ContDiffAt ℝ ∞ F (t, 0) := contMDiffAt_iff_contDiffAt.1
    ((hψs.contMDiffAt (ψ.open_source.mem_nhds hxψ)).comp _ (T.contMDiff_self 0 (t, 0)))
  have hF0 : F (t, 0) = 0 := hψx
  set e := fderiv ℝ F (t, 0) with he
  -- the disc coordinate read in the linear chart
  set W : EuclideanSpace ℝ (Fin 3) → ℂ := fun u => T.descend Prod.snd (ψ.symm u) with hW
  have hψ0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ψ.target := hψx ▸ ψ.map_source hxψ
  have hWd : DifferentiableAt ℝ W 0 := by
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ.symm (0 : EuclideanSpace ℝ (Fin 3)) :=
      hψi.contMDiffAt (ψ.open_target.mem_nhds hψ0)
    have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (T.descend Prod.snd) (ψ.symm 0) := by
      rw [← hψx, ψ.left_inv hxψ]
      exact T.contMDiffAt_descend (fun _ _ => rfl) contDiff_snd.contDiffAt
    exact (contMDiffAt_iff_contDiffAt.1
      (h3.comp (0 : EuclideanSpace ℝ (Fin 3)) h2)).differentiableAt (by simp)
  have hei : Injective e := by
    have h1 : T 0 =ᶠ[𝓝 (t, (0 : ℂ))] ψ.symm ∘ F := by
      filter_upwards [hTev] with q hq using (ψ.left_inv hq).symm
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (F (t, 0)) :=
      (hψi.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hxψ))).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (t, 0) :=
      (hFd.differentiableAt (by simp)).mdifferentiableAt
    intro u v huv
    apply T.mfderiv_self_injective 0 (t, 0)
    rw [h1.mfderiv_eq]
    refine (mfderiv_comp_apply _ h2 h3 u).trans (.trans ?_ (mfderiv_comp_apply _ h2 h3 v).symm)
    rw [mfderiv_eq_fderiv]
    exact congrArg _ huv
  have hes : Surjective e := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by simp)).1 hei
  have hWe : ∀ u, fderiv ℝ W 0 (e u) = u.2 := by
    intro u
    have h1 : (fun q => W (F q)) =ᶠ[𝓝 (t, (0 : ℂ))] Prod.snd := by
      filter_upwards [hTev] with q hq
      show T.descend Prod.snd (ψ.symm (ψ (T 0 q))) = q.2
      rw [ψ.left_inv hq, T.descend_apply (fun _ _ => rfl)]
    have h2 : HasFDerivAt (fun q => W (F q)) ((fderiv ℝ W 0).comp e) (t, 0) := by
      refine HasFDerivAt.comp (g := W) (f := F) _ ?_ (hFd.differentiableAt (by simp)).hasFDerivAt
      rw [hF0]; exact hWd.hasFDerivAt
    have h3 := h2.fderiv
    rw [h1.fderiv_eq, fderiv_snd] at h3
    exact (ContinuousLinearMap.ext_iff.1 h3.symm) u
  -- the direction of the knot is fixed
  have hAe : A (e (1, 0)) = e (1, 0) := by
    have h1 : HasDerivAt (fun s : ℝ => F (s, 0)) (e (1, 0)) t :=
      (hFd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ => (s, (0 : ℂ))) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
    refine (A.hasFDerivAt.comp_hasDerivAt t h1).unique (h1.congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hTev] with s hs
    exact (heq _ hs).symm.trans (congrArg ψ (hK s))
  -- and no other one is
  refine det_pos_of_fixed_line finrank_euclideanSpace_fin hp
    (by rw [← ContinuousLinearMap.toLinearMap_pow, hBp]; rfl) (v := e (1, 0))
    (fun h => by simpa using hei (h.trans (map_zero e).symm)) hAe fun u hu => ?_
  obtain ⟨q, rfl⟩ := hes u
  have hu' : A (e q) = e q := hu
  have h1 : HasDerivAt (fun r : ℝ => W (r • e q)) q.2 0 := by
    have h2 : HasDerivAt (fun r : ℝ => r • e q) (e q) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (e q)
    rw [← hWe]
    exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • e q) 0
      (by rw [zero_smul]; exact hWd.hasFDerivAt) h2
  have h3 : (fun r : ℝ => W (r • e q)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Tendsto (fun r : ℝ => r • e q) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous fun r : ℝ => r • e q by fun_prop).tendsto 0
    filter_upwards [hc.eventually_mem (ψ.open_target.mem_nhds hψ0)] with r hr
    have h4 : ψ.symm (r • e q) ∈ K.carrier := by
      refine hfix.le (ψ.injOn (hmaps (ψ.map_target hr)) (ψ.map_target hr) ?_)
      rw [heq _ (ψ.map_target hr), ψ.right_inv hr, map_smul, hu']
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h4
    show T.descend Prod.snd (ψ.symm (r • e q)) = 0
    rw [← hs, Subsingleton.elim i 0, ← T.core, T.descend_apply (fun _ _ => rfl)]
  have h5 : q.2 = 0 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h3)
  refine ⟨q.1, ?_⟩
  rw [← map_smul]
  exact congrArg e (Prod.ext (by simp) (by simp [h5]))

/-- **A diffeomorphism of finite order of a connected oriented 3-manifold whose fixed points form a
knot preserves orientation.** -/
theorem preserves_of_fixedPoints_eq [PreconnectedSpace M] (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hp : p ≠ 0) (hper : (⇑g)^[p] = id)
    (hfix : fixedPoints g = K.carrier) : o.Preserves o g := by
  have hx : g (T 0 (0, 0)) = T 0 (0, 0) := hfix.ge ((T.mem_carrier_iff_snd_eq_zero _).2 rfl)
  have hat : o.PreservesAt o g (T 0 (0, 0)) := by
    refine (Manifold.Orientation.preservesAt_or_neg o o ((g.isLocalDiffeomorph
      (T 0 (0, 0))).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right ?_
    rintro ⟨B, hB, hBo⟩
    let C : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B
    have key : ∀ z : M, z = T 0 (0, 0) →
        _root_.Orientation.reindex ℝ _ (finCongr C.finrank_eq)
          (_root_.Orientation.map _ C (o.toFun (T 0 (0, 0)))) = -o.toFun z →
        LinearMap.det C.toLinearMap < 0 := by
      rintro z rfl h
      exact (Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff C C.finrank_eq _).1 h
    exact (key _ hx hBo).not_gt (det_pos_of_fixedPoints_eq T g.contMDiff hp hper hfix 0
      (A := C.toLinearMap.toContinuousLinearMap) hB)
  exact fun y => hat.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun y _ => g.isLocalDiffeomorph y) (mem_univ _) (mem_univ y)

end FurtherNotions.PeriodicLinks
