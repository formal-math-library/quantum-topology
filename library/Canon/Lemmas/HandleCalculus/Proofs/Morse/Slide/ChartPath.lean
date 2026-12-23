/-
A path of coordinates at a critical point between two charts in which the linear field increases.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.ChartPath.Linear

/-!
# Paths between definite charts at a critical point

Two charts centred at a critical point, in both of which the second derivative of the function
pairs each vector with its linear field positively, are joined by a smooth path of such charts,
after the axes of the second are given signs: first the linear parts are joined by definite linear
coordinates, and what is left of the change of charts, of order two at the centre, is switched
on.  Near the centre every member of the path increases the function along the linear field.

## Main results

* `HandleCalculus.ChartPath.exists_chartPath`.
-/

noncomputable section

open Set Filter Function Metric Canon Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.ChartPath

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M} {i : ℕ}
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A path of injective linear maps over a compact interval stretches all vectors uniformly. -/
theorem exists_forall_le_norm_apply {γ : ℝ → Coords n →L[ℝ] Coords n} (hγ : Continuous γ)
    (hinj : ∀ u, Injective (γ u)) :
    ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ≤ ‖γ u v‖ := by
  have hcont : Continuous fun q : ℝ × Coords n => ‖γ q.1 q.2‖ := by fun_prop
  have hpos : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : Coords n) 1, (0 : ℝ) < ‖γ q.1 q.2‖ := fun q hq =>
    norm_pos_iff.2 ((map_ne_zero_iff _ (hinj q.1)).2 (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩))
  obtain ⟨c, hc, hle⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : Coords n) 1)).exists_forall_le'
    hcont.continuousOn hpos
  refine ⟨c, hc, fun u hu v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := hle (u, ‖v‖⁻¹ • v) ⟨hu, by simp [norm_smul, hn.ne']⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
  rwa [← div_eq_inv_mul, le_div_iff₀ hn] at this

/-- The derivative along the slices of a function of two variables is continuous in both. -/
theorem continuousAt_fderiv_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × E → F} {q : ℝ × E}
    (hg : ContDiffAt ℝ 2 g q) :
    ContinuousAt (fun q : ℝ × E => fderiv ℝ (fun y => g (q.1, y)) q.2) q := by
  have e1 : (fun q' : ℝ × E => fderiv ℝ (fun y => g (q'.1, y)) q'.2) =ᶠ[𝓝 q]
      fun q' => (fderiv ℝ g q').comp (.inr ℝ ℝ E) :=
    (hg.eventually (by simp)).mono fun q' hq' => (HasFDerivAt.comp (g := g) q'.2
      (hq'.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q'.1 q'.2)).fderiv
  exact (((hg.fderiv_right (m := 1) le_rfl).continuousAt.clm_comp continuousAt_const).congr
    e1.symm)

/-- Two definite charts at a critical point are joined, up to signs of the axes of the second, by
a smooth path of definite charts in which the linear field increases the function. -/
theorem exists_chartPath (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hp : IsCriticalPoint (𝓡 n) f p)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hpe : p ∈ e.source) (he0 : e p = 0)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hpe' : p ∈ e'.source) (he'0 : e' p = 0)
    (hdef : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v (linField i v))
    (hdef' : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (f ∘ e'.symm)) 0 v (linField i v)) :
    ∃ σ : Fin n → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      ∃ r > 0, ∃ K : ℝ → Coords n → Coords n,
        ContDiffOn ℝ ∞ (uncurry K) (univ ×ˢ ball 0 r) ∧ (∀ u, K u 0 = 0) ∧
        (∀ u v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ((f ∘ e.symm) ∘ K u)) 0 v (linField i v)) ∧
        (∀ u, InjOn (K u) (ball 0 r) ∧ MapsTo (K u) (ball 0 r) e.target ∧
          ∀ y ∈ ball (0 : Coords n) r, Bijective (fderiv ℝ (K u) y) ∧
            (y ≠ 0 → 0 < fderiv ℝ ((f ∘ e.symm) ∘ K u) y (linField i y))) ∧
        (∀ u ≤ 0, ∀ y, K u y = y) ∧
        ∀ u, 1 ≤ u → ∀ y ∈ ball (0 : Coords n) r, signMap σ y ∈ e'.target ∧
          e'.symm (signMap σ y) ∈ e.source ∧ K u y = e (e'.symm (signMap σ y)) := by
  set g := f ∘ e.symm
  set h : Coords n → Coords n := e ∘ e'.symm
  set U := e'.target ∩ e'.symm ⁻¹' e.source
  have hU : IsOpen U := e'.isOpen_inter_preimage_symm e.open_source
  have h0t : (0 : Coords n) ∈ e'.target := he'0 ▸ e'.map_source hpe'
  have hsymm0 : e'.symm 0 = p := by rw [← he'0, e'.left_inv hpe']
  have h0U : (0 : Coords n) ∈ U := ⟨h0t, by rw [mem_preimage, hsymm0]; exact hpe⟩
  have h0e : (0 : Coords n) ∈ e.target := he0 ▸ e.map_source hpe
  have hh0 : h 0 = 0 := by simp [h, hsymm0, he0]
  have hh : ∀ y ∈ U, ContDiffAt ℝ ∞ h y := fun y hy =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas he hy.2).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas he' hy.1))
  have hg2 : ∀ y ∈ e.target, ContDiffAt ℝ 2 g y := fun y hy => contDiffAt_comp_symm hf he hy
  have hg0 : fderiv ℝ g 0 = 0 := by
    have := (fderiv_comp_symm_eq_zero_iff he hf hpe).1 hp
    rwa [he0] at this
  -- the second chart read through the first
  set C := fderiv ℝ h 0
  set H := fderiv ℝ (fderiv ℝ g) 0
  have hH' : ∀ u v, fderiv ℝ (fderiv ℝ (f ∘ e'.symm)) 0 u v = H (C u) (C v) := by
    intro u v
    have hev : f ∘ e'.symm =ᶠ[𝓝 0] g ∘ h := (hU.eventually_mem h0U).mono fun y hy => by
      simp [g, h, e.left_inv hy.2]
    rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_apply (φ := h) (by rw [hh0]; exact hg2 0 h0e)
      ((hh 0 h0U).of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hh0]; exact hg0), hh0]
  have hs : ∀ u v, H u v = H v u := fun u v => ((hg2 0 h0e).isSymmSndFDerivAt (by simp)).eq u v
  have h1 : IsDefinite H i (ContinuousLinearMap.id ℝ _) := fun v hv => by
    simpa [linFieldCLM_apply] using hdef v hv
  have hC : IsDefinite H i C := fun v hv => by
    rw [linFieldCLM_apply, ← hH']
    exact hdef' v hv
  obtain ⟨σ, hσ, γ, hγ, hγ0, hγ1, hγd⟩ := exists_path_isDefinite hs h1 hC
  refine ⟨σ, hσ, ?_⟩
  set S := signMap σ
  set a : ℝ → ℝ := fun u => smoothTransition (2 * u - 1)
  set R : Coords n → Coords n := fun y => h (S y) - C (S y)
  set K : ℝ → Coords n → Coords n := fun u y => γ (2 * u) y + a u • R y
  have hRd : HasFDerivAt R (0 : Coords n →L[ℝ] Coords n) (0 : Coords n) := by
    have hd : HasFDerivAt h C (S 0) := by
      rw [map_zero]
      exact ((hh 0 h0U).differentiableAt (by simp)).hasFDerivAt
    have h := (hd.comp (0 : Coords n) S.hasFDerivAt).sub (C.comp S).hasFDerivAt
    rw [sub_self] at h
    exact h
  have hR0 : R 0 = 0 := by simp [R, hh0]
  have hK0 : ∀ u, K u 0 = 0 := fun u => by simp [K, hR0]
  have hKd0 : ∀ u, fderiv ℝ (K u) 0 = γ (2 * u) := fun u => by
    have h₁ : HasFDerivAt (⇑(γ (2 * u))) (γ (2 * u)) (0 : Coords n) := (γ (2 * u)).hasFDerivAt
    have := h₁.add (hRd.const_smul (a u))
    rw [smul_zero, add_zero] at this
    exact this.fderiv
  have hKle : ∀ u ≤ 0, ∀ y, K u y = y := fun u hu y => by
    simp [K, a, hγ0 _ (by linarith : 2 * u ≤ 0),
      smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith)]
  have hKge : ∀ u, 1 ≤ u → ∀ y, K u y = h (S y) := fun u hu y => by
    simp [K, a, R, S, hγ1 _ (by linarith : 1 ≤ 2 * u),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * u - 1 by linarith)]
  -- only the times in the unit interval matter
  have hproj : ∀ u, K u = K (max 0 (min u 1)) := fun u => by
    funext y
    rcases le_total u 0 with hu | hu
    · rw [hKle u hu, hKle _ (by simp [hu])]
    rcases le_total 1 u with hu' | hu'
    · rw [hKge u hu', hKge _ (by simp [hu'])]
    · simp [hu, hu']
  set V := S ⁻¹' U
  have hV : IsOpen V := hU.preimage S.continuous
  have h0V : (0 : Coords n) ∈ V := by simpa [V] using h0U
  have hKs : ContDiffOn ℝ ∞ (uncurry K) (univ ×ˢ V) := by
    intro q hq
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × Coords n => h (S q.2)) q :=
      ContDiffAt.comp (g := h) q (hh _ hq.2) (S.contDiff.comp contDiff_snd).contDiffAt
    have hlin : ContDiffAt ℝ ∞ (fun q : ℝ × Coords n => γ (2 * q.1) q.2) q :=
      ((hγ.comp (contDiff_const.mul contDiff_fst)).clm_apply contDiff_snd).contDiffAt
    have ha : ContDiffAt ℝ ∞ (fun q : ℝ × Coords n => a q.1) q :=
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).contDiffAt
    exact (hlin.add (ha.smul (h2.sub ((C.comp S).contDiff.comp contDiff_snd).contDiffAt)))
      |>.contDiffWithinAt
  have hKat : ∀ u, ∀ y ∈ V, ContDiffAt ℝ ∞ (uncurry K) (u, y) := fun u y hy =>
    hKs.contDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hy⟩)
  -- the uniform neighbourhood of the centre
  obtain ⟨c, hc, hcle⟩ := exists_forall_le_norm_apply (γ := fun u => γ (2 * u))
    (hγ.continuous.comp (continuous_const.mul continuous_id)) fun u => (hγd (2 * u)).bijective.1
  have hslice : ∀ t, ContDiffAt ℝ 2 (K t) 0 := fun t =>
    ((hKat t 0 h0V).comp (0 : Coords n) (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdefK : ∀ u v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (g ∘ K u)) 0 v (linField i v) := by
    intro u v hv
    rw [fderiv_fderiv_comp_apply (by rw [hK0]; exact hg2 0 h0e) (hslice u)
      (by rw [hK0]; exact hg0), hK0, hKd0, ← linFieldCLM_apply]
    exact hγd (2 * u) v hv
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 ((0 : Coords n), u), q.1 ∈ V ∧
      K q.2 q.1 ∈ e.target ∧ ‖fderiv ℝ (K q.2) q.1 - γ (2 * q.2)‖ < c / 2 ∧
      (q.1 ≠ 0 → 0 < fderiv ℝ (g ∘ K q.2) q.1 (linField i q.1)) := by
    intro u _
    have hswap : Tendsto Prod.swap (𝓝 ((0 : Coords n), u)) (𝓝 (u, (0 : Coords n))) :=
      continuous_swap.tendsto _
    refine hswap.eventually (p := fun q : ℝ × Coords n => q.2 ∈ V ∧
      K q.1 q.2 ∈ e.target ∧ ‖fderiv ℝ (K q.1) q.2 - γ (2 * q.1)‖ < c / 2 ∧
      (q.2 ≠ 0 → 0 < fderiv ℝ (g ∘ K q.1) q.2 (linField i q.2))) ?_
    have hV' : ∀ᶠ q in 𝓝 (u, (0 : Coords n)), q.2 ∈ V :=
      continuousAt_snd.eventually (hV.eventually_mem h0V)
    have hKc : ∀ᶠ q in 𝓝 (u, (0 : Coords n)), K q.1 q.2 ∈ e.target :=
      (hKat u 0 h0V).continuousAt.eventually (e.open_target.eventually_mem (by
        rw [uncurry_apply_pair, hK0]; exact h0e))
    have hd : ∀ᶠ q in 𝓝 (u, (0 : Coords n)),
        ‖fderiv ℝ (K q.1) q.2 - γ (2 * q.1)‖ < c / 2 := by
      refine (((continuousAt_fderiv_snd ((hKat u 0 h0V).of_le
        (WithTop.coe_le_coe.2 le_top))).sub
          ((hγ.continuous.comp (continuous_const.mul continuous_fst)).continuousAt)).norm).eventually
        (eventually_lt_nhds ?_)
      show ‖fderiv ℝ (fun y => K u y) 0 - γ (2 * u)‖ < c / 2
      simp [hKd0, hc]
    have hgK : ∀ᶠ q in 𝓝 (u, (0 : Coords n)),
        ContDiffAt ℝ 2 (fun q : ℝ × Coords n => g (K q.1 q.2)) q :=
      (hV'.and hKc).mono fun q hq => ContDiffAt.comp (g := g) q (hg2 _ hq.2)
        ((hKat q.1 q.2 hq.1).of_le (WithTop.coe_le_coe.2 le_top))
    have hcrit : ∀ t, fderiv ℝ (fun y => g (K t y)) 0 = 0 := fun t => by
      show fderiv ℝ (g ∘ K t) 0 = 0
      rw [fderiv_comp _ (by rw [hK0]; exact (hg2 0 h0e).differentiableAt (by simp))
        ((hslice t).differentiableAt (by simp)), hK0, hg0, ContinuousLinearMap.zero_comp]
    have hpos := eventually_fderiv_linField_pos (i := i) hgK (.of_forall hcrit) (hdefK u)
    exact hV'.and (hKc.and (hd.and hpos))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun y u => y ∈ V ∧ K u y ∈ e.target ∧ ‖fderiv ℝ (K u) y - γ (2 * u)‖ < c / 2 ∧
        (y ≠ 0 → 0 < fderiv ℝ (g ∘ K u) y (linField i y))) hnear)
  have hmem : ∀ u, max 0 (min u 1) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  refine ⟨r, hr, K, hKs.mono (prod_mono Subset.rfl fun y hy =>
    (hball y hy 0 (left_mem_Icc.2 zero_le_one)).1), hK0, hdefK, fun u => ?_, hKle,
    fun u hu y hy => ?_⟩
  · rw [hproj u]
    set w := max 0 (min u 1)
    have hw := hmem u
    refine ⟨fun x hx y hy hxy => ?_, fun y hy => (hball y hy w hw).2.1, fun y hy => ?_⟩
    · have hle := (convex_ball (0 : Coords n) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := K w) (f' := fderiv ℝ (K w)) (φ := γ (2 * w))
        (fun z hz => (((hKat w z (hball z hz w hw).1).comp z
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => (hball z hz w hw).2.2.1.le) hx hy
      have hlo := hcle w hw (y - x)
      rw [hxy, sub_self, zero_sub, norm_neg] at hle
      by_contra hne
      have : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      nlinarith
    · obtain ⟨-, -, hd, hpos⟩ := hball y hy w hw
      refine ⟨?_, hpos⟩
      have hinj : Injective (fderiv ℝ (K w) y) := (injective_iff_map_eq_zero _).2 fun v hv => by
        by_contra hne
        have hlo := hcle w hw v
        have hop := (fderiv ℝ (K w) y - γ (2 * w)).le_opNorm v
        rw [sub_apply, hv, zero_sub, norm_neg] at hop
        nlinarith [norm_pos_iff.2 hne, norm_nonneg (γ (2 * w) v)]
      exact ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (K w) y).toLinearMap)).1 hinj⟩
  · have hyV := (hball y hy 0 (left_mem_Icc.2 zero_le_one)).1
    exact ⟨hyV.1, hyV.2, hKge u hu y⟩

end HandleCalculus.ChartPath

end
