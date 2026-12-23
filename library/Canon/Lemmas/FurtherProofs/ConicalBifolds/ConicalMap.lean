/-
Homogeneous conformal quotient maps of space by even sign changes.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConformalSphere
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldSymmetry

/-!
# Conformal quotients by even sign changes

A homogeneous map of space which identifies the quotient by the even sign changes of the coordinates
with space and is conformal on spheres is one of the standard quotient maps.

## Main results

* `FoamBifolds.eq_fold_or_eq_fold_neg`
* `FoamBifolds.contDiffAt_of_eq_fold`: the directions depend smoothly on parameters.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas
open FurtherProofs.WebHomology

noncomputable section

namespace FoamBifolds

/-- Radial extensions of Lorentz maps are conformal on spheres. -/
theorem norm_fderiv_radial {L : (ℝ × Space) →ₗ[ℝ] ℝ × Space}
    (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b)
    (h : ∀ x : Space, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) {x w : Space}
    (hx : x ≠ 0) (hw : ⟪x, w⟫ = 0) :
    ‖fderiv ℝ (radial L) x w‖ = ‖x‖ / (L (‖x‖, x)).1 * ‖w‖ := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h0 : (fun t : ℝ => x + t • w) 0 = x := by simp
  have h2 : HasDerivAt (fun t : ℝ => ‖x + t • w‖) 0 0 := by
    have h3 := h1.norm_sq.sqrt (by simpa using hx)
    simpa [hw] using h3
  have h3 : HasDerivAt (fun t : ℝ => L (‖x + t • w‖, x + t • w)) (L (0, w)) 0 :=
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.prodMk h1)
  have h4 := (show HasFDerivAt (radial L) (fderiv ℝ (radial L) x) (x + (0 : ℝ) • w) by
    simpa using (smoothNear_radial h hx).differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
  have h5 : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ≠ 0 := h1.continuousAt.eventually_ne (by simpa using hx)
  have h6 := norm_sq_deriv_of_null h3 h2 (by simpa using (h x hx).1)
    (by filter_upwards [h5] with t ht using (h _ ht).2) h4
  have h7 := (h x hx).1
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h6, hL, mul_pow]
  simp [lorentz_apply]

/-- There are vectors at a right angle. -/
theorem exists_ne_zero_inner_eq_zero (x : Space) : ∃ w : Space, w ≠ 0 ∧ ⟪x, w⟫ = 0 := by
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · exact ⟨pt 1 0 0, fun e => by simpa using congrArg (fun v : Space => v 0) e, by
      rw [inner_eq_coords]
      simp [h]⟩
  · refine ⟨pt (-x 1) (x 0) 0, fun e => h ⟨?_, ?_⟩, ?_⟩
    · simpa using congrArg (fun v : Space => v 1) e
    · simpa using congrArg (fun v : Space => v 0) e
    · rw [inner_eq_coords]
      simp
      ring

/-- If a map carries the norm to its square, then it carries vectors at a right angle to the radius
to such vectors, and no others. -/
theorem inner_fderiv_eq {f : Space → Space} (hn : ∀ v, ‖f v‖ = ‖v‖ ^ 2) {v : Space}
    (hf : DifferentiableAt ℝ f v) (w : Space) :
    ⟪f v, fderiv ℝ f v w⟫ = 2 * ‖v‖ ^ 2 * ⟪v, w⟫ := by
  have h1 := hf.hasFDerivAt.norm_sq
  have h2 := ((hasFDerivAt_id v).norm_sq.pow 2).unique (h1.congr_of_eventuallyEq
    (.of_forall fun y => by simp [hn]))
  have h3 := DFunLike.congr_fun h2 w
  simp at h3
  linarith

/-- The corner map is conformal on spheres. -/
theorem exists_norm_fderiv_corner {v : Space} (hv : v ≠ 0) :
    ∃ a : ℝ, ∀ w, ⟪v, w⟫ = 0 → ‖fderiv ℝ corner v w‖ = a * ‖w‖ := by
  have h1 : (fun x => radial LinearMap.id (corner x)) = corner := funext fun x => by
    by_cases h : corner x = 0 <;> simp [radial, h]
  have h2 (w : Space) : stretch Finset.univ 0 w = 0 := coord_ext fun k => by simp [stretch]
  obtain ⟨-, a, ha⟩ := (isSquareAcross_radial_corner (L := LinearMap.id) (fun _ _ => rfl)
    fun x hx => ⟨by simpa using hx, rfl⟩).2.2.2.2 (by simp) v (by rw [h2]; exact hv.symm)
  rw [h1] at ha
  exact ⟨a, fun w hw => ha w (h2 w) hw⟩

/-- **Conformal quotients by even sign changes.**  The map `R` is homogeneous and identifies the
quotient of space by the even sign changes with space; off the axes it is a local diffeomorphism
and conformal on spheres.  Then it is one of the standard quotient maps. -/
theorem eq_fold_or_eq_fold_neg {R : Space → Space} (hc : Continuous R)
    (hs : ∀ (r : ℝ) (v : Space), 0 ≤ r → R (r • v) = r ^ 2 • R v) (hn : ∀ v, ‖R v‖ = ‖v‖ ^ 2)
    (hf : ∀ v w, R v = R w ↔ ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)), w = signAct s v)
    (hd : ∀ v, IsFree (Finset.univ : Finset (Fin 3)) v → IsDiffeoAt R v ∧
      ∃ c : ℝ, ∀ w, ⟪v, w⟫ = 0 → ‖fderiv ℝ R v w‖ = c * ‖w‖) {m : Fin 3 → Space}
    (hRm : ∀ i, R (EuclideanSpace.single i 1) = m i) :
    (∀ i, ‖m i‖ = 1) ∧ (∀ i j, i ≠ j → m i ≠ m j) ∧
      ((∀ v, R v = fold m v) ∨ ∀ v, R v = fold m (-v)) := by
  have hm (i : Fin 3) : ‖m i‖ = 1 := by simp [← hRm, hn]
  have hne (i j : Fin 3) (hij : i ≠ j) : m i ≠ m j := fun h => by
    rw [← hRm, ← hRm] at h
    obtain ⟨s, -, e⟩ := (hf _ _).1 h
    simpa [hij.symm] using congrArg (fun x : Space => x j) e
  refine ⟨hm, hne, ?_⟩
  have hfib (x y : Space) : R x = R y ↔ corner x = corner y :=
    (hf x y).trans (corner_eq_iff x y).symm
  let Θ : Space → Space := fun x => R (surjInv surjective_corner x)
  have hΘ (x : Space) : Θ (corner x) = R x := (hfib _ _).2 (surjInv_eq surjective_corner _)
  let T : Space → Space := fun x => radial (rayInverse m) (Θ x)
  have hT (x : Space) : T (corner x) = radial (rayInverse m) (R x) := by simp only [T, hΘ]
  have hfut (x : Space) (hx : x ≠ 0) := future_rayInverse hm hne hx
  have hback (x : Space) : radial (rayMap m) (radial (rayInverse m) x) = x :=
    (rayHomeomorph hm hne).right_inv x
  have hTc : Continuous T := (continuous_radial hfut).comp <|
    (isOpenMap_corner.isQuotientMap continuous_corner surjective_corner).continuous_iff.2 <| by
      rwa [show Θ ∘ corner = R from funext hΘ]
  have hTi : Injective T := fun x y e => by
    obtain ⟨x, rfl⟩ := surjective_corner x
    obtain ⟨y, rfl⟩ := surjective_corner y
    rw [hT, hT] at e
    rw [← hfib, ← hback (R x), e, hback]
  have hTs (r : ℝ) (x : Space) (hr : 0 ≤ r) : T (r • x) = r • T x := by
    obtain ⟨x, rfl⟩ := surjective_corner x
    rw [← Real.sq_sqrt hr, ← corner_smul (Real.sqrt_nonneg r), hT, hT, hs _ _ (Real.sqrt_nonneg r),
      radial_smul _ (sq_nonneg _)]
  have hTn (x : Space) : ‖T x‖ = ‖x‖ := by
    obtain ⟨x, rfl⟩ := surjective_corner x
    rw [hT, norm_radial hfut, hn, norm_corner, norm_sq_eq]
  have hTd (i : Fin 3) : T (modelDirections i) = modelDirections i := by
    have h1 : corner (EuclideanSpace.single i 1) = modelDirections i := by
      simpa using corner_axis i 1
    rw [← h1, hT, hRm, h1, ← radial_rayMap_modelDirections hm hne]
    exact (rayHomeomorph hm hne).left_inv _
  have hTD (x : Space) (hx : x ∉ rays modelDirections) : ContDiffAt ℝ ∞ T x ∧
      ∃ k : ℝ, 0 < k ∧ ∀ w, ⟪x, w⟫ = 0 → ‖fderiv ℝ T x w‖ = k * ‖w‖ := by
    obtain ⟨v, rfl⟩ := surjective_corner x
    have hv : IsFree (Finset.univ : Finset (Fin 3)) v := by
      by_contra h
      exact hx ((corner_mem_rays_iff v).2 h)
    have hx0 : corner v ≠ 0 := (corner_mem_recoveryDomain hv).1
    have hv0 : v ≠ 0 := fun h => hx0 (by rw [h, corner_zero])
    have hR0 : R v ≠ 0 := fun h => hv0 (by simpa [h] using (hn v).symm)
    obtain ⟨hRv, c, hcw⟩ := hd v hv
    have hG : IsDiffeoAt (radial (rayInverse m)) (R v) :=
      .of_leftInverse (g := radial (rayMap m)) (smoothNear_radial hfut hR0)
        (smoothNear_radial (fun _ => future_rayMap hm hne) fun h => hR0 (by
          rw [← hback (R v), h]
          simp [radial])).differentiableAt (.of_forall hback)
    have h1 : IsDiffeoAt (fun y => T (corner y)) v := (hG.comp hRv).congr (.of_forall hT)
    have hcv := isDiffeoAt_corner hv
    have h2 : IsDiffeoAt T (corner v) := isDiffeoAt_iff.2
      (Manifold.isLocalDiffeomorphAt_of_comp_right (isDiffeoAt_iff.1 hcv) (isDiffeoAt_iff.1 h1))
    obtain ⟨a, ha⟩ := exists_norm_fderiv_corner hv0
    obtain ⟨w₀, hw₀, hvw₀⟩ := exists_ne_zero_inner_eq_zero v
    have hpos {f : Space → Space} {b : ℝ} (hf : IsDiffeoAt f v)
        (hb : ‖fderiv ℝ f v w₀‖ = b * ‖w₀‖) : 0 < b := by
      refine pos_of_mul_pos_left (b := ‖w₀‖) ?_ (norm_nonneg _)
      exact hb ▸ norm_pos_iff.2 fun h => hw₀ (hf.bij.1 (h.trans (map_zero _).symm))
    have ha0 := hpos hcv (ha _ hvw₀)
    have hc0 := hpos hRv (hcw _ hvw₀)
    have hg0 := (hfut _ hR0).1
    have hR0' := norm_pos_iff.2 hR0
    refine ⟨h2.smooth.contDiffAt, ‖R v‖ / (rayInverse m (‖R v‖, R v)).1 * c / a, by positivity,
      fun w hw => ?_⟩
    obtain ⟨w, rfl⟩ := hcv.bij.2 w
    have hvw : ⟪v, w⟫ = 0 := by
      rw [inner_fderiv_eq (fun v => (norm_corner v).trans (norm_sq_eq v).symm)
        hcv.differentiableAt] at hw
      exact (mul_eq_zero.1 hw).resolve_left (by positivity)
    have h3 := hG.differentiableAt.hasFDerivAt.comp v hRv.differentiableAt.hasFDerivAt
    have h3 := (h2.differentiableAt.hasFDerivAt.comp v hcv.differentiableAt.hasFDerivAt).unique
      (h3.congr_of_eventuallyEq (.of_forall hT))
    have h4 : fderiv ℝ T (corner v) (fderiv ℝ corner v w) =
        fderiv ℝ (radial (rayInverse m)) (R v) (fderiv ℝ R v w) := DFunLike.congr_fun h3 w
    rw [h4, norm_fderiv_radial (fun a b => by rw [← lorentz_rayMap hm hne,
      rayMap_rayInverse hm hne, rayMap_rayInverse hm hne]) hfut hR0 (by
        rw [inner_fderiv_eq hn hRv.differentiableAt, hvw, mul_zero]), hcw _ hvw, ha _ hvw]
    field_simp
  obtain h | h := eq_or_eq_mirror hTc hTi hTs hTn hTd hTD
  · exact .inl fun v => by rw [← hback (R v), ← hT, h, fold]
  · exact .inr fun v => by rw [← hback (R v), ← hT, h, fold, corner_neg, mirror]

/-- Lorentz maps on the plane of the model rays, by their values at three directions of it. -/
theorem radial_radial_rayMap {M : (ℝ × Space) →ₗ[ℝ] ℝ × Space}
    (hM : ∀ a b, lorentz (M a) (M b) = lorentz a b)
    (h : ∀ x : Space, x ≠ 0 → 0 < (M (‖x‖, x)).1 ∧ ‖(M (‖x‖, x)).2‖ = (M (‖x‖, x)).1)
    {p : Fin 3 → Space} (hp : ∀ i, ‖p i‖ = 1) (hpne : ∀ i j, i ≠ j → p i ≠ p j) {y : Space}
    (hy : mirror y = y) :
    radial M (radial (rayMap p) y) = radial (rayMap fun i => radial M (p i)) y := by
  let t (i : Fin 3) : ℝ := (M (1, p i)).1
  have ht (i : Fin 3) : 0 < t i ∧ M (1, p i) = t i • (1, radial M (p i)) := by
    have h1 := (h (p i) (norm_ne_zero_iff.1 (by simp [hp]))).1
    rw [hp] at h1
    refine ⟨h1, Prod.ext (by simp [t]) ?_⟩
    simp [radial, hp, t, smul_smul, h1.ne']
  have hμ (i : Fin 3) : ‖radial M (p i)‖ = 1 := (norm_radial h _).trans (hp i)
  have hμne (i j : Fin 3) (hij : i ≠ j) : radial M (p i) ≠ radial M (p j) := fun e => by
    have h1 : M (1, p i) = M ((t i / t j) • (1, p j)) := by
      rw [map_smul, (ht i).2, (ht j).2, e, smul_smul, div_mul_cancel₀ _ (ht j).1.ne']
    have h2 := injective_of_lorentz hM h1
    have h3 : 1 = t i / t j := by simpa using congrArg Prod.fst h2
    exact hpne i j hij (by simpa [← h3] using congrArg Prod.snd h2)
  rw [radial_radial _ fun _ => future_rayMap hp hpne]
  obtain h1 | h1 := eq_or_eq_comp_mirror (N := M ∘ₗ rayMap p) (lorentz_rayMap hμ hμne)
    (fun a b => by simp only [LinearMap.comp_apply, hM, lorentz_rayMap hp hpne]) fun i => ⟨
      rayScale p i * t i / rayScale (fun i => radial M (p i)) i, div_pos
        (mul_pos (rayScale_pos hp hpne i) (ht i).1) (rayScale_pos hμ hμne i), by
      rw [LinearMap.comp_apply, rayMap_modelDirections, rayMap_modelDirections, map_smul, (ht i).2,
        smul_smul, smul_smul, div_mul_cancel₀ _ (rayScale_pos hμ hμne i).ne']⟩
  · rw [show M ∘ₗ rayMap p = _ from LinearMap.ext h1]
  · rw [radial, radial, h1, hy]

/-- Three directions in the plane of the model rays. -/
def planeDirections : Fin 3 → Space := ![pt 0 0 (-1), pt (3 / 5) 0 (4 / 5), pt (-3 / 5) 0 (4 / 5)]

/-- The directions of a family of standard quotient maps depend smoothly on parameters if the maps
do, off the axes. -/
theorem contDiffAt_of_eq_fold {R : ℝ → Space → Space} {m : ℝ → Fin 3 → Space} {s₀ : ℝ}
    (hm : ∀ᶠ s in 𝓝 s₀, (∀ i, ‖m s i‖ = 1) ∧ (∀ i j, i ≠ j → m s i ≠ m s j) ∧
      ((∀ v, R s v = fold (m s) v) ∨ ∀ v, R s v = fold (m s) (-v)))
    (hR : ∀ v, IsFree (Finset.univ : Finset (Fin 3)) v → ContDiffAt ℝ ∞ (fun s => R s v) s₀) :
    ContDiffAt ℝ ∞ m s₀ := by
  have hp (i : Fin 3) : ‖planeDirections i‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_sq_eq]
    fin_cases i <;> simp [planeDirections, sq3] <;> norm_num
  have hpne (i j : Fin 3) (hij : i ≠ j) : planeDirections i ≠ planeDirections j := fun e => by
    have h0 := congrArg (fun x : Space => x 0) e
    fin_cases i <;> fin_cases j <;> simp [planeDirections] at hij h0 <;> linarith
  have hpr (i : Fin 3) : planeDirections i ∉ rays modelDirections := by
    rintro ⟨k, t, ht, e⟩
    have h1 := congrArg norm e
    rw [hp, norm_smul, norm_modelDirections, mul_one, Real.norm_of_nonneg ht] at h1
    rw [← h1, one_smul] at e
    have h0 := congrArg (fun x : Space => x 0) e
    have h2 := congrArg (fun x : Space => x 2) e
    fin_cases i <;> fin_cases k <;> simp [planeDirections, modelDirections] at h0 h2
    linarith
  have hpm (i : Fin 3) : mirror (planeDirections i) = planeDirections i := by
    fin_cases i <;> simp [planeDirections, mirror]
  choose w hw using fun i => surjective_corner (planeDirections i)
  have hwf (i : Fin 3) : IsFree (Finset.univ : Finset (Fin 3)) (w i) := by
    by_contra h1
    exact hpr i (hw i ▸ (corner_mem_rays_iff (w i)).2 h1)
  let y (k : Fin 3) : Space := radial (rayInverse planeDirections) (modelDirections k)
  have hy (k : Fin 3) : radial (rayMap planeDirections) (y k) = modelDirections k :=
    (rayHomeomorph hp hpne).right_inv _
  have hym (k : Fin 3) : mirror (y k) = y k := by
    have h1 : y k 1 = 0 := by
      have h1 (a : ℝ × Space) : (rayInverse planeDirections a).2 1 =
          lorentz (rayMap planeDirections (0, EuclideanSpace.single 1 1)) a := by
        simp [rayInverse, Pi.single_apply]
      obtain ⟨c, h2⟩ : ∃ c : ℝ, rayMap planeDirections (0, EuclideanSpace.single 1 1) =
          c • nullNormal (planeDirections 0) (planeDirections 1) (planeDirections 2) :=
        ⟨_, by simp [rayMap, frameMap_apply]; rfl⟩
      simp only [y, radial, PiLp.smul_apply, h1, h2, map_smul, LinearMap.smul_apply]
      rw [lorentz_apply, inner_eq_coords]
      fin_cases k <;> simp [nullNormal, planeDirections, modelDirections]
    refine coord_ext fun l => ?_
    fin_cases l <;> simp [mirror, h1]
  let μ (s : ℝ) (i : Fin 3) : Space := R s (w i)
  have key : ∀ᶠ s in 𝓝 s₀, (∀ i, ‖μ s i‖ = 1) ∧ (∀ i j, i ≠ j → μ s i ≠ μ s j) ∧
      m s = fun k => radial (rayMap (μ s)) (y k) := by
    filter_upwards [hm] with s ⟨h1, h2, h3⟩
    have h4 (i : Fin 3) : μ s i = radial (rayMap (m s)) (planeDirections i) := by
      obtain h3 | h3 := h3
      · rw [← hw i]
        exact h3 (w i)
      · rw [← hpm, ← hw i, ← corner_neg]
        exact h3 (w i)
    refine ⟨fun i => ?_, fun i j hij => ?_, funext fun k => ?_⟩
    · rw [h4, norm_radial fun _ => future_rayMap h1 h2, hp]
    · rw [h4, h4]
      exact (rayHomeomorph h1 h2).injective.ne (hpne i j hij)
    · rw [← radial_rayMap_modelDirections h1 h2, ← hy, radial_radial_rayMap (lorentz_rayMap h1 h2)
        (fun _ => future_rayMap h1 h2) hp hpne (hym k), funext h4]
  obtain ⟨h1, h2, -⟩ := key.self_of_nhds
  refine (contDiffAt_pi.2 fun k => ?_ : ContDiffAt ℝ ∞
    (fun s k => radial (rayMap (μ s)) (y k)) s₀).congr_of_eventuallyEq (key.mono fun s hs => hs.2.2)
  have h3 : ContDiffAt ℝ ∞ (fun s => (μ s, y k)) s₀ :=
    (contDiffAt_pi.2 fun i => hR _ (hwf i)).prodMk contDiffAt_const
  have h4 : y k ≠ 0 := fun h => by
    have h5 := hy k
    rw [h] at h5
    simpa [radial, ← h5] using norm_modelDirections k
  exact ContDiffAt.comp (f := fun s => (μ s, y k)) s₀ (contDiffAt_radial_rayMap h1 h2 h4) h3

end FoamBifolds
