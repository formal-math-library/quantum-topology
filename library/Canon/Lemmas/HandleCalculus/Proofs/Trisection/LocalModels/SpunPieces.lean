/-
The softened pieces and the faces of spun walls.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Meridian
import Canon.Lemmas.Trisection.SphereTrisection

/-!
# The pieces of spun walls

Let zero be a regular value of a function `A` of the equator.  For a large slope the softened
first piece of the spun walls is diffeomorphic to `{spun A + κ H ² ≤ 0}`, which is the model of
genus `g` if `{A ≤ 0}` is a handlebody of genus `g`; the other two softened pieces are
diffeomorphic to hemispheres.  The faces are graphs over the two sides of the equator.

## Main results

* `HandleCalculus.Trisect.exists_diffeomorph_sublevel`: sublevels of regular families.
* `HandleCalculus.Trisect.exists_map_doubled`: the model in the sphere.
* `HandleCalculus.Trisect.exists_diffeomorph_doubled`: the softened first piece.
* `HandleCalculus.Trisect.exists_map_hemisphere`: the other softened pieces.
* `HandleCalculus.Trisect.exists_map_graph`: the faces.
-/

noncomputable section

open Set Filter Metric Canon Trisection.SphereTrisection
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The sublevels at the ends of a family of regular levels are diffeomorphic. -/
theorem exists_diffeomorph_sublevel {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u x = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) (G u) x ≠ 0) :
    ∃ Ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, Ψ '' {x | G 0 x ≤ 0} = {x | G 1 x ≤ 0} := by
  set W : ℝ → WallTriple M := fun u => ⟨G u, fun _ => -1, fun _ => 1⟩
  have hW : WallTriple.IsSmoothFamily W := ⟨hG, contMDiff_const, contMDiff_const⟩
  have hp : ∀ u, (W u).piece 0 = {x | G u x ≤ 0} := fun u => by
    ext x; simp [W, WallTriple.piece]
  suffices h : ∀ u ∈ Icc (0 : ℝ) 1, (W u).IsRegular by
    obtain ⟨Ψ, -, hΨ⟩ := hW.exists_isIsotopicToIdIn h
    exact ⟨Ψ, by rw [← hp, ← hp]; exact hΨ 0⟩
  intro u hu
  have hn : ∀ x, (W u).right x = 0 → False := fun x h => by simp [W] at h
  refine ⟨hG.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const, contMDiff_const,
    fun x hx _ => hreg u hu x hx, fun x hx => (hn x hx).elim, fun x hx => by simp [W] at hx,
    fun x _ _ => one_pos, fun x _ hx => by simp [W] at hx; linarith,
    fun x _ hx => (hn x hx).elim, fun x _ hx => by simp [W] at hx; linarith,
    fun x _ _ => one_pos, fun x _ hx => (hn x hx).elim, fun x _ hx => (hn x hx).elim⟩

theorem contMDiff_latitude :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 :=
  (EuclideanSpace.proj 4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
    contMDiff_coe_sphere

/-- Near a regular level the function stays regular. -/
theorem exists_regular_margin {A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) (hreg : ∀ q, A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0) :
    ∃ δ > 0, ∀ q, |A q| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0 := by
  set Z := {q | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q = 0}
  have hZ : IsClosed Z := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q (hq : ¬ _ = _) => ?_)
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) q
    have hqe : q ∈ e.source := mem_chart_source _ q
    have hsymm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)
    have ha : ContDiffOn ℝ ∞ (A ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hA.comp_contMDiffOn hsymm)
    have hd : fderiv ℝ (A ∘ e.symm) (e q) ≠ 0 := by
      have e' := ((hA q).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).mfderiv
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ] at e'
      intro h0
      exact hq (e'.trans h0)
    filter_upwards [e.open_source.mem_nhds hqe, (e.continuousAt hqe).preimage_mem_nhds
      ((((ha.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
        (e.open_target.mem_nhds (e.map_source hqe)))).eventually_ne hd)] with y hy hy' h0
    refine hy' ?_
    have hc := mfderiv_comp (g := A) (f := e.symm) (e y) ((hA _).mdifferentiableAt (by simp))
      ((hsymm.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp))
    rw [e.left_inv hy, show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A y = 0 from h0, mfderiv_eq_fderiv] at hc
    exact hc.trans (ContinuousLinearMap.zero_comp _)
  rcases Z.eq_empty_or_nonempty with hZe | hne
  · exact ⟨1, one_pos, fun q _ h0 => (hZe.le h0 : q ∈ (∅ : Set _))⟩
  obtain ⟨z, hz, hmin⟩ := hZ.isCompact.exists_isMinOn hne hA.continuous.abs.continuousOn
  exact ⟨|A z|, abs_pos.2 fun h0 => hreg z h0 hz, fun q hq h0 => (hmin h0).not_gt hq⟩

variable {A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- The spun function at height below one half. -/
theorem spun_eq_of_abs_le (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) {p : S4}
    (hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| ≤ 1 / 2) : spun A p = A (sphereRay p) := by
  rw [spun, heightCutoff_eq_one hp, one_mul]

/-- The spun function has the bounds of the function. -/
theorem abs_spun_le {K : ℝ} (hK : ∀ q, |A q| ≤ K) (p : S4) : |spun A p| ≤ K := by
  rw [spun, abs_mul, abs_of_nonneg (show 0 ≤ heightCutoff _ from Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hK _)

/-- The derivative along the meridians of spun functions of the height. -/
theorem hasDerivAt_spun_meridian (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) {φ : ℝ → ℝ}
    {d t : ℝ} (hφ : HasDerivAt φ d t) (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ht : |t| < 1 / 2) :
    HasDerivAt (fun s => spun A (meridian q s) + φ ((meridian q s : EuclideanSpace ℝ (Fin 5)) 4))
      d t := by
  refine (hφ.const_add (A q)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_abs.tendsto t).eventually (eventually_lt_nhds ht)] with s hs
  rw [spun_meridian A q hs.le, meridian_four q (by linarith)]

/-- A spun function of the height is regular where its derivative in the height does not vanish, or
where the function of the equator is regular. -/
theorem differential_spun_add_ne_zero (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {p : S4} (hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 / 2)
    (h : deriv φ ((p : EuclideanSpace ℝ (Fin 5)) 4) ≠ 0 ∨
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A (sphereRay p) ≠ 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ)
      (fun y => spun A y + φ ((y : EuclideanSpace ℝ (Fin 5)) 4)) p ≠ 0 := by
  set G := fun y : S4 => spun A y + φ ((y : EuclideanSpace ℝ (Fin 5)) 4)
  have hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G :=
    (contMDiff_spun hA).add (hφ.contMDiff.comp contMDiff_latitude)
  set q := sphereRay p
  set t := (p : EuclideanSpace ℝ (Fin 5)) 4
  have he : meridian q t = p := meridian_sphereRay (by linarith)
  rcases h with h | h
  · have := differential_ne_zero_of_hasDerivAt (hG.mdifferentiable (by simp))
      (hasDerivAt_meridian hG q (h := t) (by linarith)).1
      (hasDerivAt_spun_meridian A (hφ.differentiable (by simp) t).hasDerivAt q hp) h
    rwa [he] at this
  · intro h0
    have hι := (contMDiffAt_meridian_equator q (h := t) (by linarith)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine h (mfderiv_eq_zero_of_comp (G := G) (c := φ t) ((hG _).mdifferentiableAt (by simp)) hι
      (fun y => ?_) (he.symm ▸ h0))
    simp [G, spun_meridian A y hp.le, meridian_four y (show |t| ≤ 1 by linarith)]

section Handlebody

variable {g : ℕ} {f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {l : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The first three coordinates. -/
def firstThree (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) := !₂[z 0, z 1, z 2]

theorem contDiff_firstThree : ContDiff ℝ ∞ firstThree :=
  contDiff_piLp' 2 fun i => by fin_cases i <;> simp [firstThree] <;> fun_prop

/-- The standard parametrisation of `{spun A + κ H ² ≤ 0}` by the model. -/
theorem exists_map_doubled (hU : IsOpen U) (hKU : Manifold3.smoothHandlebody g ⊆ U)
    (hinj : InjOn f U) (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U) (hl : ContDiffOn ℝ ∞ l U)
    (hform : ∀ y ∈ U, 0 < l y ∧ A (f y) = l y * Surface.StandardModel.defect g y)
    (himg : f '' Manifold3.smoothHandlebody g = {q | A q ≤ 0})
    {K κ : ℝ} (hK : ∀ q, |A q| ≤ K) (hκ : 4 * K < κ) :
    ∃ G : EuclideanSpace ℝ (Fin 4) → S4,
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model g) ∧
      InjOn G (Trisection.model g) ∧
      G '' Trisection.model g =
        {p | spun A p + κ * (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 ≤ 0} := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (sphereRay (meridian 0 0)))
  have hκ0 : 0 < κ := by linarith
  set s : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => √(l y / κ)
  have hs0 : ∀ y ∈ U, 0 < s y := fun y hy => Real.sqrt_pos.2 (div_pos (hform y hy).1 hκ0)
  have hssq : ∀ y ∈ U, κ * s y ^ 2 = l y := fun y hy => by
    simp only [s]
    rw [Real.sq_sqrt (div_pos (hform y hy).1 hκ0).le, mul_div_cancel₀ _ hκ0.ne']
  have hs : ContDiffOn ℝ ∞ s U :=
    (hl.div_const κ).sqrt fun y hy => (div_pos (hform y hy).1 hκ0).ne'
  set G : EuclideanSpace ℝ (Fin 4) → S4 := fun z =>
    meridian (f (firstThree z)) (z 3 * s (firstThree z)) with hGdef
  have hheight : ∀ z, Model.height g z =
      Surface.StandardModel.defect g (firstThree z) + z 3 ^ 2 := fun z => by
    simp [Model.height, Surface.StandardModel.defect, firstThree]; ring
  have hmodel : ∀ z ∈ Trisection.model g, firstThree z ∈ Manifold3.smoothHandlebody g ∧
      |z 3 * s (firstThree z)| < 1 / 2 := fun z hz => by
    have h0 := Model.mem_model_iff.1 hz
    rw [hheight] at h0
    have hmem : firstThree z ∈ Manifold3.smoothHandlebody g := by
      rw [Manifold3.smoothHandlebody_eq]
      show _ ≤ (0 : ℝ)
      nlinarith [sq_nonneg (z 3)]
    refine ⟨hmem, ?_⟩
    obtain ⟨hlp, hle⟩ := hform _ (hKU hmem)
    have hb := hK (f (firstThree z))
    rw [hle, abs_le] at hb
    have : κ * (z 3 * s (firstThree z)) ^ 2 ≤ K := by
      rw [mul_pow, mul_left_comm, hssq _ (hKU hmem)]
      nlinarith
    have h2 : (z 3 * s (firstThree z)) ^ 2 < (1 / 2) ^ 2 := by
      rw [← mul_lt_mul_iff_right₀ hκ0]
      linarith
    rw [← sq_abs] at h2
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
  refine ⟨G, fun z => ?_, fun z hz z' hz' he => ?_, ?_⟩
  · obtain ⟨hz0, hz1⟩ := hmodel z.1 z.2
    obtain ⟨Φ, hzΦ, hΦ⟩ := hf ⟨_, hKU hz0⟩
    have hS : IsOpen {x : EuclideanSpace ℝ (Fin 4) | firstThree x ∈ Φ.source ∩ U} :=
      (Φ.open_source.inter hU).preimage contDiff_firstThree.continuous
    have hsz : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) => x 3 * s (firstThree x))
        {x | firstThree x ∈ Φ.source ∩ U} :=
      ((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffOn).mul
        (hs.comp contDiff_firstThree.contDiffOn fun x hx => hx.2)
    have hH : IsOpen {p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1} :=
      isOpen_lt contMDiff_latitude.continuous.abs continuous_const
    have hray : ContMDiffOn (𝓡 4) (𝓡 3) ∞ sphereRay
        {p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1} := fun p hp =>
      (contMDiffAt_sphereRay hp).contMDiffWithinAt
    have hT : IsOpen ({p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1} ∩
        sphereRay ⁻¹' Φ.target) :=
      hray.continuousOn.isOpen_inter_preimage hH Φ.open_target
    have hinv : ContMDiffOn (𝓡 4) (𝓡 3) ∞ (fun p => Φ.invFun (sphereRay p))
        ({p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1} ∩ sphereRay ⁻¹' Φ.target) :=
      Φ.contMDiffOn_invFun.comp (hray.mono inter_subset_left) fun p hp => hp.2
    refine ⟨{
      toFun := G
      invFun := fun p => !₂[Φ.invFun (sphereRay p) 0, Φ.invFun (sphereRay p) 1,
        Φ.invFun (sphereRay p) 2,
        (p : EuclideanSpace ℝ (Fin 5)) 4 / s (Φ.invFun (sphereRay p))]
      source := {x | firstThree x ∈ Φ.source ∩ U} ∩
        (fun x => |x 3 * s (firstThree x)|) ⁻¹' Iio 1
      target := ({p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1} ∩ sphereRay ⁻¹' Φ.target) ∩
        (fun p => Φ.invFun (sphereRay p)) ⁻¹' U
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hsz.continuousOn.abs.isOpen_inter_preimage hS isOpen_Iio
      open_target := hinv.continuousOn.isOpen_inter_preimage hT hU
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }, ⟨⟨hzΦ, hKU hz0⟩, hz1.trans (by norm_num)⟩, fun _ _ => rfl⟩
    · rintro x ⟨⟨hxΦ, hxU⟩, hx : |x 3 * s (firstThree x)| < (1 : ℝ)⟩
      have hr : sphereRay (G x) = f (firstThree x) := sphereRay_meridian _ hx
      have hi : Φ.invFun (sphereRay (G x)) = firstThree x := by
        rw [hr, hΦ hxΦ]; exact Φ.left_inv' hxΦ
      refine ⟨⟨?_, ?_⟩, by rw [mem_preimage, hi]; exact hxU⟩
      · show |(meridian _ _ : EuclideanSpace ℝ (Fin 5)) 4| < (1 : ℝ)
        rw [meridian_four _ hx.le]; exact hx
      · rw [mem_preimage, hr, hΦ hxΦ]; exact Φ.map_source' hxΦ
    · rintro p ⟨⟨hp, hp'⟩, hpU⟩
      replace hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 := hp
      have hw := Φ.map_target' hp'
      have h3 : firstThree !₂[Φ.invFun (sphereRay p) 0, Φ.invFun (sphereRay p) 1,
          Φ.invFun (sphereRay p) 2, (p : EuclideanSpace ℝ (Fin 5)) 4 /
            s (Φ.invFun (sphereRay p))] = Φ.invFun (sphereRay p) := by
        ext i; fin_cases i <;> simp [firstThree]
      refine ⟨by rw [mem_ofPred_eq, h3]; exact ⟨hw, hpU⟩, ?_⟩
      show |_| < (1 : ℝ)
      rw [h3]
      show |(p : EuclideanSpace ℝ (Fin 5)) 4 / s (Φ.invFun (sphereRay p)) *
        s (Φ.invFun (sphereRay p))| < (1 : ℝ)
      rwa [div_mul_cancel₀ _ (hs0 _ hpU).ne']
    · rintro x ⟨⟨hxΦ, hxU⟩, hx : |x 3 * s (firstThree x)| < (1 : ℝ)⟩
      have hi : Φ.invFun (sphereRay (G x)) = firstThree x := by
        rw [hGdef, sphereRay_meridian _ hx, hΦ hxΦ]; exact Φ.left_inv' hxΦ
      ext i
      fin_cases i
      · simp [hi, firstThree]
      · simp [hi, firstThree]
      · simp [hi, firstThree]
      · show (G x : EuclideanSpace ℝ (Fin 5)) 4 / s (Φ.invFun (sphereRay (G x))) = x 3
        rw [hi, hGdef, meridian_four _ hx.le, mul_div_cancel_right₀ _ (hs0 _ hxU).ne']
    · rintro p ⟨⟨hp, hp'⟩, hpU⟩
      replace hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 := hp
      have hw := Φ.map_target' hp'
      have h3 : firstThree !₂[Φ.invFun (sphereRay p) 0, Φ.invFun (sphereRay p) 1,
          Φ.invFun (sphereRay p) 2, (p : EuclideanSpace ℝ (Fin 5)) 4 /
            s (Φ.invFun (sphereRay p))] = Φ.invFun (sphereRay p) := by
        ext i; fin_cases i <;> simp [firstThree]
      show meridian _ _ = p
      rw [h3, hΦ hw, show Φ.toFun (Φ.invFun (sphereRay p)) = sphereRay p from Φ.right_inv' hp']
      show meridian (sphereRay p) ((p : EuclideanSpace ℝ (Fin 5)) 4 /
        s (Φ.invFun (sphereRay p)) * s (Φ.invFun (sphereRay p))) = p
      rw [div_mul_cancel₀ _ (hs0 _ hpU).ne']
      exact meridian_sphereRay hp
    · rintro x ⟨⟨hxΦ, hxU⟩, hx : |x 3 * s (firstThree x)| < (1 : ℝ)⟩
      have h1 : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (fun x => f (firstThree x)) x :=
        (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (firstThree x) from hf ⟨_, hxU⟩).contMDiffAt.comp
          x contDiff_firstThree.contMDiff.contMDiffAt
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      exact (ContMDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 4) × ℝ => meridian z.1 z.2)
        (f := fun x => ((f (firstThree x) : EuclideanSpace ℝ (Fin 4)), x 3 * s (firstThree x))) x
        (contMDiffAt_meridian
          (fun e => by simpa [e] using mem_sphere_zero_iff_norm.1 (f (firstThree x)).2) hx)
        (((contMDiff_coe_sphere _).comp x h1).prodMk_space
          (hsz.contDiffAt (hS.mem_nhds ⟨hxΦ, hxU⟩)).contMDiffAt)).contMDiffWithinAt
    · intro p hp
      have hi := (hinv.contMDiffAt (hT.mem_nhds hp.1))
      have hlast : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞
          (fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 / s (Φ.invFun (sphereRay p))) p :=
        (contMDiff_latitude p).div₀ (ContMDiffAt.comp (g := s)
          (f := fun p => Φ.invFun (sphereRay p)) p
            (hs.contDiffAt (hU.mem_nhds hp.2)).contMDiffAt hi)
          (hs0 _ hp.2).ne'
      have hjoin : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
          (!₂[z.1 0, z.1 1, z.1 2, z.2] : EuclideanSpace ℝ (Fin 4)) :=
        contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
      exact (hjoin.contMDiff.contMDiffAt.comp p (hi.prodMk_space hlast)).contMDiffWithinAt
  · obtain ⟨h0, h1⟩ := hmodel z hz
    obtain ⟨h0', h1'⟩ := hmodel z' hz'
    have hr := congrArg sphereRay he
    rw [hGdef, sphereRay_meridian _ (by linarith), sphereRay_meridian _ (by linarith)] at hr
    have hw := hinj (hKU h0) (hKU h0') hr
    have h4 : z 3 * s (firstThree z) = z' 3 * s (firstThree z') := by
      rw [← meridian_four (f (firstThree z)) (show |z 3 * s (firstThree z)| ≤ 1 by linarith),
        ← meridian_four (f (firstThree z')) (show |z' 3 * s (firstThree z')| ≤ 1 by linarith)]
      exact congrArg (fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4) he
    rw [← hw] at h4
    have h3 := mul_right_cancel₀ (hs0 _ (hKU h0)).ne' h4
    ext i
    fin_cases i
    · simpa [firstThree] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hw
    · simpa [firstThree] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hw
    · simpa [firstThree] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hw
    · exact h3
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h0, h1⟩ := hmodel z hz
      show _ ≤ (0 : ℝ)
      rw [hGdef, spun_meridian A _ h1.le, meridian_four _ (by linarith), (hform _ (hKU h0)).2,
        mul_pow, mul_left_comm κ, hssq _ (hKU h0),
        show l (firstThree z) * Surface.StandardModel.defect g (firstThree z) +
          z 3 ^ 2 * l (firstThree z) = l (firstThree z) * Model.height g z by rw [hheight]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (hform _ (hKU h0)).1.le (Model.mem_model_iff.1 hz)
    · intro hp
      replace hp : spun A p + κ * (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 ≤ 0 := hp
      have hH : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 / 2 := by
        have := (abs_le.1 (abs_spun_le hK p)).1
        have h2 : (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 < (1 / 2) ^ 2 := by
          rw [← mul_lt_mul_iff_right₀ hκ0]; linarith
        rw [← sq_abs] at h2
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
      rw [spun_eq_of_abs_le A hH.le] at hp
      obtain ⟨w, hw, hwe⟩ := himg.ge (show sphereRay p ∈ {q | A q ≤ 0} by
        show _ ≤ (0 : ℝ)
        nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4)])
      obtain ⟨hlp, hle⟩ := hform w (hKU hw)
      refine ⟨!₂[w 0, w 1, w 2, (p : EuclideanSpace ℝ (Fin 5)) 4 / s w], ?_, ?_⟩
      · have h3 : firstThree !₂[w 0, w 1, w 2, (p : EuclideanSpace ℝ (Fin 5)) 4 / s w] = w := by
          ext i; fin_cases i <;> simp [firstThree]
        rw [Model.mem_model_iff, hheight, h3]
        have : κ * (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 =
            l w * ((p : EuclideanSpace ℝ (Fin 5)) 4 / s w) ^ 2 := by
          rw [← hssq w (hKU hw), mul_assoc, ← mul_pow, mul_div_cancel₀ _ (hs0 w (hKU hw)).ne']
        rw [← hwe, hle, this, ← mul_add] at hp
        simpa using nonpos_of_mul_nonpos_right hp hlp
      · have h3 : firstThree !₂[w 0, w 1, w 2, (p : EuclideanSpace ℝ (Fin 5)) 4 / s w] = w := by
          ext i; fin_cases i <;> simp [firstThree]
        show meridian _ _ = p
        rw [h3, hwe]
        simpa [div_mul_cancel₀ _ (hs0 w (hKU hw)).ne'] using meridian_sphereRay (p := p)
          (by linarith)

/-- A face: the graph of a multiple of the function over a side of the equator. -/
theorem exists_map_graph (hU : IsOpen U) (hKU : Manifold3.smoothHandlebody g ⊆ U)
    (hinj : InjOn f U) (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A)
    (hform : ∀ y ∈ U, 0 < l y ∧ A (f y) = l y * Surface.StandardModel.defect g y)
    (himg : f '' Manifold3.smoothHandlebody g = {q | A q ≤ 0})
    {k : ℝ} (hk : ∀ q, |k * A q| < 1 / 2) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → S4) (V : Set (EuclideanSpace ℝ (Fin 3))), IsOpen V ∧
      Manifold3.smoothHandlebody g ⊆ V ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h V ∧
      (∀ x ∈ Manifold3.smoothHandlebody g, Function.Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
      InjOn h (Manifold3.smoothHandlebody g) ∧
      h '' Manifold3.smoothHandlebody g = {p : S4 | |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1 / 2 ∧
        A (sphereRay p) ≤ 0 ∧ (p : EuclideanSpace ℝ (Fin 5)) 4 = k * A (sphereRay p)} ∧
      h '' frontier (Manifold3.smoothHandlebody g) =
        {p : S4 | (p : EuclideanSpace ℝ (Fin 5)) 4 = 0 ∧ A (sphereRay p) = 0} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set h : EuclideanSpace ℝ (Fin 3) → S4 := fun y => meridian (f y) (k * A (f y)) with hhdef
  have hray : ∀ y, sphereRay (h y) = f y := fun y =>
    sphereRay_meridian _ ((hk _).trans (by norm_num))
  have hfour : ∀ y, (h y : EuclideanSpace ℝ (Fin 5)) 4 = k * A (f y) := fun y =>
    meridian_four _ ((hk _).le.trans (by norm_num))
  have hsm : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 4) ∞ h y := fun y hy => by
    have hfy : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y :=
      (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y from hf ⟨y, hy⟩).contMDiffAt
    exact ContMDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 4) × ℝ => meridian z.1 z.2)
      (f := fun y => ((f y : EuclideanSpace ℝ (Fin 4)), k * A (f y))) y
      (contMDiffAt_meridian (fun e => by simpa [e] using mem_sphere_zero_iff_norm.1 (f y).2)
        ((hk _).trans (by norm_num)))
      (((contMDiff_coe_sphere _).comp y hfy).prodMk_space
        ((contMDiffAt_const (c := k)).mul ((hA _).comp y hfy)))
  refine ⟨h, U, hU, hKU, fun y hy => (hsm y hy).contMDiffWithinAt, fun y hy v w hvw => ?_,
    fun y hy z hz e => hinj (hKU hy) (hKU hz) (by rw [← hray, ← hray, e]), ?_, ?_⟩
  · have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y := hf ⟨y, hKU hy⟩
    have hc := mfderiv_comp y ((contMDiffAt_sphereRay (p := h y) (by
      rw [hfour]; exact (hk _).trans (by norm_num))).mdifferentiableAt (by simp))
      ((hsm y (hKU hy)).mdifferentiableAt (by simp))
    rw [show sphereRay ∘ h = f from funext hray] at hc
    refine (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    exact (DFunLike.congr_fun hc v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun hc w).symm)
  · ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(hfour y).symm ▸ hk _, ?_, by rw [hfour, hray]⟩
      rw [hray]
      exact (himg.le (mem_image_of_mem f hy) :)
    · rintro ⟨hp, hle, he⟩
      obtain ⟨y, hy, hye⟩ := himg.ge (show sphereRay p ∈ {q | A q ≤ 0} from hle)
      refine ⟨y, hy, ?_⟩
      rw [hhdef]
      show meridian (f y) (k * A (f y)) = p
      rw [hye, ← he]
      exact meridian_sphereRay (by linarith)
  · have hfr : ∀ y ∈ Manifold3.smoothHandlebody g,
        (y ∈ frontier (Manifold3.smoothHandlebody g) ↔ A (f y) = 0) := fun y hy => by
      rw [Manifold3.frontier_smoothHandlebody, Surface.StandardModel.carrier_eq_zeroSet,
        (hform y (hKU hy)).2, mul_eq_zero]
      exact ⟨Or.inr, fun e => e.resolve_left (hform y (hKU hy)).1.ne'⟩
    have hsub := (Manifold3.isClosed_smoothHandlebody g).frontier_subset
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 := (hfr y (hsub hy)).1 hy
      exact ⟨by rw [hfour, h0, mul_zero], by rw [hray, h0]⟩
    · rintro ⟨hp, h0⟩
      obtain ⟨y, hy, hye⟩ := himg.ge (show sphereRay p ∈ {q | A q ≤ 0} from h0.le)
      refine ⟨y, (hfr y hy).2 (by rw [hye, h0]), ?_⟩
      show meridian (f y) (k * A (f y)) = p
      rw [hye, h0, mul_zero, ← hp]
      exact meridian_sphereRay (by simp [hp])

end Handlebody

/-- The softened first piece of spun walls is diffeomorphic to the doubled side. -/
theorem exists_diffeomorph_doubled (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A)
    (hreg : ∀ q, A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0) {K b κ : ℝ} (hK : ∀ q, |A q| ≤ K)
    (hb : 2 * K < b) (hκ : 4 * K < κ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ Ψ : S4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4,
      Ψ '' {p | spun A p + softAbs ε (b * (p : EuclideanSpace ℝ (Fin 5)) 4) ≤ 0} =
        {p | spun A p + κ * (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2 ≤ 0} := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (sphereRay (meridian 0 0)))
  have hb0 : 0 < b := by linarith
  obtain ⟨δ, hδ, hδreg⟩ := exists_regular_margin hA hreg
  refine ⟨min (δ / 8) (b * √(δ / (2 * κ))), lt_min (by positivity) (by
    have : 0 < κ := by linarith
    positivity), fun ε hε => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  set φ : ℝ → ℝ → ℝ := fun u t => (1 - u) * softAbs ε (b * t) + u * (κ * t ^ 2) with hφdef
  have hφ : ContDiff ℝ ∞ fun z : ℝ × ℝ => φ z.1 z.2 :=
    ((contDiff_const.sub contDiff_fst).mul
      ((contDiff_softAbs ε).comp (contDiff_const.mul contDiff_snd))).add
      (contDiff_fst.mul (contDiff_const.mul (contDiff_snd.pow 2)))
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_sublevel
    (G := fun u (p : S4) => spun A p + φ u ((p : EuclideanSpace ℝ (Fin 5)) 4))
    ((((contMDiff_spun hA).comp contMDiff_snd)).add (hφ.contMDiff.comp
      ((contMDiff_fst (I := 𝓘(ℝ))).prodMk_space (contMDiff_latitude.comp contMDiff_snd))))
    fun u hu p hp => by
      obtain ⟨hu0, hu1⟩ := hu
      set t := (p : EuclideanSpace ℝ (Fin 5)) 4
      have hsoft := abs_le_softAbs hε0 (b * t)
      have hspun := abs_le.1 (abs_spun_le hK p)
      have ht : |t| < 1 / 2 := by
        by_contra! hcon
        have h1 : b / 2 ≤ |b * t| := by rw [abs_mul, abs_of_pos hb0]; nlinarith
        have h2 : κ / 4 ≤ κ * t ^ 2 := by
          have h5 : (1 / 2 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) hcon 2
          rw [sq_abs] at h5
          nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ κ by linarith)]
        simp only [hφdef] at hp
        have h3 : (1 - u) * (b / 2) ≤ (1 - u) * softAbs ε (b * t) :=
          mul_le_mul_of_nonneg_left (h1.trans hsoft) (by linarith)
        have h4 : u * (κ / 4) ≤ u * (κ * t ^ 2) := mul_le_mul_of_nonneg_left h2 hu0
        rcases hu1.eq_or_lt with rfl | hu1'
        · linarith
        · have h5 : (1 - u) * K < (1 - u) * (b / 2) :=
            mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hu1')
          have h6 : u * K ≤ u * (κ / 4) := mul_le_mul_of_nonneg_left (by linarith) hu0
          linarith
      refine differential_spun_add_ne_zero hA
        (hφ.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ (φ u)) ht ?_
      by_cases hd : deriv (φ u) t = 0
      swap
      · exact .inl hd
      refine .inr (hδreg _ ?_)
      have hder : HasDerivAt (φ u)
          ((1 - u) * (softSign ε (b * t) * b) + u * (κ * (2 * t))) t := by
        refine (((hasDerivAt_softAbs ε (b * t)).comp t ((hasDerivAt_id t).const_mul b)).const_mul
          (1 - u) |>.add (((hasDerivAt_pow 2 t).const_mul κ).const_mul u)).congr_deriv ?_
        simp
      rw [hder.deriv] at hd
      have hbt : |b * t| < ε := by
        by_contra! hcon
        have htne : t ≠ 0 := fun e => by simp [e] at hcon; linarith
        have hκ0 : 0 < κ := by linarith
        rcases le_abs.1 hcon with h | h
        · have ht0 : 0 < t := pos_of_mul_pos_right (by linarith) hb0.le
          rw [softSign_eq_one hε0 h] at hd
          rcases hu0.eq_or_lt with rfl | hu0'
          · linarith
          · nlinarith [mul_pos hu0' (mul_pos hκ0 ht0)]
        · have ht0 : t < 0 := neg_of_mul_neg_right (by linarith) hb0.le
          rw [softSign_eq_neg_one hε0 (by linarith)] at hd
          rcases hu0.eq_or_lt with rfl | hu0'
          · linarith
          · nlinarith [mul_pos hu0' (mul_pos hκ0 (neg_pos.2 ht0))]
      have hsmall : κ * t ^ 2 ≤ δ / 2 := by
        have h1 : |t| < √(δ / (2 * κ)) := by
          have := hbt.trans_le (hε1.trans (min_le_right _ _))
          rw [abs_mul, abs_of_pos hb0] at this
          exact lt_of_mul_lt_mul_left this hb0.le
        have hκ0 : 0 < κ := by linarith
        have h2 := pow_lt_pow_left₀ h1 (abs_nonneg t) two_ne_zero
        rw [sq_abs, Real.sq_sqrt (by positivity)] at h2
        rw [lt_div_iff₀ (by positivity)] at h2
        linarith
      rw [spun_eq_of_abs_le A ht.le] at hp
      have h1 : softAbs ε (b * t) ≤ 4 * ε := (softAbs_le hε0 _).trans (by linarith)
      have h2 : 4 * ε ≤ δ / 2 := by linarith [hε1.trans (min_le_left _ _)]
      have h0 : 0 ≤ softAbs ε (b * t) := (abs_nonneg _).trans hsoft
      simp only [hφdef] at hp
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg t]
  refine ⟨Ψ, ?_⟩
  simpa [hφdef] using hΨ

/-- The softened side pieces of spun walls are images of the ball. -/
theorem exists_map_hemisphere (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) {K b ε σ : ℝ}
    (hK : ∀ q, |A q| ≤ K) (hσ : σ = 1 ∨ σ = -1) (hb : 2 * K + 8 * ε < b) (hε : 0 < ε) :
    ∃ G : EuclideanSpace ℝ (Fin 4) → S4,
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model 0) ∧
      InjOn G (Trisection.model 0) ∧ G '' Trisection.model 0 =
        {p : S4 | softMax ε (σ * b * (p : EuclideanSpace ℝ (Fin 5)) 4 - spun A p)
          (2 * (σ * b * (p : EuclideanSpace ℝ (Fin 5)) 4)) ≤ 0} := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (sphereRay (meridian 0 0)))
  have hb0 : 0 < b := by linarith
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set G : ℝ → S4 → ℝ := fun u p => (1 - u) *
    softMax ε (σ * b * (p : EuclideanSpace ℝ (Fin 5)) 4 - spun A p)
      (2 * (σ * b * (p : EuclideanSpace ℝ (Fin 5)) 4)) +
    u * (σ * (p : EuclideanSpace ℝ (Fin 5)) 4) with hGdef
  have hl : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S4 => (q.2 : EuclideanSpace ℝ (Fin 5)) 4 :=
    contMDiff_latitude.comp contMDiff_snd
  have hu : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S4 => q.1 := contMDiff_fst
  have hσb : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S4 => σ * b * (q.2 : EuclideanSpace ℝ (Fin 5)) 4 := contMDiff_const.mul hl
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S4 => G q.1 q.2 :=
    (((contMDiff_const (c := (1 : ℝ))).sub hu).mul ((contDiff_softMax ε).contMDiff.comp
      ((hσb.sub ((contMDiff_spun hA).comp contMDiff_snd)).prodMk_space
        (contMDiff_const.mul hσb)))).add (hu.mul (contMDiff_const.mul hl))
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_sublevel hG fun u hu p hp => by
    obtain ⟨hu0, hu1⟩ := hu
    set t := (p : EuclideanSpace ℝ (Fin 5)) 4 with htdef
    have hspun := abs_le.1 (abs_spun_le hK p)
    have ht : |t| < 1 / 2 := by
      by_contra! hcon
      simp only [hGdef, ← htdef] at hp
      set x := σ * b * t - spun A p
      set y := 2 * (σ * b * t)
      have hst : σ * b * t = b * (σ * t) := by ring
      have habs : |σ * t| = |t| := by rcases hσ with rfl | rfl <;> simp
      rcases le_abs.1 (habs.symm ▸ hcon) with h | h
      · have h1 : b / 2 ≤ σ * b * t := by rw [hst]; nlinarith
        have h2 : (b : ℝ) ≤ softMax ε x y :=
          le_trans (by simp only [y]; linarith) ((le_max_right x y).trans (max_le_softMax hε x y))
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hu1)
        have h4 := mul_le_mul_of_nonneg_left h hu0
        rcases hu1.eq_or_lt with rfl | hu1'
        · linarith
        · nlinarith [mul_pos (sub_pos.2 hu1') hb0]
      · have h1 : σ * b * t ≤ -(b / 2) := by rw [hst]; nlinarith
        have h2 : softMax ε x y ≤ -(b / 2) + K + 3 * ε := by
          rw [softMax]
          have := softAbs_le hε ((x - y) / 2)
          rcases abs_cases ((x - y) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
            (rw [e] at this; simp only [x, y] at this ⊢; linarith)
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hu1)
        have h4 := mul_le_mul_of_nonneg_left h hu0
        rcases hu1.eq_or_lt with rfl | hu1'
        · linarith
        · nlinarith [mul_pos (sub_pos.2 hu1') (show 0 < b / 2 - K - 3 * ε by linarith)]
    set q := sphereRay p
    obtain ⟨hγ, -⟩ := hasDerivAt_meridian (hG.comp ((contMDiff_const (c := u)).prodMk
      contMDiff_id)) q (h := t) (by linarith)
    set φ : ℝ → ℝ := fun s => (1 - u) * softMax ε (σ * b * s - A q) (2 * (σ * b * s)) +
      u * (σ * s)
    have hev : (fun s => G u (meridian q s)) =ᶠ[𝓝 t] φ := by
      filter_upwards [(continuous_abs.tendsto t).eventually (eventually_lt_nhds ht)] with s hs
      simp only [hGdef, φ, spun_meridian A q hs.le, meridian_four q (show |s| ≤ 1 by linarith)]
    set w := softSign ε ((σ * b * t - A q - 2 * (σ * b * t)) / 2)
    have hφ : HasDerivAt φ (σ * ((1 - u) * (b * ((1 + w) / 2 + 2 * ((1 - w) / 2))) + u)) t := by
      have h1 : HasDerivAt (fun s => (σ * b * s - A q, 2 * (σ * b * s)))
          (σ * b, 2 * (σ * b)) t := by
        refine (((hasDerivAt_id t).const_mul (σ * b)).sub_const (A q)).prodMk
          (((hasDerivAt_id t).const_mul (σ * b)).const_mul 2) |>.congr_deriv ?_
        simp
      refine ((((hasFDerivAt_softMax ε _).comp_hasDerivAt t h1).const_mul (1 - u)).add
        (((hasDerivAt_id t).const_mul σ).const_mul u)).congr_deriv ?_
      simp [w]
      ring
    have := differential_ne_zero_of_hasDerivAt (f := G u)
      ((hG.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)).mdifferentiable (by simp)) hγ
      (hφ.congr_of_eventuallyEq hev) (mul_ne_zero (fun e => by simp [e] at hσsq) (by
        have hw := abs_le.1 (abs_softSign_le_one ε ((σ * b * t - A q - 2 * (σ * b * t)) / 2))
        have h1 : b ≤ b * ((1 + w) / 2 + 2 * ((1 - w) / 2)) :=
          le_mul_of_one_le_right hb0.le (by simp only [w]; linarith)
        rcases hu1.eq_or_lt with rfl | hu1
        · simp
        · nlinarith [mul_pos (sub_pos.2 hu1) hb0]))
    rwa [show meridian q t = p from meridian_sphereRay (by linarith)] at this
  obtain ⟨C, hC, hCi, hCimg⟩ : ∃ C : EuclideanSpace ℝ (Fin 4) → S4,
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ C ∧ Function.Injective C ∧
      C '' closedBall 0 1 = {p : S4 | σ * (p : EuclideanSpace ℝ (Fin 5)) 4 ≤ 0} := by
    have hcap : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ cap := fun q =>
      ⟨capDiffeo, mem_univ q, fun _ _ => rfl⟩
    have hinj : Function.Injective cap := fun a b e => by rw [← capInv_cap a, e, capInv_cap]
    have himg : cap '' closedBall 0 1 = {p : S4 | 0 ≤ (p : EuclideanSpace ℝ (Fin 5)) 4} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (cap_four_nonneg_iff q).1.2 (mem_closedBall_zero_iff.1 hq)
      · intro (hp : 0 ≤ (p : EuclideanSpace ℝ (Fin 5)) 4)
        refine ⟨capInv p, mem_closedBall_zero_iff.2 ((cap_four_nonneg_iff _).1.1 ?_),
          cap_capInv (by linarith)⟩
        rwa [cap_capInv (by linarith)]
    rcases hσ with rfl | rfl
    swap
    · exact ⟨cap, hcap, hinj, himg.trans (by ext; simp)⟩
    have hn : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun p : S4 => -p := fun p =>
      (⟨⟨fun p : S4 => -p, fun p => -p, neg_neg, neg_neg⟩, contMDiff_neg_sphere,
        contMDiff_neg_sphere⟩ : S4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ S4).isLocalDiffeomorph p
    refine ⟨fun q => -cap q, fun q => IsLocalDiffeomorphAt.comp (𝓡 4) S4 (hcap q) (hn _),
      neg_injective.comp hinj, ?_⟩
    rw [show (fun q => -cap q) = (fun p : S4 => -p) ∘ cap from rfl, image_comp, himg]
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa using hr
    · intro hp
      exact ⟨-p, by simpa using hp, neg_neg p⟩
  refine ⟨Ψ.symm ∘ C, fun x => IsLocalDiffeomorphAt.comp (𝓡 4) S4 (hC _)
    (Ψ.symm.isLocalDiffeomorph _), (Ψ.symm.injective.comp hCi).injOn, ?_⟩
  rw [image_comp, Trisection.TorusDiagram.model_zero, hCimg]
  have h1 : {p : S4 | σ * (p : EuclideanSpace ℝ (Fin 5)) 4 ≤ 0} = {p | G 1 p ≤ 0} := by
    simp [hGdef]
  rw [h1, ← hΨ, image_image]
  simp [hGdef]

end HandleCalculus.Trisect

end
