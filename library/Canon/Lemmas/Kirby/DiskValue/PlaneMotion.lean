/-
Motions of the cube that carry an embedded cube to a small box and keep the middle plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists

/-!
# Embedded cubes that keep the middle plane

An embedded cube in the open cube keeps the middle plane of the cube and its sides.  A motion of the
open cube that keeps the sides of this plane carries it to a small box about the centre: the cube is
made small, then affine by the difference quotients of the embedding, then its linear part is turned
into the standard one within the maps that keep the plane.

## Main results

* `Kirby.DiskValue.exists_motion_of_path`: smooth families of embedded cubes are followed by
motions.
* `Kirby.DiskValue.exists_motion_to_box`: an embedded cube is carried to a box.
-/

open Set Filter Function RibbonGraphB Manifold
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- The height in the cube. -/
def height : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem height_apply (x : ℝ × ℝ × ℝ) : height x = x.2.2 :=
  rfl

/-- **Moving an embedded cube.** A smooth family of embeddings of the cube into the open cube, which
keeps the points of the middle plane, is followed by a motion that keeps the sides of this plane. -/
theorem exists_motion_of_path {γ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ (uncurry γ))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (γ s) (Icc 0 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, γ s x ∈ openCube)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ (γ s) x (1, 0, 0))
      (fderiv ℝ (γ s) x (0, 1, 0)) (fderiv ℝ (γ s) x (0, 0, 1)))
    (hkeep : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube Θ ∧ KeepsSides height (1 / 2) Θ ∧
      ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), Θ 1 (γ 0 x) = γ 1 x := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hs : ∀ s, ContDiff ℝ ∞ (γ s) := fun s => hγ.comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Bijective (fderiv ℝ (γ s) x) :=
    fun s hs x hx => by
      have h := injective_of_det3_pos _ (hdet s hs x hx)
      exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := FurtherNotions.CubeReplace.exists_inverse (hs 0) (hinj 0 h0)
    (hmem 0 h0) (hdet 0 h0)
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s q => γ s (Ψ q)
  have hf : ContDiff ℝ ∞ (uncurry f) := hγ.comp (contDiff_fst.prodMk (hΨ.comp contDiff_snd))
  have hfs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  let W : Set (ℝ × ℝ × ℝ) := interior {q | γ 0 (Ψ q) = q ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (γ s (Ψ q)).2.2 = 1 / 2 ↔ (Ψ q).2.2 = 1 / 2}
  have hKW : γ 0 '' Icc 0 1 ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ((hright x hx).and ?_)
    have h1 : Tendsto Ψ (𝓝 (γ 0 x)) (𝓝 x) := by
      have := hΨ.continuous.tendsto (γ 0 x)
      rwa [(hleft x hx).self_of_nhds] at this
    exact h1.eventually (hkeep.filter_mono (nhds_le_nhdsSet hx))
  have hfx : ∀ s, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, f s (γ 0 x) = γ s x := fun s x hx =>
    congrArg (γ s) (hleft x hx).self_of_nhds
  obtain ⟨Θ, τ, hΘ, hside, -, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending_keeping
    (isCompact_Icc.image (hs 0).continuous) isOpen_interior hKW (f := f) hf.contDiffOn
    (fun y hy => (interior_subset hy).1) isOpen_openCube' isOpen_empty (V := ∅)
    (fun _ _ hy => hy.1.elim)
    (by
      rintro s hs _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hfx s x hx, hfx s y hy] at h
      rw [hinj s hs hx hy h])
    (by
      rintro s hs' _ ⟨x, hx, rfl⟩
      have h1 : γ s =ᶠ[𝓝 x] f s ∘ γ 0 := (hleft x hx).mono fun z hz => (congrArg (γ s) hz).symm
      have h2 := hb s hs' x hx
      rw [h1.fderiv_eq, fderiv_comp x ((hfs s).differentiable (by simp) _)
        ((hs 0).differentiable (by simp) x)] at h2
      exact (Bijective.of_comp_iff _ (hb 0 h0 x hx)).1 h2)
    (by
      rintro s hs _ ⟨x, hx, rfl⟩
      rw [hfx s x hx]
      exact Or.inl (hmem s hs x hx))
  refine ⟨Θ, hΘ, hside height (1 / 2) (0, 0, 1) rfl ?_ fun r hr y hy => ?_, ?_⟩
  · have h1 : ‖height‖ ≤ 1 := height.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul, height_apply]
      exact (norm_snd_le x.2).trans (norm_snd_le x)
    have h2 : ‖((0, 0, 1) : ℝ × ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    rwa [h2, mul_one]
  · obtain ⟨h1, h2⟩ := interior_subset hy
    have h3 := h2 0 h0
    rw [h1] at h3
    exact (h2 r hr).trans h3.symm
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h1 : ∀ᶠ z in 𝓝 x, ∀ t, Θ t (γ 0 z) = f (τ t) (γ 0 z) :=
      (hs 0).continuous.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 hev _ (mem_image_of_mem _ hx))
    filter_upwards [h1, hleft x hx] with z hz hz'
    rw [hz 1, hτ]
    exact congrArg (γ 1) hz'

/-- The linear map of space with the given images of the coordinate vectors, the first two in the
plane. -/
def planeMap (a b c d : ℝ) (e : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (a • X + b • Y + e.1 • Z).prod ((c • X + d • Y + e.2.1 • Z).prod (e.2.2 • Z))

theorem planeMap_apply (a b c d : ℝ) (e v : ℝ × ℝ × ℝ) : planeMap a b c d e v =
    (a * v.1 + b * v.2.1 + e.1 * v.2.2, c * v.1 + d * v.2.1 + e.2.1 * v.2.2, e.2.2 * v.2.2) :=
  rfl

/-- A linear map that keeps the sides of the horizontal plane and preserves the orientation is
joined to the doubling of the first coordinate by a path of such maps. -/
theorem exists_path_planeMap {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (hdet : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) (h1 : (L (1, 0, 0)).2.2 = 0)
    (h2 : (L (0, 1, 0)).2.2 = 0) (h3 : 0 < (L (0, 0, 1)).2.2) :
    ∃ M : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => M p.1 p.2) ∧
      M 0 = L ∧ (∀ v, M 1 v = (2 * v.1, v.2.1, v.2.2)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < det3 (M s (1, 0, 0)) (M s (0, 1, 0)) (M s (0, 0, 1)) ∧
        ∃ d > 0, ∀ v, (M s v).2.2 = d * v.2.2 := by
  set a := (L (1, 0, 0)).1
  set c := (L (1, 0, 0)).2.1
  set b := (L (0, 1, 0)).1
  set d := (L (0, 1, 0)).2.1
  set e := L (0, 0, 1)
  have hd : 0 < a * d - b * c := by
    have h : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) = e.2.2 * (a * d - b * c) := by
      simp only [det3, h1, h2]
      ring
    rw [h] at hdet
    exact (mul_pos_iff_of_pos_left h3).1 hdet
  obtain ⟨γ, hγ, hγ0, hγ1, hne⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos
    (A := !![a / 2, b; c / 2, d]) (by rw [Matrix.det_fin_two_of]; linarith)
  have hpos : ∀ t, 0 < (γ t).det := fun t => by
    have hc : Continuous fun t => (γ t).det := by
      simp only [Matrix.det_fin_two]
      exact (((hγ 0 0).mul (hγ 1 1)).sub ((hγ 0 1).mul (hγ 1 0))).continuous
    by_contra h
    have h' : (γ t).det < 0 := lt_of_le_of_ne (not_lt.1 h) (hne t)
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := t) (b := 0) hc.continuousOn
      (show (0 : ℝ) ∈ uIcc (γ t).det (γ 0).det from by
        rw [hγ0, Matrix.det_one, mem_uIcc]
        exact Or.inl ⟨h'.le, zero_le_one⟩)
    exact hne u hu
  let M : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun s =>
    planeMap (2 * γ (1 - s) 0 0) (γ (1 - s) 0 1) (2 * γ (1 - s) 1 0) (γ (1 - s) 1 1)
      ((1 - s) * e.1, (1 - s) * e.2.1, (1 - s) * e.2.2 + s)
  have hγ' : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => γ (1 - p.1) i j := fun i j =>
    (hγ i j).comp (contDiff_const.sub contDiff_fst)
  refine ⟨M, ?_, ?_, fun v => ?_, fun s hs => ⟨?_, (1 - s) * e.2.2 + s, ?_, fun v => rfl⟩⟩
  · simp only [M, planeMap_apply]
    have h00 := hγ' 0 0
    have h01 := hγ' 0 1
    have h10 := hγ' 1 0
    have h11 := hγ' 1 1
    fun_prop
  · refine ContinuousLinearMap.ext fun v => ?_
    have hv : L v = v.1 • L (1, 0, 0) + v.2.1 • L (0, 1, 0) + v.2.2 • L (0, 0, 1) := by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      ext <;> simp
    rw [hv]
    simp only [M, planeMap_apply, sub_zero, hγ1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [a, b, e]; ring
    · simp [c, d, e]; ring
    · simp [h1, h2, e]; ring
  · simp [M, planeMap_apply, hγ0]
  · have h : det3 (M s (1, 0, 0)) (M s (0, 1, 0)) (M s (0, 0, 1)) =
        ((1 - s) * e.2.2 + s) * (2 * (γ (1 - s)).det) := by
      simp only [det3, M, planeMap_apply, Matrix.det_fin_two]
      ring
    rw [h]
    have := hpos (1 - s)
    have : 0 < (1 - s) * e.2.2 + s := by
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa using h3
      · have := mul_nonneg (sub_nonneg.2 hs.2) h3.le
        linarith
    positivity
  · rcases hs.1.eq_or_lt with rfl | h0
    · simpa using h3
    · have := mul_nonneg (sub_nonneg.2 hs.2) h3.le
      linarith

theorem convex_openCube : Convex ℝ (openCube : Set (ℝ × ℝ × ℝ)) := by
  have h : openCube = Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Set.ext fun x => and_assoc
  rw [h]
  exact (convex_Ioo 0 1).prod ((convex_Ioo 0 1).prod (convex_Ioo 0 1))

/-- The middle of the cube. -/
def middle : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2)

theorem middle_mem : middle ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [middle]

theorem det3_fderiv_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    {c : ℝ}
    (h : HasFDerivAt f (c • L) x) (hc : 0 < c)
    (hL : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) :
    0 < det3 (fderiv ℝ f x (1, 0, 0)) (fderiv ℝ f x (0, 1, 0)) (fderiv ℝ f x (0, 0, 1)) := by
  rw [h.fderiv]
  simp only [smul_apply, det3_smul_smul_smul]
  positivity

theorem injOn_add_smul {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c : ℝ} (q : ℝ × ℝ × ℝ) (hc : c ≠ 0)
    (hf : InjOn f (Icc 0 1)) : InjOn (fun x => q + c • f x) (Icc 0 1) := fun _ hx _ hy h =>
  hf hx hy (smul_right_injective _ hc (add_right_injective _ h))

/-- Small multiples of a compact family stay near a point of the open cube. -/
theorem eventually_add_smul_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) {D : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : Continuous D) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      p + r • D (s, x) ∈ openCube := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_openCube' p hp
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ × ℝ) 1) hD.continuousOn
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r * C < ρ := by
    have : Tendsto (fun r : ℝ => r * C) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const C).tendsto 0
    exact this.eventually (gt_mem_nhds hρ)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr (hr0 : 0 < r) s
    hs x hx
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
  exact (mul_le_mul_of_nonneg_left (hC (s, x) ⟨hs, hx⟩) hr0.le).trans_lt hr

/-- A motion that keeps the sides of the middle plane carries a small affine cube to a box about the
middle. -/
theorem exists_motion_of_affine {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) (hp2 : p.2.2 = 1 / 2)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (hdet : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) (h1 : (L (1, 0, 0)).2.2 = 0)
    (h2 : (L (0, 1, 0)).2.2 = 0) (h3 : 0 < (L (0, 0, 1)).2.2) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube Θ ∧
      KeepsSides height (1 / 2) Θ ∧ ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1),
        Θ 1 (p + r • L (x - middle)) =
        (1 / 2 + 2 * r * (x.1 - 1 / 2), 1 / 2 + r * (x.2.1 - 1 / 2), 1 / 2 + r *
          (x.2.2 - 1 / 2)) := by
  obtain ⟨M, hM, hM0, hM1, hMs⟩ := exists_path_planeMap hdet h1 h2 h3
  have hMc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => M q.1 (q.2 - middle) :=
    hM.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  have hMd : ∀ r : ℝ, ∀ s x q,
    HasFDerivAt (fun x => q + r • M s (x - middle)) (r • M s) x := fun r s x q =>
    (((M s).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const middle)).const_smul r).const_add q
  have hMi : ∀ s ∈ Icc (0 : ℝ) 1,
    InjOn (fun x => M s (x - middle)) (Icc 0 1) := fun s hs x _ y _ h =>
    sub_left_injective (injective_of_det3_pos _ (hMs s hs).1 h)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  filter_upwards [eventually_add_smul_mem hp hMc.continuous, self_mem_nhdsWithin,
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r hsmall (hr0 : 0 < r) hr1
  -- the linear part is turned
  obtain ⟨Θ₃, hΘ₃, hk₃, he₃⟩ := exists_motion_of_path (γ := fun s x => p + r • M s (x - middle))
    (contDiff_const.add (ContDiff.const_smul r hMc))
    (fun s hs => injOn_add_smul p hr0.ne' (hMi s hs))
    hsmall (fun s hs x hx => det3_fderiv_pos (hMd r s x p) hr0 (hMs s hs).1)
    (Eventually.of_forall fun x s hs => by
      obtain ⟨-, d, hd, h⟩ := hMs s hs
      show p.2.2 + r * (M s (x - middle)).2.2 = 1 / 2 ↔ _
      rw [hp2, h, add_eq_left, mul_eq_zero, or_iff_right hr0.ne', mul_eq_zero, or_iff_right hd.ne']
      exact sub_eq_zero)
  -- and the box is moved to the centre
  have hend : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, middle + r • M 1 (x - middle) ∈ openCube :=
    fun x hx => by
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    rw [hM1]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [middle, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> nlinarith
  obtain ⟨Θ₄, hΘ₄, hk₄, he₄⟩ := exists_motion_of_path
    (γ := fun s x => (p + s • (middle - p)) + r • M 1 (x - middle))
    ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add (ContDiff.const_smul r
      (hMc.comp (contDiff_const.prodMk contDiff_snd))))
    (fun s hs => injOn_add_smul _ hr0.ne' (hMi 1 h1))
    (fun s hs x hx => by
      have h := convex_openCube.add_smul_sub_mem (hsmall 1 h1 x hx) (hend x hx) hs
      rwa [add_sub_add_right_eq_sub, add_right_comm] at h)
    (fun s hs x hx => det3_fderiv_pos (hMd r 1 x _) hr0 (hMs 1 h1).1)
    (Eventually.of_forall fun x s hs => by
      show p.2.2 + s * (1 / 2 - p.2.2) + r * (M 1 (x - middle)).2.2 = 1 / 2 ↔ _
      rw [hp2, sub_self, mul_zero, add_zero, hM1, add_eq_left, mul_eq_zero, or_iff_right hr0.ne']
      exact sub_eq_zero)
  refine ⟨fun t x => Θ₄ t (Θ₃ t x), hΘ₄.comp hΘ₃, fun t x => (hk₄ t _).trans (hk₃ t _), ?_⟩
  filter_upwards [he₃, he₄] with x h₃ h₄
  simp only [hM0, zero_smul, add_zero, one_smul, add_sub_cancel] at h₃ h₄
  rw [h₃, h₄, hM1]
  simp only [middle, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring_nf

/-- A motion that keeps the sides of the middle plane makes an embedded cube small and affine. -/
theorem exists_motion_to_affine {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2)
    (hp2 : (Φ middle).2.2 = 1 / 2)
    (hL : ∀ v, (fderiv ℝ Φ middle v).2.2 = 0 ↔ v.2.2 = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube Θ ∧
      KeepsSides height (1 / 2) Θ ∧ ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1),
        Θ 1 (Φ x) = Φ middle + r • fderiv ℝ Φ middle (x - middle) := by
  set p := Φ middle with hp
  have hmI := middle_mem
  -- a convex neighbourhood on which the plane is kept
  obtain ⟨U, hUo, hKU, hU⟩ := eventually_nhdsSet_iff_exists.1 hplane
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_thickening_subset_open hUo hKU
  set N := Metric.thickening δ (Icc (0 : ℝ × ℝ × ℝ) 1) with hN
  have hNc : Convex ℝ N := (convex_Icc 0 1).thickening δ
  have hNn : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), x ∈ N :=
    Metric.isOpen_thickening.mem_nhdsSet.2 (Metric.self_subset_thickening hδ _)
  have hNm : middle ∈ N := Metric.self_subset_thickening hδ _ hmI
  have hNp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N,
      (Φ (middle + t • (x - middle))).2.2 = 1 / 2 ↔ t * (x.2.2 - 1 / 2) = 0 := fun t ht x hx => by
    rw [hU _ (hδU (hNc.add_smul_sub_mem hNm hx ht))]
    show 1 / 2 + t * (x.2.2 - 1 / 2) = 1 / 2 ↔ _
    rw [add_eq_left]
  have hd := hΦ.differentiable (by simp)
  -- the radial family
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => Φ (middle + v) - p
  have hg : ContDiff ℝ ∞ g := (hΦ.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hg0 : g 0 = 0 := by simp [g, hp]
  let D : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    Hadamard.meanFDeriv g (t • (x - middle)) (x - middle)
  have hD : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => D (1 - q.1) q.2 :=
    (Hadamard.contDiff_meanFDeriv_smul_apply hg).comp
      ((contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))
  have hDt : ∀ t ≠ 0, ∀ x, D t x = t⁻¹ • (Φ (middle + t • (x - middle)) - p) := fun t ht x =>
    Hadamard.meanFDeriv_smul_apply hg hg0 ht (x - middle)
  have hD0 : ∀ x, D 0 x = fderiv ℝ Φ middle (x - middle) := fun x => by
    have h : fderiv ℝ g 0 = fderiv ℝ Φ middle := by
      show fderiv ℝ (fun v => Φ (middle + v) - p) 0 = _
      rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
    show Hadamard.meanFDeriv g ((0 : ℝ) • (x - middle)) (x - middle) = _
    rw [zero_smul, Hadamard.meanFDeriv_zero, h]
  have hDd : ∀ t x, HasFDerivAt (D t) (fderiv ℝ Φ (middle + t • (x - middle))) x := fun t x => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_smul, add_zero, show D 0 = fun x => fderiv ℝ Φ middle (x - middle) from funext hD0]
      exact (fderiv ℝ Φ middle).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const middle)
        |>.congr_fderiv (by ext <;> rfl)
    · rw [show D t = fun x => t⁻¹ • (Φ (middle + t • (x - middle)) - p) from funext (hDt t ht)]
      have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => middle + t • (x - middle))
          (t • ContinuousLinearMap.id ℝ _) x :=
        (((hasFDerivAt_id x).sub_const middle).const_smul t).const_add middle
      refine ((((hd _).hasFDerivAt.comp x h1).sub_const p).const_smul t⁻¹).congr_fderiv ?_
      ext <;> simp [ht]
  have hDp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, (D t x).2.2 = 0 ↔ x.2.2 = 1 / 2 := fun t ht x hx => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hD0, hL]
      exact sub_eq_zero
    · rw [hDt t h0.ne']
      show t⁻¹ * ((Φ (middle + t • (x - middle))).2.2 - p.2.2) = 0 ↔ _
      rw [mul_eq_zero, or_iff_right (inv_ne_zero h0.ne'), sub_eq_zero, hp2, hNp t ht x hx,
        mul_eq_zero, or_iff_right h0.ne', sub_eq_zero]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      middle + t • (x - middle) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun t ht x hx => (convex_Icc 0 1).add_smul_sub_mem hmI hx ht
  have hrev : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
  have hDi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (D t) (Icc 0 1) := fun t ht x hx y hy h => by
    rcases eq_or_ne t 0 with rfl | h0
    · rw [hD0, hD0] at h
      exact sub_left_injective (injective_of_det3_pos _ (hdet _ hmI) h)
    · rw [hDt _ h0, hDt _ h0] at h
      have h1 := hinj (hseg _ ht x hx) (hseg _ ht y hy)
        (sub_left_injective (smul_right_injective _ (inv_ne_zero h0) h))
      exact sub_left_injective (smul_right_injective _ h0 (add_right_injective _ h1))
  filter_upwards [eventually_add_smul_mem (hmem _ hmI) hD.continuous, self_mem_nhdsWithin,
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r hsmall (hr0 : 0 < r) hr1
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - r) := fun s hs => by
    have := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (le_of_lt hr1))
    nlinarith
  -- first the size is changed
  obtain ⟨Θ₁, hΘ₁, hk₁, he₁⟩ :=
    exists_motion_of_path (γ := fun s x => p + (1 - s * (1 - r)) • (Φ x - p))
    (contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
      ((hΦ.comp contDiff_snd).sub contDiff_const)))
    (fun s hs => injOn_add_smul _ (hone s hs).ne' fun x hx y hy h =>
      hinj hx hy (sub_left_injective h))
    (fun s hs x hx => convex_openCube.add_smul_sub_mem (hmem _ hmI) (hmem x hx)
      ⟨(hone s hs).le, sub_le_self 1 (mul_nonneg hs.1 (sub_nonneg.2 (le_of_lt hr1)))⟩)
    (fun s hs x hx => det3_fderiv_pos
      ((((hd x).hasFDerivAt.sub_const p).const_smul (1 - s * (1 - r))).const_add p) (hone s hs)
        (hdet x hx))
    (hplane.mono fun x hx s hs => by
      show p.2.2 + (1 - s * (1 - r)) * ((Φ x).2.2 - p.2.2) = 1 / 2 ↔ _
      rw [hp2, add_eq_left, mul_eq_zero, or_iff_right (hone s hs).ne', sub_eq_zero, hx])
  -- then the cube is made affine
  obtain ⟨Θ₂, hΘ₂, hk₂, he₂⟩ := exists_motion_of_path (γ := fun s x => p + r • D (1 - s) x)
    (contDiff_const.add (ContDiff.const_smul r hD))
    (fun s hs => injOn_add_smul p hr0.ne' (hDi _ (hrev s hs))) hsmall
    (fun s hs x hx => det3_fderiv_pos (((hDd _ x).const_smul r).const_add p) hr0
      (hdet _ (hseg _ (hrev s hs) x hx)))
    (hNn.mono fun x hx s hs => by
      show p.2.2 + r * (D (1 - s) x).2.2 = 1 / 2 ↔ _
      rw [hp2, add_eq_left, mul_eq_zero, or_iff_right hr0.ne', hDp _ (hrev s hs) x hx])
  refine ⟨fun t x => Θ₂ t (Θ₁ t x), hΘ₂.comp hΘ₁, fun t x => (hk₂ t _).trans (hk₁ t x), ?_⟩
  filter_upwards [he₁, he₂] with x h₁ h₂
  simp only [zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul, sub_sub_cancel] at h₁
  rw [sub_zero, hDt 1 one_ne_zero, sub_self, hD0, inv_one, one_smul, one_smul, add_sub_cancel] at h₂
  rw [h₁, h₂]

/-- **Moving a cube to the centre.** An embedded cube keeps the middle plane and its sides.  A
motion of the open cube that keeps the sides of this plane carries it to a small box about the
centre. -/
theorem exists_motion_to_box {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2)
    (hup : 0 < (fderiv ℝ Φ middle (0, 0, 1)).2.2) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube Θ ∧ KeepsSides height (1 / 2) Θ ∧
      ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), Θ 1 (Φ x) =
        (1 / 2 + 2 * r * (x.1 - 1 / 2), 1 / 2 + r * (x.2.1 - 1 / 2), 1 / 2 + r *
          (x.2.2 - 1 / 2)) := by
  have hU := eventually_nhdsSet_iff_forall.1 hplane middle middle_mem
  have hp2 : (Φ middle).2.2 = 1 / 2 := hU.self_of_nhds.2 rfl
  -- the differential at the centre
  have hLp : ∀ v : ℝ × ℝ × ℝ, v.2.2 = 0 → (fderiv ℝ Φ middle v).2.2 = 0 := fun v hv => by
    have h1 : HasDerivAt (fun τ : ℝ => middle + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add middle
    have h2 : HasDerivAt (fun τ : ℝ => (Φ (middle + τ • v)).2.2) (fderiv ℝ Φ middle v).2.2 0 := by
      have h3 : HasFDerivAt Φ (fderiv ℝ Φ middle) (middle + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact (hΦ.differentiable (by simp) middle).hasFDerivAt
      exact (height.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h1))
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun τ : ℝ => middle + τ • v) (𝓝 0) (𝓝 middle) := by
      have := h1.continuousAt.tendsto
      rwa [zero_smul, add_zero] at this
    filter_upwards [h4.eventually hU] with τ hτ
    refine hτ.2 ?_
    show 1 / 2 + τ * v.2.2 = 1 / 2
    rw [hv, mul_zero, add_zero]
  have hL : ∀ v : ℝ × ℝ × ℝ, (fderiv ℝ Φ middle v).2.2 = 0 ↔ v.2.2 = 0 := fun v => by
    refine ⟨fun h => ?_, hLp v⟩
    have h1 : v = (v.1, v.2.1, 0) + v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
    rw [h1, map_add, map_smul] at h
    have h2 : (fderiv ℝ Φ middle (v.1, v.2.1, 0)).2.2 + v.2.2 * (fderiv ℝ Φ middle (0, 0, 1)).2.2 =
      0 := h
    rw [hLp _ rfl, zero_add, mul_eq_zero] at h2
    exact h2.resolve_right hup.ne'
  obtain ⟨r, ⟨⟨⟨Θ, hΘ, hk, he⟩, Θ', hΘ', hk', he'⟩, hr1⟩, hr0⟩ :=
    ((((exists_motion_to_affine hΦ hinj hmem hdet hplane hp2 hL).and (exists_motion_of_affine
      (hmem _ middle_mem) hp2 (hdet _ middle_mem) (hLp _ rfl) (hLp _ rfl) hup)).and
      ((gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
  refine ⟨fun t x => Θ' t (Θ t x), hΘ'.comp hΘ, fun t x => (hk' t _).trans (hk t x), r, ⟨hr0, hr1⟩,
    ?_⟩
  filter_upwards [he, he'] with x h h'
  rw [h, h']

end Kirby.DiskValue

end
