/-
The capped tip of a fold moved to a round dotted sphere.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Cap
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CocoreMove
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CompletedTip
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The capped tip as a round sphere

The radial family of the completed tip, run backwards in the chart of the fold, carries a capped
filling to one with a round dotted sphere about the centre of the ball around the tip.  It fixes
everything outside this ball, and it keeps every cocore whose trace in the ball is a union of
rays from the centre.

## Main results

* `Lasagna.FoldModel.IsSplitNeck.exists_dottedSphere`: the filling and the isotopy.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.FoldModel

open FoldProfile

local instance : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The ball around the tip lies in the model. -/
theorem tipBall_subset : ball tipCentre tipRadius ⊆ closedBall (0 : Space) 4 := fun x hx => by
  have h := norm_le_norm_add_norm_sub' x tipCentre
  have hc : ‖tipCentre‖ = 36 / 25 := by simp [tipCentre]
  rw [mem_closedBall_zero_iff]
  have := mem_ball_iff_norm.1 hx
  rw [tipRadius] at this
  linarith

/-- In the ball around the tip the height is positive. -/
private theorem pos_of_mem_tipBall {x : Space} (hx : x ∈ ball tipCentre tipRadius) : 0 < x 0 := by
  have h := mem_ball_iff_norm.1 hx
  have h0 : |(x - tipCentre) 0| ≤ ‖x - tipCentre‖ := PiLp.norm_apply_le (x - tipCentre) 0
  have e : (x - tipCentre) 0 = x 0 - 36 / 25 := by simp [tipCentre]
  rw [e] at h0
  rw [tipRadius] at h
  linarith [(abs_le.1 h0).1]

/-- The cap sphere goes onto the sphere of the split ball. -/
private theorem image_capBall_sphere :
    capBall.toFun '' sphere 0 1 = sphere (splitCentre true) (1 / 4) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [show capBall.toFun p = capBall.sphereMap ⟨p, hp⟩ from rfl, sphereMap_capBall,
      mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere]
    norm_num
  · intro hx
    obtain ⟨p, hp⟩ := capSphere.surjective ⟨(4 : ℝ) • (x - splitCentre true), by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_iff_norm.1 hx]; norm_num⟩
    refine ⟨p, p.2, (sphereMap_capBall p).trans ?_⟩
    have hp' : (capSphere p : Space) = _ := congrArg Subtype.val hp
    rw [hp', smul_smul]
    norm_num

/-- The open cap ball goes onto the open split ball. -/
theorem image_capBall_ball :
    capBall.toFun '' ball 0 1 = ball (splitCentre true) (1 / 4) := by
  rw [show ball (0 : Space) 1 = closedBall 0 1 \ sphere 0 1 from closedBall_sdiff_sphere.symm,
    (show InjOn capBall.toFun (closedBall 0 1) from injOn_capMap.mono
      (closedBall_subset_ball (by norm_num))).image_sdiff_subset sphere_subset_closedBall,
    image_capBall_sphere,
    show capBall.toFun '' closedBall 0 1 = closedBall (splitCentre true) (1 / 4) from
      image_capBall, closedBall_sdiff_sphere]

/-- The tip meets the split ball in the seam, which lies in the flat disc of the cap and on the
sphere of the ball. -/
private theorem tip_inter_ball {x : Space} (hx : x ∈ surface) (h0 : seam ≤ x 0)
    (hb : ‖x - splitCentre true‖ ≤ 1 / 4) :
    x ∈ capBall.toFun '' flatDisc ∧ ‖x - splitCentre true‖ = 1 / 4 := by
  obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply true
  obtain ⟨s1, s2⟩ := seam_bounds
  have hn : ‖x - splitCentre true‖ ^ 2 = (x 0 - 1 / 2) ^ 2 + axisSq x := by
    rw [norm_sq]; simp [c0, c1, c2, c3, hx.1, axisSq]; ring
  have hb2 : ‖x - splitCentre true‖ ^ 2 ≤ 1 / 16 := by
    nlinarith [norm_nonneg (x - splitCentre true)]
  have hq : axisSq x = radiusSq (x 0) := hx.2
  have hx1 : x 0 ≤ 3 / 4 := by nlinarith [axisSq_nonneg x]
  have habs : |x 0| = x 0 := abs_of_pos (by linarith)
  rw [hq, radiusSq_straight (by rw [habs]; linarith) (by rw [habs]; linarith), habs] at hn
  have he : x 0 = seam := by
    refine le_antisymm ?_ h0
    rw [seam]
    nlinarith [sq_sqrt_five, Real.sqrt_nonneg (5 : ℝ)]
  have hr : √(axisSq x) = seamHeight / 2 := by
    rw [hq, he, radiusSq_straight (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith),
      Real.sqrt_sq (by linarith), seam, seamHeight]
    ring
  refine ⟨?_, ?_⟩
  · rw [image_capBall_flatDisc]
    refine ⟨hx.1, ?_, by linarith⟩
    rw [hr, show 4 * (seamHeight / 2) = 2 * seamHeight by ring, capProfile_rim, he, seam,
      seamHeight]
    ring
  · refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [hn, he, seam]
    linear_combination (1 / 80 : ℝ) * sq_sqrt_five

/-- The flat disc of the cap meets the sphere of the split ball on the tip. -/
private theorem flat_inter_sphere {x : Space} (hx : x ∈ capBall.toFun '' flatDisc)
    (hs : ‖x - splitCentre true‖ = 1 / 4) : x ∈ surface ∧ seam ≤ x 0 := by
  rw [image_capBall_flatDisc] at hx
  obtain ⟨h3, h0, hr⟩ := hx
  obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply true
  obtain ⟨s1, s2⟩ := seam_bounds
  obtain ⟨t1, t2⟩ := seamHeight_bounds
  set r := √(axisSq x) with hrd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hm : capProfile (4 * r) ≤ seamHeight :=
    capProfile_rim ▸ capProfile_mono (by positivity) hr
  have hn : ‖x - splitCentre true‖ ^ 2 = (capProfile (4 * r) / 4) ^ 2 + r ^ 2 := by
    rw [norm_sq, show r ^ 2 = axisSq x from Real.sq_sqrt (axisSq_nonneg x), axisSq]
    simp [c0, c1, c2, c3, h0, h3]; ring
  have hpos : 0 ≤ capProfile (4 * r) := by
    refine le_trans ?_ (capProfile_mono le_rfl (show 0 ≤ 4 * r by positivity))
    rw [capProfile, capRamp_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    nlinarith
  have he : r = seamHeight / 2 := by
    rw [hs] at hn
    nlinarith [seamHeight_sq]
  have hx0 : x 0 = seam := by
    rw [h0, he, show 4 * (seamHeight / 2) = 2 * seamHeight by ring, capProfile_rim, seam,
      seamHeight]
    ring
  refine ⟨⟨h3, ?_⟩, hx0.ge⟩
  rw [hx0, radiusSq_straight (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]
  have : axisSq x = (seamHeight / 2) ^ 2 := by rw [← he, hrd, Real.sq_sqrt (axisSq_nonneg x)]
  rw [show x 1 ^ 2 + x 2 ^ 2 = axisSq x from rfl, this, seam, seamHeight]
  ring

/-- The completed tip lies in the slice. -/
private theorem slice_of_mem_completedTip {x : Space} (hx : x ∈ completedTip) : x 3 = 0 := by
  rcases hx with h | h
  · rw [image_capBall_flatDisc] at h
    exact h.1
  · exact h.1.1

/-- A family that is even in `x₃` carries `e₃` at the points of `x₃ = 0` to positive multiples
of it. -/
private theorem exists_fderiv_normal {O : Set Space} {Θ : ℝ → Space → Space}
    (hΘ : Manifold.IsSupportedFamily O Θ)
    (hsym : ∀ t x, Θ t (!₂[x 0, x 1, x 2, -x 3]) = !₂[Θ t x 0, Θ t x 1, Θ t x 2, -Θ t x 3])
    {y : Space} (hy : y 3 = 0) (t : ℝ) :
    ∃ l : ℝ, 0 < l ∧
      fderiv ℝ (Θ t) y (EuclideanSpace.single 3 1) = l • EuclideanSpace.single 3 1 := by
  let S : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2, -x 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  set e : Space := EuclideanSpace.single 3 1
  have hSy : S y = y := by ext i; fin_cases i <;> simp [S, hy]
  have key : ∀ s, fderiv ℝ (Θ s) y e = fderiv ℝ (Θ s) y e 3 • e := fun s => by
    have hd := ((hΘ.contDiff s).differentiable (by simp) y).hasFDerivAt
    have hd' : HasFDerivAt (Θ s) (fderiv ℝ (Θ s) y) (S y) := by rw [hSy]; exact hd
    have h1 : HasFDerivAt (Θ s ∘ S) ((fderiv ℝ (Θ s) y).comp S) y := hd'.comp y S.hasFDerivAt
    have h2 : HasFDerivAt (Θ s ∘ S) (S.comp (fderiv ℝ (Θ s) y)) y := by
      rw [show Θ s ∘ S = S ∘ Θ s from funext fun x => hsym s x]
      exact S.hasFDerivAt.comp y hd
    have he := congrArg (fun A : Space →L[ℝ] Space => A e) (h1.unique h2)
    have hSe : S e = -e := by ext i; fin_cases i <;> simp [S, e]
    simp only [ContinuousLinearMap.comp_apply, hSe, map_neg] at he
    ext i
    have hi := congrArg (fun v : Space => v i) he
    fin_cases i <;> simp [S, e] at hi ⊢ <;> linarith
  have hcd : ContDiff ℝ 0 fun s => fderiv ℝ (Θ s) y :=
    ContDiff.fderiv (f := Θ) (g := fun _ : ℝ => y) (n := 0) (m := 1) (hΘ.1.of_le (by simp))
      contDiff_const (by norm_num)
  have hc : Continuous fun s => fderiv ℝ (Θ s) y e 3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp
      ((ContinuousLinearMap.apply ℝ Space e).continuous.comp hcd.continuous)
  have hne : ∀ s, fderiv ℝ (Θ s) y e 3 ≠ 0 := fun s h0 => by
    have := key s
    rw [h0, zero_smul, ← map_zero (fderiv ℝ (Θ s) y)] at this
    simpa [e] using congrArg (fun v : Space => v 3) ((hΘ.bijective_fderiv s y).1 this)
  have h0 : fderiv ℝ (Θ 0) y e 3 = 1 := by
    rw [show Θ 0 = id from funext hΘ.2.1, fderiv_id]; simp [e]
  refine ⟨_, ?_, key t⟩
  by_contra hle
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := 0) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc (fderiv ℝ (Θ t) y e 3) (fderiv ℝ (Θ 0) y e 3) by
      rw [h0]; exact ⟨(min_le_left _ _).trans (not_lt.1 hle), zero_le_one.trans (le_max_right _ _)⟩)
  exact hne s hs

/-- Three vectors of the slice without a linear relation have a nonzero triple product. -/
private theorem sliceTriple_ne_zero {a u v : Space} (ha : a 3 = 0) (hu : u 3 = 0) (hv : v 3 = 0)
    (hind : ∀ p q r : ℝ, p • a + q • u + r • v = 0 → p = 0 ∧ q = 0 ∧ r = 0) :
    sliceTriple a u v ≠ 0 := fun h0 => by
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![a 0, a 1, a 2; u 0, u 1, u 2; v 0, v 1, v 2]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three, ← h0, sliceTriple]
    simp [M]
    ring
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hc : ∀ j : Fin 3, w 0 * M 0 j + w 1 * M 1 j + w 2 * M 2 j = 0 := fun j => by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hw0 j
  obtain ⟨e0, e1, e2⟩ := hind (w 0) (w 1) (w 2) (by
    ext j
    fin_cases j
    · simpa [M] using hc 0
    · simpa [M] using hc 1
    · simpa [M] using hc 2
    · simp [ha, hu, hv])
  exact hw (funext fun j => by fin_cases j <;> assumption)

/-- The triple product is linear in the last two arguments. -/
private theorem sliceTriple_combination (a X Y : Space) (α β γ δ : ℝ) :
    sliceTriple a (α • X + β • Y) (γ • X + δ • Y) = (α * δ - β * γ) * sliceTriple a X Y := by
  simp [sliceTriple]
  ring

/-- The stretched disc runs along the surface. -/
private theorem discMap_plane_mem (z : EuclideanSpace ℝ (Fin 2)) :
    discMap (FlatDisc.plane z) ∈ surface ∧
      discMap (FlatDisc.plane z) 0 = 13 / 5 - 5 * (z 0 ^ 2 + z 1 ^ 2) := by
  rw [discMap_plane]
  refine ⟨⟨by simp, ?_⟩, by simp⟩
  simp [radiusSq]
  ring

/-- The differential of the stretched disc at the apex. -/
private theorem fderiv_discMap_apex (j : Fin 2) :
    fderiv ℝ discMap (FlatDisc.plane 0) (FlatDisc.plane (EuclideanSpace.single j 1)) =
      (13 / 10 : ℝ) • EuclideanSpace.single (![1, 2] j : Fin 4) 1 := by
  have hd := ((contMDiff_iff_contDiff.1 discMap.contMDiff).differentiable (by simp)
    (FlatDisc.plane 0)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => FlatDisc.plane (t • EuclideanSpace.single j (1 : ℝ)))
      (FlatDisc.plane (EuclideanSpace.single j 1)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (FlatDisc.plane (EuclideanSpace.single j 1))
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have h1 : HasDerivAt (fun t : ℝ =>
      (13 / 5 - 5 * t ^ 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      t • (13 / 10 : ℝ) • EuclideanSpace.single (![1, 2] j : Fin 4) (1 : ℝ))
      ((13 / 10 : ℝ) • EuclideanSpace.single (![1, 2] j : Fin 4) 1 : Space) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 5).const_sub (13 / 5)).smul_const
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    refine ((this.add ((hasDerivAt_id (0 : ℝ)).smul_const
      ((13 / 10 : ℝ) • EuclideanSpace.single (![1, 2] j : Fin 4) (1 : ℝ)))).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show -(1 / 2 : ℝ) < 0 by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
    with t ht
  have hst : stretch (13 / 5 - 5 * t ^ 2) = 13 / 10 :=
    stretch_of_ge ((show 87 / 100 ≤ 13 / 5 - 5 * t ^ 2 by nlinarith [ht.1, ht.2]).trans
      (le_abs_self _))
  show discMap (FlatDisc.plane (t • EuclideanSpace.single j 1)) = _
  rw [discMap_plane]
  ext i
  fin_cases j <;> fin_cases i <;> simp [hst] <;> ring

/-- **The orientation of the capped tip.**  The radial family carries positive bases of the tip to
bases of the round sphere that are positive with the direction from the centre. -/
private theorem exists_orientedFrames {O : Set Space} {Θ : ℝ → Space → Space}
    (hΘ : Manifold.IsSupportedFamily O Θ)
    (hrad : ∀ t x, ∃ c : ℝ, 0 < c ∧ Θ t x = tipCentre + c • (x - tipCentre))
    (hsym : ∀ t x, Θ t (!₂[x 0, x 1, x 2, -x 3]) = !₂[Θ t x 0, Θ t x 1, Θ t x 2, -Θ t x 3])
    (hround : Θ 1 '' completedTip = roundSphere tipCentre (1 / 2))
    {y : Space} (hy : y ∈ surface) (hy0 : seam ≤ y 0) {u v : Space}
    (hu : inner ℝ (Θ 1 y - tipCentre) u = 0) (hv : inner ℝ (Θ 1 y - tipCentre) v = 0)
    (hu3 : u 3 = 0) (hv3 : v 3 = 0) (hpos : 0 < sliceTriple (Θ 1 y - tipCentre) u v) :
    ∃ u₀ v₀ : Space, ((⟨y, u₀⟩ : TangentBundle (𝓡 4) Space), (⟨y, v₀⟩ : TangentBundle (𝓡 4) Space))
        ∈ orientedFrames ∧
      fderiv ℝ (Θ 1) y u₀ = u ∧ fderiv ℝ (Θ 1) y v₀ = v := by
  obtain ⟨s1, s2⟩ := seam_bounds
  have hc3 : tipCentre 3 = 0 := by simp [tipCentre]
  have hdisc : ContDiff ℝ ∞ discMap := contMDiff_iff_contDiff.1 discMap.contMDiff
  have hslice : ∀ t x, x 3 = 0 → Θ t x 3 = 0 := fun t x hx => by
    have e : (!₂[x 0, x 1, x 2, -x 3] : Space) = x := by ext i; fin_cases i <;> simp [hx]
    have h := congrArg (fun p : Space => p 3) (hsym t x)
    rw [e] at h
    simp at h
    linarith
  -- the parametrised tip
  set γ : EuclideanSpace ℝ (Fin 2) → Space := fun z => Θ 1 (discMap (FlatDisc.plane z))
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] Space := fun z =>
    (fderiv ℝ (Θ 1) (discMap (FlatDisc.plane z))).comp
      ((fderiv ℝ discMap (FlatDisc.plane z)).comp FlatDisc.plane)
  have hγd : ∀ z, HasFDerivAt γ (L z) z := fun z =>
    ((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp z
      ((hdisc.differentiable (by simp) _).hasFDerivAt.comp z FlatDisc.plane.hasFDerivAt)
  have hLi : ∀ z, Injective (L z) := fun z => by
    have hd : Injective (fderiv ℝ discMap (FlatDisc.plane z)) := by
      have := (discMap.mfderivToContinuousLinearEquiv (by simp) (FlatDisc.plane z)).injective
      rwa [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe,
        mfderiv_eq_fderiv] at this
    exact (hΘ.bijective_fderiv 1 _).1.comp (hd.comp FlatDisc.plane_injective)
  set r₀ := √((13 / 5 - seam) / 5) with hr₀
  have hΩ : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ ball 0 r₀ ↔
      seam < discMap (FlatDisc.plane z) 0 := fun z => by
    rw [(discMap_plane_mem z).2, mem_ball_zero_iff, hr₀, Real.lt_sqrt (norm_nonneg z),
      show ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
    constructor <;> intro h <;> linarith
  have hr₀pos : 0 < r₀ := Real.sqrt_pos.2 (by linarith)
  have hgc : Continuous γ :=
    (hΘ.contDiff 1).continuous.comp (hdisc.continuous.comp FlatDisc.plane.continuous)
  have hLc : Continuous L :=
    (((hΘ.contDiff 1).continuous_fderiv (by simp)).comp
      (hdisc.continuous.comp FlatDisc.plane.continuous)).clm_comp
        (((hdisc.continuous_fderiv (by simp)).comp FlatDisc.plane.continuous).clm_comp
          continuous_const)
  have hopen : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      γ z ∈ roundSphere tipCentre (1 / 2) ∧
      ∀ a, inner ℝ (γ z - tipCentre) (L z a) = 0 ∧ L z a 3 = 0 := fun z hz => by
    have hev : ∀ᶠ w in 𝓝 z, γ w ∈ roundSphere tipCentre (1 / 2) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hround ▸ mem_image_of_mem _
        (Or.inr ⟨(discMap_plane_mem w).1, ((hΩ w).1 hw).le⟩)
    refine ⟨hev.self_of_nhds, fun a => ⟨?_, ?_⟩⟩
    · have h1 := ((hγd z).sub_const tipCentre).norm_sq
      have h2 : HasFDerivAt (fun w => ‖γ w - tipCentre‖ ^ 2)
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
        (hasFDerivAt_const ((1 / 2 : ℝ) ^ 2) z).congr_of_eventuallyEq
          (hev.mono fun w hw => by simp only; rw [hw.1])
      have := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A a) (h1.unique h2)
      simpa [inner_sub_left] using this
    · have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt (x := γ z)).comp z (hγd z)
      have h2 : HasFDerivAt (fun w => γ w 3) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (tipCentre 3) z).congr_of_eventuallyEq (hev.mono fun w hw => hw.2)
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A a) (h1.unique h2)
  have htan : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      γ z ∈ roundSphere tipCentre (1 / 2) ∧
      ∀ a, inner ℝ (γ z - tipCentre) (L z a) = 0 ∧ L z a 3 = 0 := fun z hz => by
    rw [← closure_ball _ hr₀pos.ne'] at hz
    refine closure_minimal hopen ?_ hz
    have hset : {z | γ z ∈ roundSphere tipCentre (1 / 2) ∧
        ∀ a, inner ℝ (γ z - tipCentre) (L z a) = 0 ∧ L z a 3 = 0} =
        {z | ‖γ z - tipCentre‖ = 1 / 2} ∩ {z | γ z 3 = tipCentre 3} ∩
          ⋂ a, {z | inner ℝ (γ z - tipCentre) (L z a) = 0} ∩ {z | L z a 3 = 0} := by
      ext z
      simp only [roundSphere, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    show IsClosed {z | γ z ∈ roundSphere tipCentre (1 / 2) ∧
      ∀ a, inner ℝ (γ z - tipCentre) (L z a) = 0 ∧ L z a 3 = 0}
    rw [hset]
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_iInter fun a =>
        (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const))
  -- the orientation is constant
  set D : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => sliceTriple (γ z - tipCentre)
    (L z (EuclideanSpace.single 0 1)) (L z (EuclideanSpace.single 1 1))
  have hne : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀, D z ≠ 0 := fun z hz => by
    obtain ⟨⟨hn, h3⟩, ht⟩ := htan z hz
    refine sliceTriple_ne_zero (by simp [h3]) (ht _).2 (ht _).2 fun p a b h => ?_
    have hp : p = 0 := by
      have h' := congrArg (inner ℝ (γ z - tipCentre)) h
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, (ht _).1, (ht _).1, real_inner_self_eq_norm_sq, hn,
        inner_zero_right] at h'
      linarith
    rw [hp, zero_smul, zero_add, ← map_smul, ← map_smul, ← map_add, ← map_zero (L z)] at h
    have h' := hLi z h
    exact ⟨hp, by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h',
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h'⟩
  have hfd : ∀ (t : ℝ) (x : Space), HasFDerivAt (Θ t) (fderiv ℝ (Θ t) x) x := fun t x =>
    ((hΘ.contDiff t).differentiable (by simp) x).hasFDerivAt
  -- positive at the apex
  set y₀ : Space := EuclideanSpace.single 0 (13 / 5)
  have hy₀ : discMap (FlatDisc.plane 0) = y₀ := by
    rw [discMap_plane]; ext i; fin_cases i <;> simp [y₀]
  let e : Fin 3 → Space := fun i => EuclideanSpace.single i.castSucc 1
  set T : ℝ → ℝ := fun t => sliceTriple (Θ t y₀ - tipCentre)
    (fderiv ℝ (Θ t) y₀ ((13 / 10 : ℝ) • e 1)) (fderiv ℝ (Θ t) y₀ ((13 / 10 : ℝ) • e 2)) with hT
  have hTne : ∀ t, T t ≠ 0 := fun t => by
    obtain ⟨k, hk, hΘy⟩ := hrad t y₀
    have hline : ∀ (x : Space) (w : Space) (i : Fin 4),
        (∀ s : ℝ, Θ t (x + s • w) i = tipCentre i) → fderiv ℝ (Θ t) x w i = 0 := fun x w i hs => by
      have hl : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hfd t x).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (tipCentre i)).congr_of_eventuallyEq
        (Eventually.of_forall hs))
    have hrayd : ∀ i : Fin 4, i ≠ 0 → fderiv ℝ (Θ t) y₀ (e 0) i = 0 := fun i hi =>
      hline y₀ (e 0) i fun s => by
        obtain ⟨k', -, e'⟩ := hrad t (y₀ + s • e 0)
        rw [e']
        fin_cases i <;> simp [y₀, e, tipCentre] at hi ⊢
    have ha : fderiv ℝ (Θ t) y₀ (e 0) = fderiv ℝ (Θ t) y₀ (e 0) 0 • e 0 := by
      ext i; fin_cases i <;> simp [e] <;> exact hrayd _ (by decide)
    have ha0 : fderiv ℝ (Θ t) y₀ (e 0) 0 ≠ 0 := fun h0 => by
      rw [h0, zero_smul, ← map_zero (fderiv ℝ (Θ t) y₀)] at ha
      simpa [e] using congrArg (fun p : Space => p 0) ((hΘ.bijective_fderiv t y₀).1 ha)
    have h3 : ∀ i, fderiv ℝ (Θ t) y₀ (e i) 3 = 0 := fun i => hline y₀ (e i) 3 fun s => by
      rw [hslice t _ (by fin_cases i <;> simp [y₀, e]), hc3]
    have hy' : Θ t y₀ - tipCentre = (k * (29 / 25)) • e 0 := by
      rw [hΘy]
      ext i
      fin_cases i <;> simp [y₀, e, tipCentre]
      norm_num
    rw [hT]
    refine sliceTriple_ne_zero (by rw [hy']; simp [e]) (by simp [h3]) (by simp [h3])
      fun p a b h => ?_
    set l := fderiv ℝ (Θ t) y₀ (e 0) 0
    have h' : fderiv ℝ (Θ t) y₀ ((p * (k * (29 / 25)) / l) • e 0 + (a * (13 / 10)) • e 1 +
        (b * (13 / 10)) • e 2) = fderiv ℝ (Θ t) y₀ 0 := by
      rw [map_zero, ← h, map_add, map_add, map_smul, map_smul, map_smul, ha, hy', smul_smul,
        smul_smul, div_mul_cancel₀ _ ha0, map_smul, map_smul, smul_smul, smul_smul]
    have h'' := (hΘ.bijective_fderiv t y₀).1 h'
    have c0 := congrArg (fun p : Space => p 0) h''
    have c1 := congrArg (fun p : Space => p 1) h''
    have c2 := congrArg (fun p : Space => p 2) h''
    simp [e, ha0, hk.ne'] at c0 c1 c2
    exact ⟨c0, c1, c2⟩
  have hTc : Continuous T := by
    have hd : Continuous fun t => fderiv ℝ (Θ t) y₀ :=
      (ContDiff.fderiv (f := Θ) (g := fun _ : ℝ => y₀) (n := 0) (m := 1) (hΘ.1.of_le (by simp))
        contDiff_const (by norm_num)).continuous
    have hp : Continuous fun t => Θ t y₀ :=
      hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)
    simp only [hT, sliceTriple, PiLp.sub_apply]
    fun_prop
  have hT1 : 0 < T 1 := by
    by_contra hle
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 0) hTc.continuousOn
      (show (0 : ℝ) ∈ uIcc (T 1) (T 0) from ⟨(min_le_left _ _).trans (not_lt.1 hle), by
        refine le_trans ?_ (le_max_right _ _)
        simp [hT, show Θ 0 = id from funext hΘ.2.1, sliceTriple, e, y₀, tipCentre]
        norm_num⟩)
    exact hTne t ht
  have hDc : ContinuousOn D (closedBall 0 r₀) := by
    simp only [D, sliceTriple, PiLp.sub_apply]
    exact (by fun_prop : Continuous _).continuousOn
  have hD0 : D 0 = T 1 := by
    simp only [D, hT, γ, L, ContinuousLinearMap.comp_apply, fderiv_discMap_apex, hy₀]
    rfl
  -- the point and its bases
  obtain ⟨w, ⟨z', hz', rfl⟩, hwy⟩ : y ∈ discMap '' (FlatDisc.plane '' closedBall 0 1) :=
    discMap_image.ge ⟨hy, by linarith⟩
  have hzΩ : z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀ := by
    have h := (discMap_plane_mem z').2
    rw [hwy] at h
    rw [mem_closedBall_zero_iff, hr₀, Real.le_sqrt (norm_nonneg z') (by linarith),
      show ‖z'‖ ^ 2 = z' 0 ^ 2 + z' 1 ^ 2 by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
    linarith
  have hDz : 0 < D z' := by
    by_contra hle
    obtain ⟨s, hs, hs0⟩ := ((convex_closedBall _ _).isPreconnected.intermediate_value₂ hzΩ
      (mem_closedBall_self hr₀pos.le)
      hDc continuousOn_const (not_lt.1 hle) (hD0 ▸ hT1.le : (0 : ℝ) ≤ D 0))
    exact hne s hs hs0
  have hγz : γ z' = Θ 1 y := by simp only [γ, hwy]
  obtain ⟨-, hLt⟩ := htan z' hzΩ
  -- the image of the tangent plane is the tangent plane
  let P : Submodule ℝ Space := LinearMap.ker ((innerSL ℝ (Θ 1 y - tipCentre)).toLinearMap.prod
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap)
  have hmemP : ∀ p : Space, p ∈ P ↔ inner ℝ (Θ 1 y - tipCentre) p = 0 ∧ p 3 = 0 := fun p => by
    simp [P, inner_sub_left]
  have hspan : ∀ p : Space, p ∈ P → ∃ a : EuclideanSpace ℝ (Fin 2), L z' a = p := by
    have hxs := (htan z' hzΩ).1
    rw [hγz] at hxs
    intro p hp
    have hle : LinearMap.range (L z').toLinearMap ≤ P := by
      rintro _ ⟨a, rfl⟩
      exact (hmemP _).2 (hγz ▸ hLt a)
    have hsurj : Surjective ((innerSL ℝ (Θ 1 y - tipCentre)).toLinearMap.prod
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap) := fun ⟨a, b⟩ => by
      refine ⟨(4 * a) • (Θ 1 y - tipCentre) + b • EuclideanSpace.single 3 1, ?_⟩
      have h3 : (Θ 1 y - tipCentre) 3 = 0 := by simp [hxs.2]
      refine Prod.ext ?_ ?_
      · show inner ℝ (Θ 1 y - tipCentre) _ = a
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hxs.1, EuclideanSpace.inner_single_right, h3]
        simp
        ring
      · show ((4 * a) • (Θ 1 y - tipCentre) + b • EuclideanSpace.single 3 1 : Space) 3 = b
        simp [h3]
    have hrank : Module.finrank ℝ P ≤ Module.finrank ℝ (LinearMap.range (L z').toLinearMap) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker
        ((innerSL ℝ (Θ 1 y - tipCentre)).toLinearMap.prod
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod,
        Module.finrank_self, finrank_euclideanSpace_fin] at h1
      rw [LinearMap.finrank_range_of_inj (hLi z'), finrank_euclideanSpace_fin]
      show Module.finrank ℝ (LinearMap.ker _) ≤ 2
      omega
    obtain ⟨a, ha⟩ := (Submodule.eq_of_le_of_finrank_le hle hrank).ge hp
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hspan u ((hmemP u).2 ⟨hu, hu3⟩)
  obtain ⟨b, hb⟩ := hspan v ((hmemP v).2 ⟨hv, hv3⟩)
  have hexp : ∀ a : EuclideanSpace ℝ (Fin 2), L z' a = a 0 • L z' (EuclideanSpace.single 0 1) +
      a 1 • L z' (EuclideanSpace.single 1 1) := fun a => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  rw [← hγz, ← ha, ← hb, hexp a, hexp b, sliceTriple_combination] at hpos
  have hab : 0 < a 0 * b 1 - a 1 * b 0 := (pos_iff_pos_of_mul_pos hpos).2 hDz
  refine ⟨fderiv ℝ discMap (FlatDisc.plane z') (FlatDisc.plane a),
    fderiv ℝ discMap (FlatDisc.plane z') (FlatDisc.plane b),
    ⟨_, ⟨z', a, b, mem_closedBall_zero_iff.1 hz', hab, rfl⟩, ?_⟩, ?_, ?_⟩
  · refine Prod.ext ?_ ?_ <;>
      exact Bundle.TotalSpace.ext hwy (heq_of_eq (by rw [← mfderiv_eq_fderiv]; rfl))
  · rw [← ha, ← hwy]; rfl
  · rw [← hb, ← hwy]; rfl

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- **The capped tip as a round dotted sphere**: a capped filling is moved, in the ball around the
tip alone, to one with a round dotted sphere about its centre, transversely to the cocores whose
traces in the ball are made of rays from the centre. -/
theorem IsSplitNeck.exists_dottedSphere {q : Space → W} {U : Set Space}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim sideLink Ls)}
    (h : IsSplitNeck q U F) {F₁ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls)}
    (hsurf : F₁.surface = F.surface) (hnone : (F₁.ball none).toFun = q ∘ capBall.toFun)
    (hsome : ∀ j, F₁.ball (some j) = F.ball (cappedEquiv (some j))) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls),
      IsDottedSphere q tipCentre (1 / 2) tipRadius F' ∧
      (∀ j, EqOn (F'.ball (some j)).toFun (F₁.ball (some j)).toFun (closedBall 0 1)) ∧
      (∀ Q, Q.1.proj ∉ q '' ball tipCentre tipRadius →
        (Q ∈ F'.surface.frames ↔ Q ∈ F₁.surface.frames)) ∧
      ∀ {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : Space) 1) m} {T : Knot.Tube L}
        {g : Space → W} {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T),
        (∀ i, ∀ y ∈ ball tipCentre tipRadius, ∀ c : ℝ, 0 < c →
          tipCentre + c • (y - tipCentre) ∈ ball tipCentre tipRadius →
          (∃ z : ℂ, ‖z‖ < 1 ∧ q y = H i (0, z)) →
          ∃ z : ℂ, ‖z‖ < 1 ∧ q (tipCentre + c • (y - tipCentre)) = H i (0, z)) →
        H.IsTransverse (fun j => (F₁.ball j).image) F₁.surface.frames →
        H.TransverseIsotopic F₁ F' := by
  set B := ball tipCentre tipRadius
  have hBU : B ⊆ U := tipBall_subset.trans h.closedBall_subset
  have hqd : ∀ z ∈ B, IsLocalDiffeomorphAt 𝓘(ℝ, Space) (𝓡∂ 4) ∞ q z := fun z hz => by
    obtain ⟨A, hA, -⟩ := h.preservesAt z (hBU hz)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_
      (by rw [show ⇑(mfderiv (𝓡 4) (𝓡∂ 4) q z) = A from funext fun v => (hA v).symm]
          exact A.bijective)
    filter_upwards [h.isOpen.mem_nhds (hBU hz)] with y hy
    exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)
  have hinjB : InjOn q B := h.injOn.mono hBU
  obtain ⟨Θ, hΘ, hrad, hround, hsym⟩ := exists_tipFamily
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hrad' : ∀ t x, ∃ c : ℝ, 0 < c ∧ Θ' t x = tipCentre + c • (x - tipCentre) := fun t x => by
    obtain ⟨c, hc, e⟩ := hrad t (Θ' t x)
    rw [(hinv t x).2] at e
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
      add_sub_cancel]⟩
  have hsym' : ∀ t x, Θ' t (!₂[x 0, x 1, x 2, -x 3]) =
      !₂[Θ' t x 0, Θ' t x 1, Θ' t x 2, -Θ' t x 3] := fun t x => by
    refine (hΘ.bijective t).1 ?_
    rw [(hinv t _).2, hsym, (hinv t x).2]
  have hround' : Θ' 1 '' completedTip = roundSphere tipCentre (1 / 2) := by
    rw [← hround, image_image]
    simp only [fun x => (hinv 1 x).1, image_id']
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C, hC, hCB, -, hout⟩, happ, htan⟩ :=
    exists_isotopy_implant isOpen_ball hqd hinjB subset_rfl hΘ'
  have hfix : ∀ u, ∀ x ∉ q '' B, ψ u =ᶠ[𝓝 x] id := fun u x hx => by
    have hcl : IsClosed (q '' C) :=
      (hC.image_of_continuousOn ((h.contMDiffOn.continuousOn).mono (hCB.trans hBU))).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun hx' => hx (image_mono hCB hx')] with y hy
    exact hout u y hy
  have hmaps : ∀ u, MapsTo (Θ' u) B B := fun u => hΘ'.mapsTo u
  obtain ⟨F', hF', hball', -⟩ := F₁.exists_isIsotopyTo hψ hψ0 hψb
  obtain ⟨-, -, -, -, hcar, hfr, hnor⟩ := hF'
  -- the split ball lies in the ball around the tip
  have hsB : closedBall (splitCentre true) (1 / 4) ⊆ B := fun x hx =>
    mem_ball_iff_norm.2 (dist_tipCentre_lt_of_ball (mem_closedBall_iff_norm.1 hx))
  have hcapB : ∀ p ∈ closedBall (0 : Space) 1, capBall.toFun p ∈ B := fun p hp =>
    hsB (image_capBall ▸ mem_image_of_mem _ hp)
  have hnone' : ∀ p ∈ closedBall (0 : Space) 1,
      (F'.ball none).toFun p = q (Θ' 1 (capBall.toFun p)) := fun p hp => by
    rw [hball', hnone, comp_apply, happ 1 _ (hcapB p hp)]
  have himg : ∀ {s : Set Space}, s ⊆ closedBall 0 1 →
      (F'.ball none).toFun '' s = q '' (Θ' 1 '' (capBall.toFun '' s)) := fun {s} hs => by
    rw [image_image, image_image]
    exact image_congr fun p hp => hnone' p (hs hp)
  have hflat : flatDisc ⊆ closedBall (0 : Space) 1 := fun y hy => mem_closedBall_zero_iff.2 hy.1
  have hθB : ∀ {s : Set Space}, s ⊆ B → Θ' 1 '' s ⊆ B := fun hs =>
    image_subset_iff.2 fun x hx => hmaps 1 (hs hx)
  have htipB : completedTip ⊆ B := fun x hx => mem_ball_iff_norm.2 (dist_tipCentre_of_mem hx).2
  have hsome' : ∀ j, EqOn (F'.ball (some j)).toFun (F₁.ball (some j)).toFun (closedBall 0 1) ∧
      ∀ x ∈ B, q x ∉ (F₁.ball (some j)).image := fun j => by
    have hmiss : ∀ x ∈ B, q x ∉ (F₁.ball (some j)).image := by
      intro x hx
      rw [hsome]
      rcases j with u | j
      · rintro ⟨p, hp, e⟩
        rw [show cappedEquiv (some (.inl u) : Option (Unit ⊕ ι)) = .inl false from rfl,
          h.ball_eq false p hp] at e
        have hpU : splitCentre false + (1 / 4 : ℝ) • p ∈ U := by
          refine h.closedBall_subset (mem_closedBall_zero_iff.2 ?_)
          have h1 := norm_add_le (splitCentre false) ((1 / 4 : ℝ) • p)
          have h2 : ‖splitCentre false‖ = 1 / 2 := by simp [splitCentre]
          rw [norm_smul, h2] at h1
          have := mem_closedBall_zero_iff.1 hp
          norm_num at h1
          linarith
        have := congrArg (fun v : Space => v 0) (h.injOn hpU (hBU hx) e)
        have h3 : |p 0| ≤ 1 :=
          (PiLp.norm_apply_le p 0).trans (mem_closedBall_zero_iff.1 hp)
        simp [(splitCentre_apply false).1] at this
        linarith [pos_of_mem_tipBall hx, (abs_le.1 h3).2]
      · exact h.notMem_image x (hBU hx) j
    refine ⟨fun p hp => ?_, hmiss⟩
    rw [hball']
    exact (hfix 1 _ fun ⟨x, hx, e⟩ => hmiss x hx ⟨p, hp, e.symm⟩).self_of_nhds
  have hcB : F'.surface.carrier ∩ q '' B = q '' (Θ' 1 '' {x | x ∈ surface ∧ seam ≤ x 0}) := by
    have ht : {x | x ∈ surface ∧ seam ≤ x 0} ⊆ B := fun x hx =>
      htipB (Or.inr hx)
    rw [← hcar, hsurf]
    ext w
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hw⟩
      by_cases haB : a ∈ q '' B
      · obtain ⟨x, hx, rfl⟩ := haB
        obtain ⟨hxs, hx0⟩ := (h.carrier_iff x (hBU hx)).1 ha
        rw [abs_of_pos (pos_of_mem_tipBall hx)] at hx0
        exact ⟨Θ' 1 x, mem_image_of_mem _ ⟨hxs, hx0⟩, (happ 1 x hx).symm⟩
      · rw [(hfix 1 a haB).self_of_nhds] at hw
        exact absurd hw haB
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨q x, (h.carrier_iff x (hBU (ht hx))).2 ⟨hx.1, hx.2.trans (le_abs_self _)⟩,
        happ 1 x (ht hx)⟩, mem_image_of_mem _ (hmaps 1 (ht hx))⟩
  let l : Space → ℝ := fun x =>
    fieldLength * (fderiv ℝ (Θ' 1) (Θ 1 x) (EuclideanSpace.single 3 1)) 3
  have hl : ContDiffOn ℝ ∞ l B :=
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp
      ((((hΘ'.contDiff 1).fderiv_right le_rfl).comp (hΘ.contDiff 1)).clm_apply
        contDiff_const))).contDiffOn
  have htip3 : ∀ x ∈ roundSphere tipCentre (1 / 2), Θ 1 x 3 = 0 := fun x hx =>
    slice_of_mem_completedTip (hround ▸ mem_image_of_mem _ hx)
  have hlpos : ∀ x ∈ roundSphere tipCentre (1 / 2), 0 < l x := fun x hx => by
    obtain ⟨c, hc, e⟩ := exists_fderiv_normal hΘ' hsym' (htip3 x hx) 1
    simp only [l, e]
    simpa using mul_pos fieldLength_pos hc
  have hframe : ∀ P : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W,
      P.1.proj ∉ q '' B → P.2.proj = P.1.proj →
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) P = P :=
    fun P h1 h2 => Prod.ext (tangentMap_eq_self_of_eventuallyEq (hfix 1 _ h1))
      (tangentMap_eq_self_of_eventuallyEq (hfix 1 _ (h2 ▸ h1)))
  have hsdiff : completedTip \ capBall.toFun '' ball 0 1 = {x | x ∈ surface ∧ seam ≤ x 0} := by
    ext x
    rw [image_capBall_ball, Set.mem_sdiff, mem_ball_iff_norm, not_lt]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · refine flat_inter_sphere hx (le_antisymm ?_ hn)
        exact mem_closedBall_iff_norm.1 (image_capBall ▸ image_mono hflat hx)
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, le_of_not_gt fun hlt => ?_⟩
      exact hlt.ne (tip_inter_ball hx.1 hx.2 hlt.le).2
  refine ⟨F', ⟨by norm_num, by norm_num [tipRadius], h.contMDiffOn.mono hBU, hinjB,
    fun x hx => h.preservesAt x (hBU hx), fun x hx => h.isInteriorPoint x (hBU hx), ?_, ?_,
    fun x hx j hj => ?_, ?_, ⟨l, hl, fun x hx => ⟨hlpos x hx, fun hxc => ?_⟩⟩,
    fun x hx hxc u v hu hv hu3 hv3 hpos => ?_⟩, fun j => (hsome' j).1, fun Q hQ => ?_,
    fun {m L T g η} H hH htr => ⟨ψ, ⟨hψ, hψ0, hψb, fun j p _ => (hball' j p).symm, hcar, hfr, hnor⟩,
      fun u _ => htr.map (fun Q hQ => ?_) (ψ u) (H.keepsCocores_of_chart
        (fun x hx => (hfix u x hx).self_of_nhds) (happ u) fun y hy i => ?_)⟩⟩
  · rw [Ball.image, himg subset_rfl]
    exact image_mono (hθB (image_subset_iff.2 hcapB))
  · have hi : closedBall (splitCentre true) (1 / 4) ∩ completedTip =
        capBall.toFun '' flatDisc := by
      refine Subset.antisymm ?_ (subset_inter ?_ fun x hx => Or.inl hx)
      · rintro x ⟨hb, hx | ⟨hs, h0⟩⟩
        · exact hx
        · exact (tip_inter_ball hs h0 (mem_closedBall_iff_norm.1 hb)).1
      · exact image_capBall ▸ image_mono hflat
    rw [Ball.image, himg subset_rfl, himg hflat, ← hround',
      ← hinjB.image_inter (hθB (image_subset_iff.2 hcapB)) (hθB htipB),
      ← image_inter (hΘ'.bijective 1).1,
      show capBall.toFun '' closedBall 0 1 = closedBall (splitCentre true) (1 / 4) from
        image_capBall, hi]
  · obtain ⟨p, hp, e⟩ := hj
    exact (hsome' j).2 x hx ⟨p, hp, ((hsome' j).1 hp).symm.trans e⟩
  · have hR : roundSphere tipCentre (1 / 2) ⊆ B := hround' ▸ hθB htipB
    rw [hcB, ← hsdiff, image_sdiff (hΘ'.bijective 1).1, hround', himg ball_subset_closedBall,
      (hinjB.mono hR).image_sdiff, hinjB.image_inter hR
        (hθB (image_subset_iff.2 fun p hp => hcapB p (ball_subset_closedBall hp))),
      sdiff_self_inter]
  · obtain ⟨w, ⟨y, hy, rfl⟩, e⟩ : q x ∈ q '' (Θ' 1 '' {x | x ∈ surface ∧ seam ≤ x 0}) :=
      hcB ▸ ⟨hxc, mem_image_of_mem q (hround' ▸ hx |> hθB htipB)⟩
    have hyB : y ∈ B := htipB (Or.inr hy)
    have hxe : Θ' 1 y = x := hinjB (hmaps 1 hyB) (hθB htipB (hround' ▸ hx)) e
    obtain ⟨c, hc, hd⟩ := exists_fderiv_normal hΘ' hsym' hy.1.1 1
    have hΘx : Θ 1 x = y := by rw [← hxe, (hinv 1 y).2]
    rw [← hnor, hsurf]
    refine ⟨_, h.mem_normal y hy.1 (tipBall_subset hyB) (hy.2.trans (le_abs_self _)), ?_⟩
    rw [framing, htan 1 y hyB, hxe]
    refine congrArg (tangentMap (𝓡 4) (𝓡∂ 4) q) (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show fderiv ℝ (Θ' 1) y (fieldLength • (EuclideanSpace.single 3 1 : Space)) =
      (l x • EuclideanSpace.single 3 1 : Space)
    refine ((fderiv ℝ (Θ' 1) y).map_smul _ _).trans ?_
    simp [l, hΘx, hd, smul_smul]
  · set y := Θ 1 x with hy
    have hyT : y ∈ completedTip := hround ▸ mem_image_of_mem _ hx
    have hyB : y ∈ B := htipB hyT
    have hxy : Θ' 1 y = x := (hinv 1 x).1
    obtain ⟨hys, hy0⟩ : y ∈ surface ∧ seam ≤ y 0 := by
      obtain ⟨w, ⟨y', hy', rfl⟩, e⟩ : q x ∈ q '' (Θ' 1 '' {x | x ∈ surface ∧ seam ≤ x 0}) :=
        hcB ▸ ⟨hxc, mem_image_of_mem q (hround' ▸ hx |> hθB htipB)⟩
      have hxe : Θ' 1 y' = x :=
        hinjB (hmaps 1 (htipB (Or.inr hy'))) (hθB htipB (hround' ▸ hx)) e
      rw [hy, ← hxe, (hinv 1 y').2]
      exact hy'
    rw [← hxy] at hu hv hpos
    obtain ⟨u₀, v₀, hmem, hu₀, hv₀⟩ :=
      exists_orientedFrames hΘ' hrad' hsym' hround' hys hy0 hu hv hu3 hv3 hpos
    rw [← hfr, hsurf]
    refine ⟨_, h.mem_frames _ hmem (tipBall_subset hyB) (hy0.trans (le_abs_self _)), ?_⟩
    have key : ∀ w : Space, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)
        (tangentMap (𝓡 4) (𝓡∂ 4) q ⟨y, w⟩) =
        tangentMap (𝓡 4) (𝓡∂ 4) q ⟨Θ' 1 y, fderiv ℝ (Θ' 1) y w⟩ := htan 1 y hyB
    refine Prod.ext ?_ ?_
    · refine (key u₀).trans ?_
      rw [hu₀, hxy]
    · refine (key v₀).trans ?_
      rw [hv₀, hxy]
  · rw [← hfr]
    refine ⟨?_, fun hQ' => ⟨Q, hQ', ?_⟩⟩
    · rintro ⟨P, hP, rfl⟩
      have hp := F₁.surface.proj_mem_carrier_of_mem_frames hP
      have hnot : P.1.proj ∉ q '' B := fun hin => hQ (by
        obtain ⟨y, hy, e⟩ := hin
        exact ⟨Θ' 1 y, hmaps 1 hy, (happ 1 y hy).symm.trans (congrArg (ψ 1) e)⟩)
      convert hP using 1
      exact hframe P hnot (F₁.surface.proj_eq_of_mem_frames hP)
    · exact hframe Q hQ (F₁.surface.proj_eq_of_mem_frames hQ')
  · exact F₁.surface.proj_eq_of_mem_frames hQ
  · obtain ⟨c, hc, e⟩ := hrad' u y
    constructor
    · intro hz
      have := hH i (Θ' u y) (hmaps u hy) c⁻¹ (inv_pos.2 hc)
      rw [e, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        add_sub_cancel] at this
      exact this hy (e ▸ hz)
    · intro hz
      rw [e]
      exact hH i y hy c hc (e ▸ hmaps u hy) hz

end Lasagna.FoldModel

end
