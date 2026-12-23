/-
Coordinates of four-space about the neck of the standard handle.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.Twist.Handle.NeckWindow
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Coordinates about the neck

The parametrisation of the neck ball extends to a diffeomorphism of `ℝ⁴`.  After the straightening
it carries the long barrel, near the tube, onto the standard handle, and near the two discs it is
the parametrisation of the ball.  The neck ball may be turned about its axis through half a turn,
which reverses the tube.

## Main definitions and results

* `Lasagna.StandardHandle.IsNeckChart`: the coordinates.
* `Lasagna.StandardHandle.exists_neckChart`: they exist.
* `Lasagna.StandardHandle.IsNeckChart.exists_turned`: the reversed ones.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A ball has positive Jacobian at the points of the closed unit ball. -/
theorem Ball.det_fderiv_pos (b : Ball (Manifold.Orientation.euclidean 4)) {x : E4}
    (hx : x ∈ closedBall (0 : E4) 1) : 0 < (fderiv ℝ b.toFun x).det := by
  obtain ⟨U, -, hcU, -, -, hor, -⟩ := b.exists_open'
  obtain ⟨B₀, hB, hBo⟩ := hor x (hcU hx)
  let B : E4 ≃ₗ[ℝ] E4 := B₀
  have hB' : (B : E4 →ₗ[ℝ] E4) = (fderiv ℝ b.toFun x).toLinearMap := by
    ext v : 1
    exact (hB v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := b.toFun) (x := x)) v :)
  show 0 < LinearMap.det (fderiv ℝ b.toFun x).toLinearMap
  rw [← hB']
  exact (_root_.Orientation.map_eq_iff_det_pos _ B (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo)

/-- A ball composed with a linear isometry which preserves orientation. -/
theorem Ball.exists_rotated (b : Ball (Manifold.Orientation.euclidean 4)) (R : E4 →L[ℝ] E4)
    (hR : ∀ x, ‖R x‖ = ‖x‖) (hdet : 0 < R.det) :
    ∃ b' : Ball (Manifold.Orientation.euclidean 4), ∀ x, b'.toFun x = b.toFun (R x) := by
  obtain ⟨U, hU, hcU, hs, hinj, hpres, -⟩ := b.exists_open'
  have hRi : Function.Injective R := fun x y e => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← hR, map_sub, e, sub_self, norm_zero]
  refine ⟨⟨fun x => b.toFun (R x), R ⁻¹' U, hU.preimage R.continuous, fun x hx => hcU ?_, ?_,
    fun x hx y hy e => hRi (hinj hx hy e), fun p hp => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun _ => rfl⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [hR]
  · exact hs.comp R.contDiff.contMDiff.contMDiffOn fun x hx => hx
  · refine Manifold.Orientation.PreservesAt.comp (hpres _ hp)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((hs.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 R.differentiableAt)
    rwa [R.fderiv]

namespace StandardHandle

open Lasagna.TubeNeck (tubeSet discsSet barrel sideBarrel)

/-- Coordinates about the neck: `φ` is the neck ball after the linear map `L`, which fixes two
coordinates and the absolute values of the other two, and on the open set `N` about tube and
discs the diffeomorphism `G` is the map of the neck after the straightening; everywhere it takes
to the two balls of `φ` what the straightening takes to the unit balls. -/
def IsNeckChart (φ : Ball (Manifold.Orientation.euclidean 4)) (L : E4 →L[ℝ] E4)
    (G : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (N : Set E4) : Prop :=
  φ.image ⊆ Metric.ball 0 1 ∧ (∀ x, φ.toFun x = invert (neckMap (L x))) ∧
    (∀ x, L x 0 = x 0 ∧ L x 1 = x 1 ∧ L x 2 ^ 2 = x 2 ^ 2 ∧ L x 3 ^ 2 = x 3 ^ 2) ∧
    IsOpen N ∧ tubeSet ∪ discsSet ⊆ N ∧
    (∀ x ∈ N, |x 0| < 1 ∧ straighten x 1 ^ 2 + straighten x 2 ^ 2 ≤ 1 ∧
      G x = invert (neckMap (L (straighten x)))) ∧
    ∀ x, (G x ∈ φ.toFun '' Metric.ball 0 1 ↔ ‖straighten x‖ < 1) ∧
      (G x ∈ φ.image ↔ ‖straighten x‖ ≤ 1)

/-- Tube and discs lie in the slab, within distance one, near the axis. -/
theorem bounds_of_mem {x : E4} (hx : x ∈ tubeSet ∪ discsSet) :
    |x 0| ≤ 4 / 5 ∧ ‖x‖ ≤ 1 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 9 / 25 := by
  rcases hx with ⟨hb, h⟩ | ⟨⟨b, hb⟩, h⟩
  · exact ⟨h, (TubeNeck.norm_le_one_iff_barrel hb).1.2 h,
      hb.2.trans_le (TubeNeck.profile_le _ _)⟩
  · refine ⟨h, (TubeNeck.norm_le_one_iff_side hb).1.2 h, ?_⟩
    have h2 := (TubeNeck.mem_sideBarrel_iff.1 hb).2
    simp [TubeNeck.axis_apply.2.1, TubeNeck.axis_apply.2.2.1] at h2
    exact h2.trans_le (TubeNeck.profile_le _ _)

/-- **Coordinates about the neck exist.** -/
theorem exists_neckChart : ∃ φ L G N, IsNeckChart φ L G N := by
  obtain ⟨S, φ, hS, hφ, him⟩ := exists_neckBall
  have hcoord : ∀ x, S x 0 = x 0 ∧ S x 1 = x 1 ∧ S x 2 ^ 2 = x 2 ^ 2 ∧ S x 3 ^ 2 = x 3 ^ 2 := by
    intro x
    rcases hS with rfl | rfl <;> simp [flipCoord_apply]
  obtain ⟨U, hU, hcU, hs, hinj, hpres, -⟩ := φ.exists_open'
  have hbij : ∀ x ∈ U, Function.Bijective (fderiv ℝ φ.toFun x) := fun x hx => by
    obtain ⟨A, hA, -⟩ := hpres x hx
    have e : (fderiv ℝ φ.toFun x : E4 → E4) = A := funext fun v =>
      ((DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := φ.toFun) (x := x)) v :).symm.trans
        (hA v).symm)
    rw [e]
    exact A.bijective
  obtain ⟨Θ, hΘ, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball hU hcU
    (contMDiffOn_iff_contDiffOn.1 hs) hinj hbij
    (φ.det_fderiv_pos (mem_closedBall_self zero_le_one))
  obtain ⟨N₀, hN₀, hcN₀, hN₀e⟩ :
      ∃ N₀, IsOpen N₀ ∧ closedBall (0 : E4) 1 ⊆ N₀ ∧ ∀ y ∈ N₀, Θ 1 y = φ.toFun y := by
    obtain ⟨N₀, hN₀, hsub, he⟩ := eventually_nhdsSet_iff_exists.1 hev
    exact ⟨N₀, hN₀, hsub, fun y hy => he y hy⟩
  obtain ⟨hΘs, -, ⟨Θ', hΘ's, hinv⟩, -⟩ := id hΘ
  let F : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun y => (hinv 1 y).1
      right_inv := fun y => (hinv 1 y).2
      contMDiff_toFun := (hΘs.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hΘ's.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hψ : Continuous (straighten : E4 → E4) := straighten.contMDiff.continuous
  refine ⟨φ, S, straighten.trans F, straighten ⁻¹' N₀ ∩ {x | |x 0| < 1} ∩
    {x | straighten x 1 ^ 2 + straighten x 2 ^ 2 < 1}, him, hφ, hcoord, ?_, fun x hx => ?_, ?_,
    fun x => ?_⟩
  · exact ((hN₀.preimage hψ).inter
      (isOpen_lt (contDiff_coord 0).continuous.abs continuous_const)).inter
      (isOpen_lt ((((contDiff_coord 1).continuous.comp hψ).pow 2).add
        (((contDiff_coord 2).continuous.comp hψ).pow 2)) continuous_const)
  · obtain ⟨h0, h1, h2⟩ := bounds_of_mem hx
    refine ⟨⟨?_, show |x 0| < 1 by linarith⟩, ?_⟩
    · show straighten x ∈ N₀
      rw [straighten_of_abs_le h0]
      exact hcN₀ (mem_closedBall_zero_iff.2 h1)
    · show straighten x 1 ^ 2 + straighten x 2 ^ 2 < 1
      rw [straighten_of_abs_le h0]
      linarith
  · rintro x ⟨⟨hx₀, hx1⟩, hx2⟩
    have e : (straighten.trans F) x = φ.toFun (straighten x) := hN₀e _ hx₀
    exact ⟨hx1, le_of_lt hx2, e.trans (hφ _)⟩
  · have hB : ∀ T ⊆ closedBall (0 : E4) 1, φ.toFun '' T = F '' T := fun T hT =>
      image_congr fun y hy => (hN₀e y (hcN₀ (hT hy))).symm
    constructor
    · rw [hB _ ball_subset_closedBall, ← mem_ball_zero_iff]
      exact F.injective.mem_set_image
    · rw [show φ.image = φ.toFun '' closedBall 0 1 from rfl, hB _ subset_rfl,
        ← mem_closedBall_zero_iff]
      exact F.injective.mem_set_image

namespace IsNeckChart

variable {φ : Ball (Manifold.Orientation.euclidean 4)} {L : E4 →L[ℝ] E4}
  {G : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {N : Set E4}

/-- Near the long barrel the coordinates meet the handle in it. -/
theorem mem_carrier_iff (h : IsNeckChart φ L G N) {x : E4} (hx : x ∈ N) :
    G x ∈ carrier ↔ x ∈ barrel (4 / 5) := by
  obtain ⟨-, -, hL, -, -, hN, -⟩ := h
  obtain ⟨h0, h1, e⟩ := hN x hx
  obtain ⟨-, l1, l2, l3⟩ := hL (straighten x)
  rw [e, invert_neckMap_mem_carrier_iff_of_sq_le (by rw [l1, l2]; exact h1),
    ← straighten_cylinder_iff h0.le, l1, l2, ← pow_eq_zero_iff two_ne_zero, l3,
    pow_eq_zero_iff two_ne_zero]

/-- At tube and discs the coordinates are the ball, with its differential. -/
theorem eq_ball (h : IsNeckChart φ L G N) {x : E4} (hx : x ∈ tubeSet ∪ discsSet) :
    G x = φ.toFun x ∧ fderiv ℝ G x = fderiv ℝ φ.toFun x := by
  obtain ⟨-, hφ, -, hNo, hsub, hN, -⟩ := h
  obtain ⟨h0, h1, -⟩ := bounds_of_mem hx
  obtain ⟨U, hU, hcU, hs, -⟩ := φ.exists_open'
  have hψx : straighten x = x := straighten_of_abs_le h0
  refine ⟨by rw [(hN x (hsub hx)).2.2, hψx, hφ], ?_⟩
  have hev : (G : E4 → E4) =ᶠ[𝓝 x] φ.toFun ∘ straighten := by
    filter_upwards [hNo.mem_nhds (hsub hx)] with y hy
    rw [(hN y hy).2.2, Function.comp_apply, hφ]
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ φ.toFun (straighten x) := by
    rw [hψx]
    exact ((contMDiffOn_iff_contDiffOn.1 hs).contDiffAt
      (hU.mem_nhds (hcU (mem_closedBall_zero_iff.2 h1)))).differentiableAt (by simp)
  rw [fderiv_comp x hd ((straighten.contMDiff.contDiff).differentiable (by simp) x), hψx]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply, fderiv_straighten_of_abs_le h0]

/-- The tangent map of the coordinates at tube and discs is that of the ball. -/
theorem tangentMap_eq (h : IsNeckChart φ L G N) {v : TangentBundle (𝓡 4) E4}
    (hv : v.proj ∈ tubeSet ∪ discsSet) :
    tangentMap (𝓡 4) (𝓡 4) G v = tangentMap (𝓡 4) (𝓡 4) φ.toFun v := by
  obtain ⟨e1, e2⟩ := h.eq_ball hv
  rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply, e1, e2]

/-- **The reversed coordinates.** -/
theorem exists_turned (h : IsNeckChart φ L G N) :
    ∃ φ' L' G' N', IsNeckChart φ' L' G' N' ∧ ∀ (x v : E4), x 2 = 0 → x 3 = 0 →
      G' x = G x ∧ fderiv ℝ G' x v = fderiv ℝ G x (!₂[v 0, v 1, -v 2, -v 3]) := by
  obtain ⟨him, hφ, hL, hNo, hsub, hN, hB⟩ := h
  set R : E4 →L[ℝ] E4 := (flipCoord 2).comp (flipCoord 3)
  have hR : ∀ x, R x = !₂[x 0, x 1, -x 2, -x 3] := fun x => by
    ext i; fin_cases i <;> simp [R, flipCoord_apply]
  have hRR : ∀ x, R (R x) = x := fun x => by
    rw [hR, hR]; ext i; fin_cases i <;> simp
  have hRn : ∀ x, ‖R x‖ = ‖x‖ := fun x => by
    simp only [R, ContinuousLinearMap.comp_apply, norm_flipCoord]
  obtain ⟨φ', hφ'⟩ := φ.exists_rotated R hRn (by
    rw [show R.det = 1 from det_flipCoord_pair 2 3]; norm_num)
  have hRψ : ∀ x, straighten (R x) = R (straighten x) := fun x => by
    rw [straighten_apply, straighten_apply, hR, hR]
    ext i; fin_cases i <;> simp [straightenMap]
  let RD : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := R
      invFun := R
      left_inv := hRR
      right_inv := hRR
      contMDiff_toFun := R.contDiff.contMDiff
      contMDiff_invFun := R.contDiff.contMDiff }
  refine ⟨φ', L.comp R, RD.trans G, R ⁻¹' N, ⟨?_, fun x => by rw [hφ', hφ]; rfl, fun x => ?_,
    hNo.preimage R.continuous, fun x hx => hsub ?_, fun x hx => ?_, fun x => ?_⟩,
    fun x v h2 h3 => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hφ']
    refine him (mem_image_of_mem _ ?_)
    rwa [mem_closedBall_zero_iff, hRn, ← mem_closedBall_zero_iff]
  · obtain ⟨l0, l1, l2, l3⟩ := hL (R x)
    rw [ContinuousLinearMap.comp_apply, l0, l1, l2, l3, hR]
    simp
  · rw [hR]
    rcases hx with ⟨⟨t3, t⟩, ta⟩ | ⟨⟨b, hb⟩, ta⟩
    · exact Or.inl ⟨⟨by simp [t3], by simpa using t⟩, by simpa using ta⟩
    · refine Or.inr ⟨⟨b, TubeNeck.mem_sideBarrel_iff.2 ?_⟩, by simpa using ta⟩
      obtain ⟨s3, s⟩ := TubeNeck.mem_sideBarrel_iff.1 hb
      obtain ⟨-, a1, a2, a3⟩ := TubeNeck.axis_apply
      simp [a1, a2, a3] at s3 s
      exact ⟨by simp [a3, s3], by simpa [a1, a2] using s⟩
  · obtain ⟨c0, c1, c2⟩ := hN (R x) hx
    rw [hRψ] at c1 c2
    exact ⟨by simpa [hR] using c0, by simpa [hR] using c1, c2⟩
  · have himg : ∀ T : Set E4, (∀ y ∈ T, R y ∈ T) → φ'.toFun '' T = φ.toFun '' T := fun T hT => by
      ext z
      constructor <;> rintro ⟨y, hy, rfl⟩
      · exact ⟨R y, hT y hy, (hφ' y).symm⟩
      · exact ⟨R y, hT y hy, by rw [hφ', hRR]⟩
    obtain ⟨b1, b2⟩ := hB (R x)
    rw [hRψ, hRn] at b1 b2
    refine ⟨?_, ?_⟩
    · rw [himg _ fun y hy => by rwa [mem_ball_zero_iff, hRn, ← mem_ball_zero_iff]]
      exact b1
    · rw [show φ'.image = φ'.toFun '' closedBall 0 1 from rfl,
        himg _ fun y hy => by rwa [mem_closedBall_zero_iff, hRn, ← mem_closedBall_zero_iff]]
      exact b2
  · have hx : R x = x := by
      rw [hR]; ext i; fin_cases i <;> simp [h2, h3]
    refine ⟨congrArg G hx, ?_⟩
    rw [show (RD.trans G : E4 → E4) = G ∘ R from rfl,
      fderiv_comp x ((G.contMDiff.contDiff).differentiable (by simp) _) R.differentiableAt,
      R.fderiv, hx, ContinuousLinearMap.comp_apply, hR]

end IsNeckChart

end StandardHandle

end Lasagna

end
