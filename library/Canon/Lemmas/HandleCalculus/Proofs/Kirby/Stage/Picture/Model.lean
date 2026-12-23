/-
The ball picture of the level over one left hole.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Shell
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Picture.Cap
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Picture.Shell

/-!
# The picture over one hole

In the level over the hole of one row alone, the points off its wall form a cylinder over the
two-sphere, hence the three-sphere less two balls.  Over the outside of the strip of the row this
picture can be taken to be the map of surgery, and near the wall it is radial in the two balls.

## Main results

* `HandleCalculus.Calculus.rowFan_core`: the wall is the middle sphere of the fan of its row.
* `HandleCalculus.Calculus.exists_rowPicture`: the picture.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open HandleCalculus.HollowCut (bump cutFun IsCutData)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k n : ℕ} {c : Fin n → ℂ} (l : Fin k)

/-- Halving commutes with the second coordinate. -/
theorem secondCoord_half_smul (p : E4) :
    secondCoord ((1 / 2 : ℝ) • p) = (1 / 2 : ℝ) • secondCoord p := by
  apply Complex.ext <;> simp [secondCoord]

/-- Away from the holes the level lies in the sphere of radius one half. -/
theorem exists_half_smul_of_level (A : E4 ≃ₗᵢ[ℝ] E4) {p : E4} (hp : columnCut k c p = 0)
    (hout : ∀ i, holeRadius k ≤ ‖secondCoord p - c i‖) :
    ∃ q : SphereThree, p = (1 / 2 : ℝ) • A.symm q.1 := by
  rw [columnCut, IsCutData.cutFun_eq_of_forall fun i =>
    pow_le_pow_left₀ (holeRadius_mem k).1.le (hout i) 2, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (by norm_num)] at hp
  refine ⟨⟨A ((2 : ℝ) • p), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
  · rw [A.norm_map, norm_smul, hp]; norm_num
  · show p = (1 / 2 : ℝ) • A.symm (A ((2 : ℝ) • p))
    rw [A.symm_apply_apply, smul_smul]
    norm_num

/-- Points off the strip are off the hole of the row. -/
theorem holeRadius_le_of_notMem_rowBand {w : ℂ} (hw : w ∉ rowBand l) :
    holeRadius k ≤ ‖w - rowCentre k l‖ := by
  obtain ⟨h0, h1⟩ := rowGap_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  simp only [rowBand, mem_ofPred_eq, not_and_or, not_le] at hw
  rcases hw with h | h
  · have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (w - rowCentre k l))
    have h3 : (w - rowCentre k l).re = w.re + 1 / 8 := by simp [rowCentre]
    rw [h3] at h2
    linarith
  · have h2 := Complex.abs_im_le_norm (w - rowCentre k l)
    have h3 : (w - rowCentre k l).im = w.im - rowHeight k l := rfl
    rw [h3] at h2
    linarith

/-- The wall lies over the strip. -/
theorem mem_rowBand_of_wall {w : ℂ} (him : w.im = rowHeight k l) (hre : w.re ≤ -(1 / 8)) :
    w ∈ rowBand l :=
  ⟨by linarith, by rw [him, sub_self, abs_zero]; linarith [(rowGap_mem k).1]⟩

/-- The fan of a row repeats after a full turn. -/
theorem rowFan_point_add_two_pi (v : E3) (θ : ℝ) :
    (rowFan l).point (v, θ + 2 * Real.pi) = (rowFan l).point (v, θ) := by
  have he : Complex.exp (((θ : ℂ) + 2 * Real.pi) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp [Fan.point, Fan.scale, Fan.dist, Fan.mid, Fan.half, Fan.ray, rowFan, rowSlope, rowRoot, he]

/-- **The wall of a row** is the middle sphere of its fan. -/
theorem rowFan_core (h : IsCutData c (holeRadius k / 4) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)
    (1 / 2)) {i : Fin n} (hi : c i = rowCentre k l) {Θ : Set ℝ}
    (hF : (rowFan l).IsValid k c Θ) (h0 : (0 : ℝ) ∈ Θ) {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → E4}
    (hj : IsLevelCopy (columnNode k c) (Manifold.Orientation.euclidean 4) Y j) (y : Y.carrier) :
    y ∈ leftWall k j l ↔ ∃ v : S2, j y = (rowFan l).point ((v : E3), 0) := by
  constructor
  · rintro ⟨him, hre⟩
    have hp : columnCut k c (j y) = 0 := (hj.2.2.1 ▸ mem_range_self y : j y ∈ _)
    have hw : secondCoord (j y) =
        (rowFan l).centre + (-(1 / 8) - (secondCoord (j y)).re) • (rowFan l).ray 0 := by
      obtain ⟨h1, h2⟩ := rowFan_coords l (-(1 / 8) - (secondCoord (j y)).re) 0
      refine Complex.ext ?_ ?_
      · rw [h1, Real.cos_zero]; ring
      · rw [h2, Real.sin_zero, mul_zero, sub_zero, him]
    obtain ⟨v, hv⟩ := Fan.exists_point_eq hF hp h0
      (mem_Icc_of_level l h hi hp (by linarith) hw) hw
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, hv⟩
    have hd := (hF.near_pos 0 h0).trans_le (Fan.dist_mem hF v h0).1
    obtain ⟨h1, h2⟩ := rowFan_coords l ((rowFan l).dist ((v : E3), 0)) 0
    show (secondCoord (j y)).im = _ ∧ (secondCoord (j y)).re ≤ _
    rw [hv, Fan.point, Kirby.Straightening.secondCoord_join, h1, h2, Real.sin_zero, Real.cos_zero]
    constructor <;> linarith

/-- The radii of one hole alone. -/
theorem isCutData_rowSingle :
    IsCutData (fun _ : Fin 1 => rowCentre k l) (holeRadius k / 4) (holeRadius k ^ 2 / 4)
      (holeRadius k ^ 2) (1 / 2) :=
  isCutData_column (fun _ => ⟨by norm_num [rowCentre],
    show |rowHeight k l| ≤ 1 / 8 by linarith [abs_rowHeight_le l, (rowGap_mem k).1]⟩)
    fun i j h => absurd (Subsingleton.elim i j) h

/-- **Off the wall the level over one hole is a cylinder**, the height giving the angle. -/
theorem exists_offWallChart {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
    (hj : IsLevelCopy (columnNode k fun _ : Fin 1 => rowCentre k l)
      (Manifold.Orientation.euclidean 4) Y j) :
    ∃ χ : S2 × ℝ → Y.carrier, IsSphereChart χ ∧ range χ = (leftWall k j l)ᶜ ∧
      ∀ v t, j (χ (v, t)) = (rowFan l).point ((v : E3), Real.pi + 2 * Real.arctan t) := by
  have hF := rowFan_isValid_single (k := k) l
  have hcut := isCutData_rowSingle (k := k) l
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨y₀, -⟩ : (rowFan l).point ((v₀ : E3), 0) ∈ range j :=
    hj.2.2.1.symm ▸ Fan.columnCut_point hF v₀ (mem_univ _)
  have : Nonempty Y.carrier := ⟨y₀⟩
  obtain ⟨φ, hφ⟩ := Fan.exists_chart hF (isRegular_cut hcut) hj
  have hx : ∀ t, |2 * Real.arctan t| < Real.pi := fun t => by
    obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo t
    rw [abs_lt]; constructor <;> linarith
  refine ⟨fun z => φ (z.1, Real.pi + 2 * Real.arctan z.2), ⟨fun z => ?_, fun z z' he => ?_⟩, ?_,
    fun v t => (hφ _ (mem_univ _)).1⟩
  · have hd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => Real.pi + 2 * Real.arctan t :=
      fun t => isLocalDiffeomorphAt_height (Eventually.of_forall fun x =>
        contDiffAt_const.add (contDiffAt_const.mul Real.contDiff_arctan.contDiffAt)) (by
          rw [(((Real.hasDerivAt_arctan t).const_mul 2).const_add Real.pi).deriv]
          positivity)
    exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph.prodMap hd) z) (hφ _ (mem_univ _)).2
  · have h := congrArg j he
    rw [(hφ _ (mem_univ _)).1, (hφ _ (mem_univ _)).1] at h
    obtain ⟨h1, h2⟩ := Fan.eq_of_point_eq hF (mem_univ _) (mem_univ _) (by
      rw [add_sub_add_left_eq_sub]
      exact (abs_sub _ _).trans_lt (by linarith [hx z.2, hx z'.2])) h
    exact Prod.ext h1 (Real.arctan_injective (by linarith))
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨⟨v, t⟩, rfl⟩ ⟨him, hre⟩
    have hd := (hF.near_pos (Real.pi + 2 * Real.arctan t) (mem_univ _)).trans_le
      (Fan.dist_mem hF v (mem_univ _)).1
    obtain ⟨h1, h2⟩ := rowFan_coords l ((rowFan l).dist ((v : E3), Real.pi + 2 * Real.arctan t))
      (Real.pi + 2 * Real.arctan t)
    rw [(hφ _ (mem_univ _)).1, Fan.point, Kirby.Straightening.secondCoord_join] at him hre
    rw [h2, add_comm Real.pi, Real.sin_add_pi] at him
    rw [h1, add_comm Real.pi, Real.cos_add_pi] at hre
    have hs : Real.sin (2 * Real.arctan t) = 0 := by
      rw [add_comm Real.pi] at hd
      nlinarith
    rw [(Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 (hx t)).1 (abs_lt.1 (hx t)).2).1 hs,
      Real.cos_zero] at hre
    rw [add_comm Real.pi,
      (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 (hx t)).1 (abs_lt.1 (hx t)).2).1 hs] at hd
    linarith
  · have hp : columnCut k (fun _ : Fin 1 => rowCentre k l) (j y) = 0 :=
      (hj.2.2.1 ▸ mem_range_self y : j y ∈ _)
    set z := secondCoord (j y) - rowCentre k l with hz
    have hw : secondCoord (j y) =
        (rowFan l).centre + ‖z‖ • (rowFan l).ray (Real.pi + z.arg) := by
      rw [show (rowFan l).centre = rowCentre k l from rfl, Fan.ray,
        show (rowFan l).dir = -1 from rfl, Complex.real_smul]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, neg_one_mul, neg_neg,
        Complex.norm_mul_exp_arg_mul_I, hz, add_sub_cancel]
    obtain ⟨v, hv⟩ := Fan.exists_point_eq hF hp (mem_univ _)
      (mem_Icc_of_level l hcut (i := 0) rfl hp (norm_nonneg z) hw) hw
    have hne : z.arg ≠ Real.pi := fun he => by
      obtain ⟨hr, hi⟩ := Complex.arg_eq_pi_iff.1 he
      have h1 : z.im = (secondCoord (j y)).im - rowHeight k l := rfl
      have h2 : z.re = (secondCoord (j y)).re + 1 / 8 := by simp [z, rowCentre]
      exact hy ⟨by linarith, by linarith⟩
    refine ⟨(v, Real.tan (z.arg / 2)), hj.2.1.injective ?_⟩
    rw [(hφ _ (mem_univ _)).1]
    dsimp only
    rw [Real.arctan_tan (by linarith [Complex.neg_pi_lt_arg z])
      (by linarith [(Complex.arg_le_pi z).lt_of_ne hne]), mul_div_cancel₀ _ two_ne_zero]
    exact hv

/-- **The picture over one hole**: off the wall the sphere less two balls over the strip, the map
of surgery off the strip, and radial in the balls near the wall. -/
theorem exists_rowPicture {A : E4 ≃ₗᵢ[ℝ] E4}
    (hA : 0 < LinearMap.det (A.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (hpole : A.symm SphereThree.northPole.1 = Kirby.Straightening.join 0 1) {α β m : ℝ → ℝ}
    (hα : IsRadialChange (bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2)) (holeRadius k ^ 2)
      (holeRadius k ^ 2 / 4) α β m) :
    ∃ (Y : ClosedOrientedManifold 3) (j : Y.carrier → E4) (ι : Y.carrier → SphereThree)
      (e : Bool → E3 → SphereThree),
      IsLevelCopy (columnNode k fun _ : Fin 1 => rowCentre k l)
        (Manifold.Orientation.euclidean 4) Y j ∧
      (∀ y ∉ leftWall k j l, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y) ∧
      InjOn ι (leftWall k j l)ᶜ ∧
      ι '' (leftWall k j l)ᶜ = (⋃ b, e b '' closedBall 0 (1 / 2))ᶜ ∧
      (∀ b, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e b) ∧ Injective (e b)) ∧
      Disjoint (range (e true)) (range (e false)) ∧
      (∀ b u, (1 / 2 : ℝ) • secondCoord (A.symm (e b u).1) ∈ rowBand l) ∧
      (∀ y ∉ leftWall k j l, (secondCoord (j y) ∈ rowBand l ↔
        (1 / 2 : ℝ) • secondCoord (A.symm (ι y).1) ∈ rowBand l)) ∧
      (∀ (y : Y.carrier) (q : SphereThree), j y = (1 / 2 : ℝ) • A.symm q.1 →
        (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∉ rowBand l → ι y = q) ∧
      ∀ (b : Bool) (v : S2) (r : ℝ) (y : Y.carrier), 1 / 2 < r →
        j y = (rowFan l).point ((v : E3), -faceSign b * (wallWidth k * Real.arctan (r - 1 / 2))) →
        ι y = e b (r • (v : E3)) := by
  have hcut := isCutData_rowSingle (k := k) l
  obtain ⟨Y, j, ψ, σ, h⟩ := exists_isColumnLevel hcut hA hpole hα
  obtain ⟨χ, hχ, hχr, hχj⟩ := exists_offWallChart l h.isLevelCopy
  obtain ⟨ec, R, hec, heci, hmiss, hcov⟩ := exists_cap l A
  obtain ⟨e₀, he₀, he₀i, he₀d, he₀r, he₀f⟩ := exists_endBalls k
  have : Nonempty (S2 × ℝ) := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  set Φ : Y.carrier → SphereThree := shellPoint ∘ invFun χ with hΦdef
  have hΦ : ∀ y ∈ range χ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ y := by
    rintro _ ⟨z, rfl⟩
    exact IsLocalDiffeomorphAt.comp _ _ (hχ.isLocalDiffeomorphAt_invFun z)
      (isSphereChart_shellPoint.isLocalDiffeomorph _)
  have hΦi : InjOn Φ (range χ) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
    simp only [Φ, comp_apply, leftInverse_invFun hχ.injective a,
      leftInverse_invFun hχ.injective b] at he
    rw [isSphereChart_shellPoint.injective he]
  -- the cap avoids the circle and the wall
  have hoff : ∀ u, ec u ∉ (roundFramedLink h.circles).toLink.sphereImage ∧ ψ (ec u) ∈ range χ :=
    fun u => by
      have hq : ec u ∉ (roundFramedLink h.circles).toLink.sphereImage := fun hm => by
        obtain ⟨i, hi⟩ := (mem_sphereImage_roundFramedLink_iff h.circles _).1 hm
        refine hmiss u ?_
        rw [hi, unitCentre, smul_inv_smul₀ (by norm_num)]
        exact ⟨rfl, le_rfl⟩
      refine ⟨hq, ?_⟩
      rw [hχr]
      rintro ⟨him, hre⟩
      obtain ⟨a, ha, he⟩ := h.exists_pos_smul_eq hq (i := 0)
        fun l' hl' => absurd (Subsingleton.elim l' 0) hl'
      have h1 := congrArg Complex.re he
      have h2 := congrArg Complex.im he
      simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        at h1 h2
      refine hmiss u ⟨?_, ?_⟩
      · rw [him] at h2
        have h3 : (rowCentre k l).im = rowHeight k l := rfl
        simp only [h3, sub_self] at h2
        have := mul_left_cancel₀ ha.ne' ((mul_zero a).trans h2)
        simp only [Complex.smul_im, smul_eq_mul]
        linarith
      · have h3 : (rowCentre k l).re = -(1 / 8) := rfl
        simp only [h3] at h1
        simp only [Complex.smul_re, smul_eq_mul]
        nlinarith
  set f : E3 → SphereThree := fun u => Φ (ψ (ec u)) with hfdef
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun u =>
    IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (hec u) (h.gluing.exterior_localDiffeomorph _ (hoff u).1))
      (hΦ _ (hoff u).2)
  have hfi : Injective f := fun a b he => heci
    (h.gluing.exterior_injective (hoff a).1 (hoff b).1 (hΦi (hoff a).2 (hoff b).2 he))
  obtain ⟨g, hg⟩ := exists_diffeomorph_ball hf hfi hec heci R
  set ι : Y.carrier → SphereThree := g ∘ Φ with hιdef
  -- over the outside of the strip it inverts the map of surgery
  have hid : ∀ (y : Y.carrier) (q : SphereThree), j y = (1 / 2 : ℝ) • A.symm q.1 →
      (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∉ rowBand l → ι y = q := fun y q hy hq => by
    obtain ⟨u, hu, rfl⟩ := not_not.1 fun hn => hq (hcov q hn)
    have hj' := h.apply_eq_self (q := ec u) fun _ => holeRadius_le_of_notMem_rowBand l hq
    rw [h.isLevelCopy.2.1.injective (hy.trans hj'.symm)]
    exact hg u hu
  have hout : ∀ q : SphereThree, (1 / 2 : ℝ) • secondCoord (A.symm q.1) ∉ rowBand l →
      ∃ y, y ∉ leftWall k j l ∧ ι y = q ∧ secondCoord (j y) ∉ rowBand l := fun q hq => by
    have hj' := h.apply_eq_self (q := q) fun _ => holeRadius_le_of_notMem_rowBand l hq
    have hw : secondCoord (j (ψ q)) = (1 / 2 : ℝ) • secondCoord (A.symm q.1) := by
      rw [hj', secondCoord_half_smul]
    exact ⟨ψ q, fun hm => hq (hw ▸ mem_rowBand_of_wall l hm.1 hm.2), hid _ q hj' hq, hw ▸ hq⟩
  have hloc : ∀ y ∉ leftWall k j l, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y := fun y hy =>
    IsLocalDiffeomorphAt.comp _ _ (hΦ y (hχr ▸ hy)) (g.isLocalDiffeomorph _)
  have hinj : InjOn ι (leftWall k j l)ᶜ := fun a ha b hb he =>
    hΦi (hχr ▸ ha) (hχr ▸ hb) (g.injective he)
  set e : Bool → E3 → SphereThree := fun b => g ∘ e₀ b
  have himg : ι '' (leftWall k j l)ᶜ = (⋃ b, e b '' closedBall 0 (1 / 2))ᶜ := by
    rw [← hχr, ← range_comp, hιdef, hΦdef, comp_assoc, comp_assoc,
      invFun_comp hχ.injective, comp_id, range_comp, he₀r, image_compl_eq (f := ⇑g) g.bijective,
      image_iUnion]
    simp only [e, image_comp]
  have hface : ∀ (b : Bool) (v : S2) (r : ℝ) (y : Y.carrier), 1 / 2 < r →
      j y = (rowFan l).point ((v : E3), -faceSign b * (wallWidth k * Real.arctan (r - 1 / 2))) →
      ι y = e b (r • (v : E3)) := fun b v r y hr hy => by
    set x := wallWidth k * Real.arctan (r - 1 / 2) with hx
    have hx0 : 0 < x := mul_pos (wallWidth_mem k).1 (by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by linarith))
    have hx1 : x < Real.pi := by
      have := abs_mul_arctan_le (wallWidth k) (r - 1 / 2)
      rw [abs_of_pos (wallWidth_mem k).1] at this
      nlinarith [le_abs_self x, (wallWidth_mem k).2, Real.pi_pos]
    set t := Real.tan (faceSign b * (Real.pi - x) / 2)
    have ht : 2 * Real.arctan t = faceSign b * (Real.pi - x) := by
      rw [Real.arctan_tan] <;> cases b <;> simp [faceSign] <;> linarith
    have hyχ : y = χ (v, t) := h.isLevelCopy.2.1.injective (by
      rw [hy, hχj, ht]
      cases b
      · simp [faceSign]
      · rw [← rowFan_point_add_two_pi]
        congr 2
        simp [faceSign]
        ring)
    rw [hyχ]
    show g (Φ (χ (v, t))) = g (e₀ b (r • (v : E3)))
    simp only [Φ, comp_apply, leftInverse_invFun hχ.injective (v, t)]
    rw [he₀f b v r t hr ht]
  refine ⟨Y, j, ι, e, h.isLevelCopy, hloc, hinj, himg, fun b => ⟨fun u =>
    IsLocalDiffeomorphAt.comp _ _ (he₀ b u) (g.isLocalDiffeomorph _),
    g.injective.comp (he₀i b)⟩, ?_, fun b u => ?_, fun y hy => ?_, hid, hface⟩
  · simp only [e, range_comp]
    exact disjoint_image_of_injective g.injective he₀d
  · -- the balls lie over the strip
    by_contra hn
    obtain ⟨y₀, hy₀, hιy₀, hwy₀⟩ := hout _ hn
    rcases le_or_gt ‖u‖ (1 / 2) with hu | hu
    · have hm : e b u ∈ ι '' (leftWall k j l)ᶜ := ⟨y₀, hy₀, hιy₀⟩
      rw [himg] at hm
      exact hm (mem_iUnion.2 ⟨b, u, mem_closedBall_zero_iff.2 hu, rfl⟩)
    · have hu0 : 0 < ‖u‖ := lt_trans (by norm_num) hu
      obtain ⟨v, hv⟩ : ∃ v : S2, u = ‖u‖ • (v : E3) :=
        ⟨⟨‖u‖⁻¹ • u, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']⟩,
          by rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]⟩
      have hθ : -faceSign b * (wallWidth k * Real.arctan (‖u‖ - 1 / 2)) ∈ rowAngles k := by
        rw [← mul_assoc]
        refine mul_arctan_mem_rowAngles ?_ _
        rw [abs_mul, abs_of_pos (wallWidth_mem k).1]
        cases b <;> simp [faceSign]
      have hF := rowFan_isValid_single (k := k) l
      obtain ⟨y, hy⟩ : (rowFan l).point ((v : E3),
          -faceSign b * (wallWidth k * Real.arctan (‖u‖ - 1 / 2))) ∈ range j :=
        h.isLevelCopy.2.2.1.symm ▸ Fan.columnCut_point hF v (mem_univ _)
      have hy' : secondCoord (j y) ∈ rowBand l := by
        rw [hy, Fan.point, Kirby.Straightening.secondCoord_join]
        exact (mem_rowBand l hθ (Fan.dist_mem hF v (mem_univ _))).1
      have hιy : ι y = e b u := by rw [hface b v ‖u‖ y hu hy, ← hv]
      have hyw : y ∉ leftWall k j l := fun hm => by
        obtain ⟨v', hv'⟩ := (rowFan_core l hcut (i := 0) rfl hF (mem_univ _) h.isLevelCopy y).1 hm
        rw [hy] at hv'
        have hsmall :
            |-faceSign b * (wallWidth k * Real.arctan (‖u‖ - 1 / 2)) - 0| < 2 * Real.pi := by
          rw [sub_zero]
          have := abs_lt.2 hθ
          linarith [(rowGap_mem k).2, Real.pi_gt_three]
        have hx0 := (Fan.eq_of_point_eq hF (mem_univ _) (mem_univ _) hsmall hv').2
        have hne : Real.arctan (‖u‖ - 1 / 2) ≠ 0 :=
          fun h0 => absurd (Real.arctan_eq_zero_iff.1 h0) (by linarith)
        exact mul_ne_zero (by cases b <;> simp [faceSign])
          (mul_ne_zero (wallWidth_mem k).1.ne' hne) hx0
      exact hwy₀ (hinj hy₀ hyw (hιy₀.trans hιy.symm) ▸ hy')
  · constructor
    · intro hw
      by_contra hn
      obtain ⟨y₀, hy₀, hιy₀, hwy₀⟩ := hout _ hn
      exact hwy₀ (hinj hy₀ hy hιy₀ ▸ hw)
    · intro hw
      by_contra hn
      obtain ⟨q, hq⟩ := exists_half_smul_of_level A
        (h.isLevelCopy.2.2.1 ▸ mem_range_self y : j y ∈ _)
        fun _ => holeRadius_le_of_notMem_rowBand l hn
      rw [hq, secondCoord_half_smul] at hn
      rw [hid y q hq hn] at hw
      exact hn hw

end HandleCalculus.Calculus

end
