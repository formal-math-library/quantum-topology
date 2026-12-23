/-
The part of the column level on the right, and turns of the walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Balls
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Pole
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Crossings
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Walls.Row
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Profile

/-!
# The right ball and turns of the walls

Right of the line at `-1/16` the column level is a cap of the round sphere, so it lies in a
parametrised ball; a diffeomorphism preserving the orientation is made the identity right of the
line at `-1/32` by an isotopy in any connected open set holding the cap and its image.  A wall
meets the outside of space less the circles in two points only, so finitely many points of the
walls are moved off the outside by turning the walls inside thin collars.

## Main results

* `HandleCalculus.Calculus.exists_fix_right`: the disc theorem on the right.
* `HandleCalculus.Calculus.exists_rotate_walls`: the turns.
-/

noncomputable section

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree toSphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump IsCutData)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k n : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {α β m : ℝ → ℝ}

/-- A point of the level with a nonzero first coordinate comes from space less the circles. -/
theorem IsColumnLevel.mem_exteriorImage {σ : Fin n → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k c Y j A ψ σ α β m) {y : Y.carrier} (hy : firstCoord (j y) ≠ 0) :
    y ∈ exteriorImage (roundFramedLink h.circles) ψ := by
  have hb := isHoleProfile_bump (by have := (holeRadius_mem k).1; positivity) h.cutData.lt
  have hc := isHoleSystem_of_isCutData h.cutData
  have hcut : HollowCut.cutFun c (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2) (j y) = 0 := by
    have : j y ∈ (columnNode k c).level := h.isLevelCopy.2.2.1 ▸ mem_range_self y
    exact this
  have hout : ∀ i, holeRadius k ^ 2 / 4 < ‖secondCoord (j y) - c i‖ ^ 2 := fun i => by
    refine lt_of_le_of_ne ((h.cutData.norm_le_of_le hcut.le).2 i) fun e => hy ?_
    have hz := h.cutData.cutFun_eq (p := j y) (i := i) (e ▸ h.cutData.lt.le)
    rw [hcut, ← e, HollowCut.bump_self h.cutData.lt, sub_self, mul_zero, sub_zero] at hz
    have h0 : (j y) 0 = 0 := by nlinarith [sq_nonneg ((j y) 1)]
    have h1 : (j y) 1 = 0 := by nlinarith [sq_nonneg ((j y) 0)]
    simp [firstCoord, Complex.ext_iff, h0, h1]
  obtain ⟨x, hx, hxy⟩ := exists_holeMap_eq (ν := holeRadius k ^ 2) (ρ := 1 / 2) hc hb h.radial hout
  have hnorm : ‖x‖ ^ 2 = (1 / 2) ^ 2 := by
    have e := cutFun_holeMap hc hb h.radial hx
    rw [hxy, hcut, eq_comm, mul_eq_zero] at e
    linarith [e.resolve_left (holeFactor_pos hc hb h.radial hx).ne']
  have hz : firstCoord x ≠ 0 := fun h0 => hy (by
    rw [← hxy, holeMap, Kirby.Straightening.firstCoord_join, h0, smul_zero])
  let q : SphereThree := ⟨A ((2 : ℝ) • x), mem_sphere_zero_iff_norm.2 (by
    rw [A.norm_map, norm_smul, Real.norm_ofNat,
      (sq_eq_sq₀ (norm_nonneg x) (by norm_num)).1 hnorm]
    norm_num)⟩
  have hq : A.symm q.1 = (2 : ℝ) • x := A.symm_apply_apply _
  have hqs : q ∉ (roundFramedLink h.circles).toLink.sphereImage := fun hm => by
    obtain ⟨i, hi⟩ := (mem_sphereImage_roundFramedLink_iff h.circles q).1 hm
    have hw : secondCoord ((2 : ℝ) • x) = (2 : ℝ) • secondCoord x := by
      apply Complex.ext <;> simp [secondCoord]
    rw [hq, hw, unitCentre] at hi
    refine (hx i).ne' ?_
    rw [smul_right_injective ℂ (two_ne_zero' ℝ) (show (2 : ℝ) • secondCoord x = (2 : ℝ) • c i by
      simpa using hi)]
    simp
  have hjq : ψ q = y := h.isLevelCopy.2.1.injective (by
    rw [h.apply q hqs, hq, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, hxy])
  have hP : q ≠ SphereThree.northPole := fun e => hz (by
    have := congrArg firstCoord (hq.symm.trans (e ▸ h.pole))
    rw [Kirby.Straightening.firstCoord_join] at this
    simpa [firstCoord, Complex.ext_iff] using this)
  obtain ⟨u, hu⟩ : q ∈ range toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact hP
  exact ⟨u, fun hm => hqs ⟨u, hm, hu⟩, (congrArg ψ hu).trans hjq⟩

/-- The position on the sphere of radius one half of a direction seen from the point
`(0, 0, -1/16, 0)`. -/
def capTime (x : E3) : ℝ :=
  (1 / 16 + √(1 / 256 + (‖x‖ ^ 2 + 1) * (63 / 256))) / (‖x‖ ^ 2 + 1)

/-- Space drawn onto the cap right of `-1/16`, by central projection. -/
def capPoint (x : E3) : E4 :=
  !₂[capTime x * x 0, capTime x * x 1, capTime x - 1 / 16, capTime x * x 2]

/-- The inverse projection. -/
def capCoord (p : E4) : E3 :=
  !₂[p 0 / (p 2 + 1 / 16), p 1 / (p 2 + 1 / 16), p 3 / (p 2 + 1 / 16)]

/-- The point is on the sphere, right of `-1/16`. -/
theorem capPoint_spec (x : E3) :
    0 < capTime x ∧ ‖capPoint x‖ ^ 2 = (1 / 2) ^ 2 ∧ capCoord (capPoint x) = x := by
  have hD : 0 < ‖x‖ ^ 2 + 1 := by positivity
  set r := √(1 / 256 + (‖x‖ ^ 2 + 1) * (63 / 256))
  have hr : r ^ 2 = 1 / 256 + (‖x‖ ^ 2 + 1) * (63 / 256) := Real.sq_sqrt (by positivity)
  have hpos : 0 < capTime x := div_pos (by positivity) hD
  have hDt : (‖x‖ ^ 2 + 1) * capTime x = 1 / 16 + r := mul_div_cancel₀ _ hD.ne'
  have hquad : (‖x‖ ^ 2 + 1) * capTime x ^ 2 - capTime x / 8 - 63 / 256 = 0 := by
    refine (mul_eq_zero.1 (show (‖x‖ ^ 2 + 1) *
      ((‖x‖ ^ 2 + 1) * capTime x ^ 2 - capTime x / 8 - 63 / 256) = 0 from ?_)).resolve_left hD.ne'
    linear_combination ((‖x‖ ^ 2 + 1) * capTime x + r - 1 / 16) * hDt + hr
  refine ⟨hpos, ?_, ?_⟩
  · simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hquad
    simp only [capPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination hquad
  · ext i
    fin_cases i <;> simp [capCoord, capPoint, hpos.ne']

/-- A point of the sphere right of `-1/16` is the point of its direction. -/
theorem capPoint_capCoord {p : E4} (hp : ‖p‖ ^ 2 = (1 / 2) ^ 2) (h2 : -(1 / 16) < p 2) :
    capPoint (capCoord p) = p := by
  have hs : 0 < p 2 + 1 / 16 := by linarith
  have hs0 := hs.ne'
  obtain ⟨ht, hn, -⟩ := capPoint_spec (capCoord p)
  set t := capTime (capCoord p)
  set x := capCoord p
  have hp0 : (p 2 + 1 / 16) * x 0 = p 0 := mul_div_cancel₀ (p 0) hs0
  have hp1 : (p 2 + 1 / 16) * x 1 = p 1 := mul_div_cancel₀ (p 1) hs0
  have hp3 : (p 2 + 1 / 16) * x 2 = p 3 := mul_div_cancel₀ (p 3) hs0
  have h1 : (p 2 + 1 / 16) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + p 2 ^ 2 = 1 / 4 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hp
    rw [← hp0, ← hp1, ← hp3] at hp
    linear_combination hp
  have h3 : t ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (t - 1 / 16) ^ 2 = 1 / 4 := by
    simp only [capPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs,
      sq_abs] at hn
    simp at hn
    linear_combination hn
  have heq : t = p 2 + 1 / 16 := by
    set N := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    have hprod : (t - (p 2 + 1 / 16)) * ((N + 1) * (t + (p 2 + 1 / 16)) - 1 / 8) = 0 := by
      linear_combination h3 - h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right fun h0 => ?_)
    nlinarith [mul_pos ht (mul_pos hs (show 0 < N + 1 by positivity))]
  ext i
  fin_cases i <;> simp [capPoint, ← hp0, ← hp1, ← hp3, x, t] at *
  all_goals simp [heq]

/-- A point of the level right of `-1/16` is on the round sphere. -/
theorem IsColumnLevel.norm_sq_eq_of_right {σ : Fin k → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) {y : Y.carrier}
    (hy : -(1 / 16) ≤ planeAbscissa j y) : ‖j y‖ ^ 2 = (1 / 2) ^ 2 := by
  have hcut : HollowCut.cutFun (rowCentre k) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2)
      (j y) = 0 := by
    have : j y ∈ (columnNode k (rowCentre k)).level := h.isLevelCopy.2.2.1 ▸ mem_range_self y
    exact this
  rw [IsCutData.cutFun_eq_of_forall fun i => pow_le_pow_left₀ (holeRadius_mem k).1.le
    (le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2] at hcut
  · linarith
  · show holeRadius k ≤ (secondCoord (j y)).re - (rowCentre k i).re
    simp only [rowCentre, planeAbscissa] at hy ⊢
    linarith [(holeRadius_mem k).2]

/-- The part right of `-1/32` lies in a parametrised ball right of `-1/16`. -/
theorem exists_rightBall {σ : Fin k → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) :
    ∃ (f : E3 → Y.carrier) (R : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ Injective f ∧
      (∀ x, -(1 / 16) ≤ planeAbscissa j (f x)) ∧
      ∀ y, -(1 / 32) ≤ planeAbscissa j y → ∃ x ∈ closedBall (0 : E3) R, f x = y := by
  have : Nonempty Y.carrier := ⟨ψ SphereThree.northPole⟩
  have hN : (columnNode k (rowCentre k)).IsRegular := isRegular_cut h.cutData
  have hj := h.isLevelCopy
  have hsec : ∀ x, secondCoord (capPoint x) = ⟨capTime x - 1 / 16, capTime x * x 2⟩ := fun x => by
    apply Complex.ext <;> simp [secondCoord, capPoint]
  have hmem : MapsTo capPoint univ (columnNode k (rowCentre k)).level := fun x _ => by
    show HollowCut.cutFun (rowCentre k) (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (1 / 2)
      (capPoint x) = 0
    rw [IsCutData.cutFun_eq_of_forall fun i => pow_le_pow_left₀ (holeRadius_mem k).1.le
      (le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2, (capPoint_spec x).2.1,
      sub_self]
    show holeRadius k ≤ (secondCoord (capPoint x)).re - (rowCentre k i).re
    rw [hsec]
    simp only [rowCentre]
    linarith [(holeRadius_mem k).2, (capPoint_spec x).1]
  have ht : ContDiff ℝ ∞ capTime :=
    (contDiff_const.add ((contDiff_const.add
      (((contDiff_norm_sq ℝ).add contDiff_const).mul contDiff_const)).sqrt
        fun x => by positivity)).div ((contDiff_norm_sq ℝ).add contDiff_const)
      fun x => by positivity
  have hpr : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E3 => x i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcap : ContDiff ℝ ∞ capPoint := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [ht.mul (hpr 0), ht.mul (hpr 1), ht.sub contDiff_const, ht.mul (hpr 2)]
  set f := invFun j ∘ capPoint
  have hjf : ∀ x, j (f x) = capPoint x := fun x => hj.apply_invFun (hmem (mem_univ x))
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    contMDiffOn_univ.1 (hj.contMDiffOn_invFun hN hcap.contMDiff.contMDiffOn hmem)
  have hco : ∀ p : E4, -(1 / 16) < p 2 → ContDiffAt ℝ ∞ capCoord p := fun p hp => by
    have hp' : p 2 + 1 / 16 ≠ 0 := by linarith
    have hq : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun q : E4 => q i) p :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    exact contDiffAt_euclidean.2 fun i => by
      fin_cases i
      exacts [(hq 0).div ((hq 2).add contDiffAt_const) hp',
        (hq 1).div ((hq 2).add contDiffAt_const) hp',
        (hq 3).div ((hq 2).add contDiffAt_const) hp']
  have hinj : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 4) capPoint x) := fun x => by
    have hx : -(1 / 16) < capPoint x 2 := by
      simp [capPoint]
      linarith [(capPoint_spec x).1]
    have hd := fderiv_comp x ((hco _ hx).differentiableAt (by simp))
      (hcap.differentiable (by simp) x)
    rw [show capCoord ∘ capPoint = id from funext fun z => (capPoint_spec z).2.2, fderiv_id] at hd
    rw [mfderiv_eq_fderiv]
    intro u v huv
    exact (DFunLike.congr_fun hd u).trans
      ((congrArg (fderiv ℝ capCoord (capPoint x)) huv).trans (DFunLike.congr_fun hd v).symm)
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hs z)
      (hj.bijective_mfderiv (by simp) ((hs x).mdifferentiableAt (by simp))
        (Eventually.of_forall hjf) (hinj x))
  have habs : ∀ x, planeAbscissa j (f x) = capTime x - 1 / 16 := fun x => by
    rw [planeAbscissa, hjf, hsec]
  set Z : Set Y.carrier := {y | -(1 / 32) ≤ planeAbscissa j y}
  have hZc : IsCompact Z := (isClosed_le continuous_const (show Continuous (planeAbscissa j) from
    (Complex.continuous_re.comp Kirby.Straightening.contDiff_secondCoord.continuous).comp
      hj.1.continuous)).isCompact
  have hcont : ContinuousOn (fun y => capCoord (j y)) Z := fun y hy =>
    ((hco (j y) (lt_of_lt_of_le (by norm_num)
      (show -(1 / 32) ≤ (j y) 2 from hy))).continuousAt.comp
        hj.1.continuous.continuousAt).continuousWithinAt
  obtain ⟨R, hR⟩ := (hZc.image_of_continuousOn hcont).isBounded.subset_closedBall (0 : E3)
  refine ⟨f, R, hl, fun x x' he => ?_, fun x => ?_, fun y hy =>
    ⟨_, hR (mem_image_of_mem _ hy), hj.2.1.injective ?_⟩⟩
  · rw [← (capPoint_spec x).2.2, ← hjf, he, hjf, (capPoint_spec x').2.2]
  · rw [habs]
    linarith [(capPoint_spec x).1]
  · rw [hjf]
    exact capPoint_capCoord (h.norm_sq_eq_of_right (le_trans (by norm_num) hy))
      (lt_of_lt_of_le (by norm_num) (show -(1 / 32) ≤ (j y) 2 from hy))

/-- **The disc theorem on the right.** A diffeomorphism preserving the orientation is made the
identity right of `-1/32` by an isotopy in a connected open set which holds the part right of
`-1/16` and its image. -/
theorem exists_fix_right {σ : Fin k → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) {K : Set Y.carrier}
    (hK : IsClosed K) (hKc : IsPreconnected Kᶜ) (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : Canon.IsOrientationPreserving Y.orientation Y.orientation φ)
    (hKr : ∀ y, -(1 / 16) ≤ planeAbscissa j y → y ∉ K ∧ φ y ∉ K) :
    ∃ r : Y.carrier → Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) Kᶜ r ∧
      ∀ y, -(1 / 32) ≤ planeAbscissa j y → r (φ y) = y := by
  obtain ⟨f, R, hf, hfi, hfr, hfs⟩ := exists_rightBall h
  obtain ⟨o, ho, ho'⟩ := exists_orientation_ball Y.orientation
    ((Module.finBasis ℝ E3).orientation) (hf 0) (φ.contMDiff.mdifferentiableAt (by simp))
    (hφ (f 0))
  obtain ⟨r, hr, hre⟩ := exists_isIsotopicToIdIn_ball hK.isOpen_compl hKc (e := φ ∘ f) (e' := f)
    (fun x => IsLocalDiffeomorphAt.comp _ _ (hf x) (φ.isLocalDiffeomorph _))
    (φ.injective.comp hfi) (by rintro _ ⟨x, rfl⟩; exact (hKr _ (hfr x)).2) hf hfi
    (by rintro _ ⟨x, rfl⟩; exact (hKr _ (hfr x)).1) ho' ho R
  exact ⟨r, hr, fun y hy => by obtain ⟨x, hx, rfl⟩ := hfs y hy; exact hre x hx⟩

/-- Space turned about its third axis. -/
def axisTurn (θ : ℝ) (x : E3) : E3 :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- A turn keeps the norm. -/
theorem norm_axisTurn (θ : ℝ) (x : E3) : ‖axisTurn θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [axisTurn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Turns add. -/
theorem axisTurn_axisTurn (θ θ' : ℝ) (x : E3) :
    axisTurn θ (axisTurn θ' x) = axisTurn (θ + θ') x := by
  ext i
  fin_cases i <;> simp [axisTurn, Real.cos_add, Real.sin_add] <;> ring

/-- The sphere turned about the axis through `O e₃`, for an involutive isometry `O`. -/
def sphereTurn (O : E3 ≃ₗᵢ[ℝ] E3) (θ : ℝ) (v : S2) : S2 :=
  ⟨O (axisTurn θ (O v)), mem_sphere_zero_iff_norm.2 (by
    rw [O.norm_map, norm_axisTurn, O.norm_map, mem_sphere_zero_iff_norm.1 v.2])⟩

/-- A turn is smooth in the angle and the point. -/
theorem contMDiff_sphereTurn (O : E3 ≃ₗᵢ[ℝ] E3) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S2 => sphereTurn O q.1 q.2 := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hturn : ContDiff ℝ ∞ fun q : ℝ × E3 => O (axisTurn q.1 q.2) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hc : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.cos q.1 := Real.contDiff_cos.comp contDiff_fst
    have hs : ContDiff ℝ ∞ fun q : ℝ × E3 => Real.sin q.1 := Real.contDiff_sin.comp contDiff_fst
    refine O.toContinuousLinearEquiv.contDiff.comp (contDiff_euclidean.2 fun i => ?_)
    fin_cases i
    exacts [(hc.mul (hp 0)).sub (hs.mul (hp 1)), (hs.mul (hp 0)).add (hc.mul (hp 1)), hp 2]
  have hv : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ fun q : ℝ × S2 => O q.2 :=
    O.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd)
  exact ContMDiff.codRestrict_sphere
    (hturn.contMDiff.comp (contMDiff_fst.prodMk_space hv)) _

/-- Each turn is smooth. -/
theorem contMDiff_sphereTurn_apply (O : E3 ≃ₗᵢ[ℝ] E3) (θ : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereTurn O θ) := fun v =>
  (contMDiff_sphereTurn O (θ, v)).comp v (f := fun v : S2 => ((θ, v) : ℝ × S2))
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- Turns add. -/
theorem sphereTurn_sphereTurn {O : E3 ≃ₗᵢ[ℝ] E3} (hO : ∀ x, O (O x) = x) (θ θ' : ℝ) (v : S2) :
    sphereTurn O θ (sphereTurn O θ' v) = sphereTurn O (θ + θ') v :=
  Subtype.ext (by simp only [sphereTurn, hO, axisTurn_axisTurn])

/-- The turn by zero is the identity. -/
theorem sphereTurn_zero {O : E3 ≃ₗᵢ[ℝ] E3} (hO : ∀ x, O (O x) = x) (v : S2) :
    sphereTurn O 0 v = v := Subtype.ext (by
  show O (axisTurn 0 (O v)) = v
  rw [show axisTurn 0 (O v) = O v by ext i; fin_cases i <;> simp [axisTurn], hO])

/-- Different small turns carry a point off the axis to different points. -/
theorem injOn_sphereTurn (O : E3 ≃ₗᵢ[ℝ] E3) {v : S2} (hv : ¬((O v) 0 = 0 ∧ (O v) 1 = 0)) :
    InjOn (fun θ => sphereTurn O θ v) (Icc 0 1) := by
  intro θ hθ θ' hθ' e
  have he : axisTurn θ (O v) = axisTurn θ' (O v) := O.injective (congrArg Subtype.val e)
  have e0 : Real.cos θ * (O v) 0 - Real.sin θ * (O v) 1 =
      Real.cos θ' * (O v) 0 - Real.sin θ' * (O v) 1 := by
    simpa [axisTurn] using congrArg (fun x : E3 => x 0) he
  have e1 : Real.sin θ * (O v) 0 + Real.cos θ * (O v) 1 =
      Real.sin θ' * (O v) 0 + Real.cos θ' * (O v) 1 := by
    simpa [axisTurn] using congrArg (fun x : E3 => x 1) he
  have hsum : (Real.cos θ - Real.cos θ') * ((O v) 0 ^ 2 + (O v) 1 ^ 2) = 0 := by
    linear_combination (O v) 0 * e0 + (O v) 1 * e1
  have hπ := Real.two_le_pi
  refine Real.injOn_cos ⟨hθ.1, by linarith [hθ.2]⟩ ⟨hθ'.1, by linarith [hθ'.2]⟩
    (sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_right fun hz => hv ?_))
  constructor <;> nlinarith

/-- A family of turns of the sphere from the identity moves finitely many points off finitely
many. -/
theorem exists_turn_avoid {P B : Set S2} (hP : P.Finite) (hB : B.Finite) :
    ∃ G : ℝ → (S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S2 => G q.1 q.2) ∧ (∀ v, G 0 v = v) ∧
      ∀ v ∈ P, G 1 v ∉ B := by
  set e₃ : E3 := EuclideanSpace.single 2 1
  -- an axis off the points
  let circ : ℝ → S2 := fun t => ⟨!₂[Real.cos t, Real.sin t, 0], mem_sphere_zero_iff_norm.2 (by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])⟩
  have hinf : (circ '' Icc 0 Real.pi).Infinite := (Icc_infinite Real.pi_pos).image fun s hs t ht e =>
    Real.injOn_cos hs ht (by simpa [circ] using congrArg (fun v : S2 => (v : E3) 0) e)
  obtain ⟨a, -, ha⟩ := (hinf.sdiff (hP.union (hP.image fun v => -v))).nonempty
  set O : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((a : E3) - e₃))ᗮ.reflection with hO
  have hOO : ∀ x, O (O x) = x := fun x => Submodule.reflection_reflection _ x
  have hOa : O a = e₃ :=
    Submodule.reflection_sub (by rw [mem_sphere_zero_iff_norm.1 a.2]; simp [e₃])
  clear_value O
  -- few turns are bad
  have hoff : ∀ v ∈ P, ¬((O v) 0 = 0 ∧ (O v) 1 = 0) := fun v hv ⟨z0, z1⟩ => by
    have hn : (O v) 2 ^ 2 = 1 := by
      have := O.norm_map v
      rw [mem_sphere_zero_iff_norm.1 v.2, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [z0, z1] using this
    rcases sq_eq_one_iff.1 hn with h2 | h2
    · refine ha (Or.inl ?_)
      rwa [show a = v from Subtype.ext (O.injective (by
        rw [hOa]; ext i; fin_cases i <;> simp [e₃, z0, z1, h2]))]
    · refine ha (Or.inr ⟨v, hv, Subtype.ext (O.injective ?_)⟩)
      rw [coe_neg_sphere, map_neg, hOa]
      ext i
      fin_cases i <;> simp [e₃, z0, z1, h2]
  have hbad : ({θ ∈ Icc (0 : ℝ) 1 | ∃ v ∈ P, sphereTurn O θ v ∈ B}).Finite := by
    refine ((hP.prod hB).biUnion
      (t := fun q => {θ ∈ Icc (0 : ℝ) 1 | q.1 ∈ P ∧ sphereTurn O θ q.1 = q.2})
      fun q _ => Set.Subsingleton.finite ?_).subset fun θ ⟨hθ, v, hv, hvB⟩ =>
        mem_biUnion (x := (v, sphereTurn O θ v)) ⟨hv, hvB⟩ ⟨hθ, hv, rfl⟩
    rintro θ ⟨hθ, hv, e⟩ θ' ⟨hθ', -, e'⟩
    exact injOn_sphereTurn O (hoff _ hv) hθ hθ' (e.trans e'.symm)
  obtain ⟨θ, hθ, hgood⟩ := ((Icc_infinite zero_lt_one).sdiff hbad).nonempty
  let G : ℝ → (S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) := fun s =>
    { toFun := sphereTurn O (s * θ)
      invFun := sphereTurn O (-(s * θ))
      left_inv := fun v => by rw [sphereTurn_sphereTurn hOO, neg_add_cancel, sphereTurn_zero hOO]
      right_inv := fun v => by rw [sphereTurn_sphereTurn hOO, add_neg_cancel, sphereTurn_zero hOO]
      contMDiff_toFun := contMDiff_sphereTurn_apply O _
      contMDiff_invFun := contMDiff_sphereTurn_apply O _ }
  have hG : ∀ s v, G s v = sphereTurn O (s * θ) v := fun s v => rfl
  clear_value G
  refine ⟨G, ?_, fun v => ?_, fun v hv hvB => ?_⟩
  · simp only [hG]
    exact fun q => (contMDiff_sphereTurn O (q.1 * θ, q.2)).comp q
      (f := fun q : ℝ × S2 => ((q.1 * θ, q.2) : ℝ × S2))
      ((contMDiffAt_fst.mul contMDiffAt_const).prodMk contMDiffAt_snd)
  · rw [hG, zero_mul, sphereTurn_zero hOO]
  · rw [hG, one_mul] at hvB
    exact hgood ⟨hθ, v, hv, hvB⟩

/-- A wall has two points with first coordinate zero at most. -/
theorem finite_leftWall_axis {σ : Fin k → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) (l : Fin k) :
    {y ∈ leftWall k j l | firstCoord (j y) = 0}.Finite := by
  have hg := (rowGap_mem k).1
  have h0 : (0 : ℝ) ∈ rowAngles k := ⟨by linarith, by linarith⟩
  set F := rowFan l
  refine Finite.of_finite_image (f := j) ?_ h.isLevelCopy.2.1.injective.injOn
  refine ((Set.finite_singleton (join 0 (F.centre + F.near 0 • F.ray 0))).insert
    (join 0 (F.centre + F.far 0 • F.ray 0))).subset ?_
  rintro _ ⟨y, ⟨⟨him, hre⟩, hz⟩, rfl⟩
  set s := -(1 / 8) - (secondCoord (j y)).re
  have hw : secondCoord (j y) = F.centre + s • F.ray 0 := by
    apply Complex.ext <;> simp [F, rowFan, Fan.ray, rowCentre, s, him]
  have hcut : columnCut k (rowCentre k) (j y) = 0 := by
    have : j y ∈ (columnNode k (rowCentre k)).level := h.isLevelCopy.2.2.1 ▸ mem_range_self y
    exact this
  have hs := mem_Icc_of_level l h.cutData (i := l) rfl hcut (θ := 0) (s := s)
    (sub_nonneg.2 hre) hw
  obtain ⟨-, hpos, hp⟩ := (rowFan_isValid l).factor_spec 0 h0 s hs
  have hj : j y = join 0 (F.centre + s • F.ray 0) := by
    rw [← hw, ← hz, Kirby.Straightening.join_coords]
  rw [columnCut_eq, hw, hp, hz, norm_zero] at hcut
  rw [hj]
  rcases mul_eq_zero.1 (mul_right_cancel₀ hpos.ne'
    (show (s - F.near 0) * (F.far 0 - s) * F.factor (s, 0) = 0 * F.factor (s, 0) by linarith))
    with h1 | h1
  · exact Or.inr (by rw [mem_singleton_iff, sub_eq_zero.1 h1])
  · exact Or.inl (by rw [← sub_eq_zero.1 h1])

/-- **Turns of the walls.** An isotopy left of `-1/32` which keeps each wall moves finitely many
of their points into space less the circles. -/
theorem exists_rotate_walls {σ : Fin k → ℝ × ℂ → Y.carrier}
    (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) {W : Fin k → S2 × ℝ → Y.carrier}
    (hW : IsSphereFamily W) (hcore : ∀ l, core (W l) = leftWall k j l) {Q : Set Y.carrier}
    (hQ : Q.Finite) (hQW : Q ⊆ ⋃ l, leftWall k j l) :
    ∃ r : Y.carrier → Y.carrier, Canon.IsIsotopicToIdIn (𝓡 3) (leftRegion j (1 / 32)) r ∧
      (∀ l, r '' leftWall k j l = leftWall k j l) ∧
      ∀ y ∈ Q, r y ∈ exteriorImage (roundFramedLink h.circles) ψ := by
  classical
  have hleft : IsOpen (leftRegion j (1 / 32)) := isOpen_lt
    ((Complex.continuous_re.comp Kirby.Straightening.contDiff_secondCoord.continuous).comp
      h.isLevelCopy.1.continuous) continuous_const
  -- one wall
  have hone : ∀ l, ∃ (d : S2 × ℝ → Y.carrier) (g : Y.carrier → Y.carrier),
      range d ⊆ leftRegion j (1 / 32) ∧ range d ⊆ range (W l) ∧ core d = leftWall k j l ∧
      Canon.IsIsotopicToIdIn (𝓡 3) (range d) g ∧ g '' leftWall k j l = leftWall k j l ∧
      ∀ y ∈ Q ∩ leftWall k j l, g y ∈ exteriorImage (roundFramedLink h.circles) ψ := by
    intro l
    obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
      (isCompact_singleton (x := (0 : ℝ)))
      (hleft.preimage (hW.isSphereChart l).isOpenEmbedding.continuous) (by
        rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
        show (secondCoord (j (W l (v, 0)))).re < -(1 / 32)
        have := (hcore l ▸ mem_core (W l) v : W l (v, 0) ∈ leftWall k j l).2
        linarith)
    obtain ⟨δ, hδ, hδw⟩ := nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (hw0 rfl))
    set d := squeezeCollar (δ / 2) (W l)
    have hd : IsSphereChart d := isSphereChart_squeezeCollar (hW.isSphereChart l) (by linarith)
    have hdc : core d = leftWall k j l := (core_squeezeCollar _ _).trans (hcore l)
    have hinj : Injective fun v : S2 => d (v, 0) := fun v v' e =>
      congrArg Prod.fst (hd.injective e)
    obtain ⟨G, hG, hG0, hG1⟩ := exists_turn_avoid
      (hQ.preimage hinj.injOn : ((fun v : S2 => d (v, 0)) ⁻¹' Q).Finite)
      ((finite_leftWall_axis h l).preimage hinj.injOn)
    obtain ⟨g, hg, hge⟩ := hd.exists_isIsotopicToIdIn_family (O := univ) isOpen_univ
      (G := fun q => (G q.1 q.2.1, q.2.2))
      ((hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
      (isCompact_univ.prod (isCompact_singleton (x := (0 : ℝ)))) (subset_univ _)
      (fun s _ => (((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).injective.injOn :))
      (fun s _ x _ => ⟨((((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).contMDiff
          x).mdifferentiableAt (by simp) :),
        (((((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
          x).mfderivToContinuousLinearEquiv (by simp)).injective :)⟩)
    have hgv : ∀ v, g (d (v, 0)) = d (G 1 v, 0) := fun v => by
      simpa [hG0] using hge (v, 0) ⟨mem_univ _, rfl⟩
    refine ⟨d, g, ?_, range_squeezeCollar _ _, hdc, hg, ?_, ?_⟩
    · rintro _ ⟨⟨v, t⟩, rfl⟩
      refine huw (show (v, squeezeHeight (δ / 2) t) ∈ u ×ˢ w from ⟨hu (mem_univ v), hδw ?_⟩)
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      linarith [abs_squeezeHeight_le (ε := δ / 2) (by linarith) t]
    · rw [← hdc]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        rw [hgv]
        exact mem_core d _
      · rintro _ ⟨v, rfl⟩
        exact ⟨_, mem_core d ((G 1).symm v), by rw [hgv, (G 1).apply_symm_apply]⟩
    · rintro y ⟨hyQ, hy⟩
      obtain ⟨v, rfl⟩ := hdc.symm ▸ hy
      rw [hgv]
      refine h.mem_exteriorImage fun hz => hG1 v hyQ ⟨?_, hz⟩
      exact hdc ▸ mem_core d _
  choose d g hd hdW hdc hg hgw hgQ using hone
  have hdisj : ∀ {l l'}, l ≠ l' → ∀ {x}, x ∈ range (d l) → x ∉ range (d l') := fun hne _ hx hx' =>
    disjoint_left.1 (hW.disjoint hne) (hdW _ hx) (hdW _ hx')
  have key : ∀ t : Finset (Fin k), ∃ r, Canon.IsIsotopicToIdIn (𝓡 3) (⋃ l ∈ t, range (d l)) r ∧
      ∀ l ∈ t, ∀ x ∈ leftWall k j l, r x = g l x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, Canon.IsIsotopicToIdIn.id, fun l hl => by simp at hl⟩
    | @insert a t hat ih =>
      obtain ⟨r, hr, hre⟩ := ih
      refine ⟨g a ∘ r, ((hg a).mono ?_).comp (hr.mono ?_), fun l hl x hx => ?_⟩
      · exact subset_biUnion_of_mem (u := fun l => range (d l)) (Finset.mem_insert_self a t)
      · exact biUnion_subset_biUnion_left fun l hl => Finset.mem_insert_of_mem hl
      have hxd : x ∈ range (d l) := by
        rw [← hdc] at hx
        obtain ⟨v, rfl⟩ := hx
        exact mem_range_self _
      rcases Finset.mem_insert.1 hl with rfl | hlt
      · refine congrArg (g l) (hr.apply_of_notMem fun hx' => ?_)
        obtain ⟨l', hl', hx''⟩ := mem_iUnion₂.1 hx'
        exact hdisj (fun e => hat (by rwa [e])) hxd hx''
      · show g a (r x) = g l x
        rw [hre l hlt x hx]
        exact (hg a).apply_of_notMem
          (hdisj (fun e => hat (by rwa [← e])) ((hg l).mapsTo hxd))
  obtain ⟨r, hr, hre⟩ := key Finset.univ
  refine ⟨r, hr.mono (iUnion₂_subset fun l _ => hd l), fun l => ?_, fun y hy => ?_⟩
  · rw [image_congr fun x hx => hre l (Finset.mem_univ l) x hx, hgw]
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (hQW hy)
    rw [hre l (Finset.mem_univ l) y hl]
    exact hgQ l y ⟨hy, hl⟩

end HandleCalculus.Calculus

end
