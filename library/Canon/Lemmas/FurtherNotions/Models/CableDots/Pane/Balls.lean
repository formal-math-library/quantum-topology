/-
Necks in the charts of a pane.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.BallModels
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Sheets
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.InBall

/-!
# Necks in the charts of a pane

A chart of the slice of a pane in which two equations are the model tube and the model discs
becomes, with the height as fourth coordinate, a ball of the shell.  If the field of both sheets
is turned by a whole number of half turns there, chosen to fit the orientation of the ball, the
two diagrams arise by putting the models into one outer diagram.

## Main definitions and results

* `FoamCat.KirbyColour.IsNeckChart`: the charts.
* `FoamCat.KirbyColour.exists_neckInsertions`: the insertions, with the tips of the discs.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Bundle

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice lift sliceDet levelFrames normalVec proj)
open Lasagna.TubeNeck (Space flat flat_apply norm_flat)

/-- The space of the coordinates of a model. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Charts of necks**: in `ψ` the equation `G` is the tube and `G₀` the two discs, with factors of
one sign `σ`, and outside the image of the open ball both agree to first order at their zeros. -/
structure IsNeckChart (j : ℕ) (ψ : R3 → Slice) (G G₀ : Slice → ℝ) (σ : ℝ) : Prop where
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ψ (ball 0 (11 / 10))
  /-- It is injective. -/
  injOn : InjOn ψ (ball 0 (11 / 10))
  /-- It is regular. -/
  bijective : ∀ y ∈ ball (0 : R3) (11 / 10), Bijective (fderiv ℝ ψ y)
  /-- It lies in the middle box of the pane, where the turn has full weight. -/
  mem : ∀ y ∈ ball (0 : R3) (11 / 10), lift (ψ y) ∈ paneBox j (21 / 4) ∧ turnWeight j (ψ y) = 1
  /-- The sign. -/
  sign_ne : σ ≠ 0
  /-- The zeros of the tube. -/
  zero : ∀ y : R3, ‖y‖ ≤ 1 → (G (ψ y) = 0 ↔ tubeModelFn y = 0)
  /-- Its differential there. -/
  fderiv_eq : ∀ y : R3, ‖y‖ ≤ 1 → tubeModelFn y = 0 → ∃ k, 0 < σ * k ∧
    ∀ h, fderiv ℝ G (ψ y) (fderiv ℝ ψ y h) = k * fderiv ℝ tubeModelFn y h
  /-- The zeros of the discs. -/
  zero₀ : ∀ y : R3, ‖y‖ ≤ 1 → (G₀ (ψ y) = 0 ↔ discsModelFn y = 0)
  /-- Their differential there. -/
  fderiv_eq₀ : ∀ y : R3, ‖y‖ ≤ 1 → discsModelFn y = 0 → ∃ k, 0 < σ * k ∧
    ∀ h, fderiv ℝ G₀ (ψ y) (fderiv ℝ ψ y h) = k * fderiv ℝ discsModelFn y h
  /-- Outside the ball the two agree. -/
  agree : ∀ q ∈ paneSheet G ∪ paneSheet G₀, q ∉ ψ '' ball 0 1 →
    G q = G₀ q ∧ fderiv ℝ G q = fderiv ℝ G₀ q

/-! ### Determinants and signs -/

theorem eq_sum_single (h : R3) : h = h 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    h 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    h 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- The determinant of the images of the basis. -/
def chartDet (A : R3 →L[ℝ] Slice) : ℝ :=
  sliceDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
    (A (EuclideanSpace.single 2 1))

theorem sliceDet_chart (A : R3 →L[ℝ] Slice) (a b c : R3) :
    sliceDet (A a) (A b) (A c) =
      chartDet A * Lasagna.TubeNeck.triple (flat a) (flat b) (flat c) := by
  conv_lhs => rw [eq_sum_single a, eq_sum_single b, eq_sum_single c]
  simp only [map_add, map_smul, chartDet, Lasagna.TubeNeck.triple,
    Lasagna.LevelSheet.sliceDet_apply, flat_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem chartDet_ne_zero {A : R3 →L[ℝ] Slice} (hA : Bijective A) : chartDet A ≠ 0 := by
  intro h0
  obtain ⟨e0, he0⟩ := hA.2 (1, 0)
  obtain ⟨e1, he1⟩ := hA.2 (Complex.I, 0)
  obtain ⟨e2, he2⟩ := hA.2 (0, 1)
  have h := sliceDet_chart A e0 e1 e2
  rw [he0, he1, he2, h0, zero_mul] at h
  simp [Lasagna.LevelSheet.sliceDet_apply] at h

theorem continuous_chartDet : Continuous chartDet := by
  unfold chartDet
  simp only [Lasagna.LevelSheet.sliceDet_apply]
  fun_prop

/-- The half turn of the last coordinate. -/
def flipLast : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipLast_apply (y : R3) :
    flipLast y 0 = y 0 ∧ flipLast y 1 = y 1 ∧ flipLast y 2 = -y 2 := by
  simp [flipLast, LinearIsometryEquiv.piLpCongrRight]

theorem flipLast_flipLast (y : R3) : flipLast (flipLast y) = y := by
  ext i; fin_cases i <;> simp [flipLast, LinearIsometryEquiv.piLpCongrRight]

theorem tubeModelFn_flipLast : tubeModelFn ∘ flipLast = tubeModelFn := funext fun y => by
  simp [tubeModelFn, flipLast_apply]

theorem discsModelFn_flipLast : discsModelFn ∘ flipLast = discsModelFn := funext fun y => by
  simp [discsModelFn, flipLast_apply]

variable {j : ℕ} {ψ : R3 → Slice} {G G₀ : Slice → ℝ} {σ : ℝ}

theorem IsNeckChart.hasFDerivAt (hψ : IsNeckChart j ψ G G₀ σ) {y : R3}
    (hy : y ∈ ball (0 : R3) (11 / 10)) : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
  ((hψ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

theorem fderiv_comp_flipLast {F : R3 → ℝ} (hF : F ∘ flipLast = F) (y h : R3) :
    fderiv ℝ F y h = fderiv ℝ F (flipLast y) (flipLast h) := by
  conv_lhs => rw [← hF]
  rw [show F ∘ flipLast = F ∘ flipLast.toContinuousLinearEquiv from rfl,
    ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- A chart with the last coordinate turned is a chart. -/
theorem IsNeckChart.flip (hψ : IsNeckChart j ψ G G₀ σ) :
    IsNeckChart j (ψ ∘ flipLast) G G₀ σ := by
  have hmem : ∀ {y : R3}, y ∈ ball (0 : R3) (11 / 10) → flipLast y ∈ ball (0 : R3) (11 / 10) :=
    fun {y} hy => by simpa using hy
  have hd : ∀ y ∈ ball (0 : R3) (11 / 10), ∀ h,
      fderiv ℝ (ψ ∘ flipLast) y h = fderiv ℝ ψ (flipLast y) (flipLast h) := fun y hy h => by
    rw [((hψ.hasFDerivAt (hmem hy)).comp y
      flipLast.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    rfl
  have hin : ∀ {y : R3}, ‖y‖ ≤ 1 → y ∈ ball (0 : R3) (11 / 10) := fun {y} hy => by
    rw [mem_ball_zero_iff]; linarith
  refine ⟨hψ.contDiffOn.comp flipLast.toContinuousLinearEquiv.contDiff.contDiffOn fun y => hmem,
    fun y hy z hz e => flipLast.injective (hψ.injOn (hmem hy) (hmem hz) e), fun y hy => ?_,
    fun y hy => hψ.mem _ (hmem hy), hψ.sign_ne, fun y hy => ?_, fun y hy h0 => ?_, fun y hy => ?_,
    fun y hy h0 => ?_, fun q hq hq' => hψ.agree q hq fun ⟨y, hy, e⟩ => hq' ⟨flipLast y,
      by simpa using hy, by simp [flipLast_flipLast, e]⟩⟩
  · rw [show (fderiv ℝ (ψ ∘ flipLast) y : R3 → Slice) = fderiv ℝ ψ (flipLast y) ∘ flipLast from
      funext (hd y hy)]
    exact (hψ.bijective _ (hmem hy)).comp flipLast.bijective
  · rw [comp_apply, hψ.zero _ (by simpa using hy), ← congrFun tubeModelFn_flipLast y, comp_apply]
  · obtain ⟨k, hk, he⟩ := hψ.fderiv_eq (flipLast y) (by simpa using hy)
      (by rw [← comp_apply (f := tubeModelFn), tubeModelFn_flipLast]; exact h0)
    exact ⟨k, hk, fun h => by
      rw [hd y (hin hy), comp_apply, he, ← fderiv_comp_flipLast tubeModelFn_flipLast]⟩
  · rw [comp_apply, hψ.zero₀ _ (by simpa using hy), ← congrFun discsModelFn_flipLast y,
      comp_apply]
  · obtain ⟨k, hk, he⟩ := hψ.fderiv_eq₀ (flipLast y) (by simpa using hy)
      (by rw [← comp_apply (f := discsModelFn), discsModelFn_flipLast]; exact h0)
    exact ⟨k, hk, fun h => by
      rw [hd y (hin hy), comp_apply, he, ← fderiv_comp_flipLast discsModelFn_flipLast]⟩

/-- **The chart, or the turned one, fits the sign.** -/
theorem IsNeckChart.exists_positive (hψ : IsNeckChart j ψ G G₀ σ) :
    ∃ φ : R3 → Slice, IsNeckChart j φ G G₀ σ ∧ (φ = ψ ∨ φ = ψ ∘ flipLast) ∧
      ∀ y ∈ ball (0 : R3) (11 / 10), 0 < σ * chartDet (fderiv ℝ φ y) := by
  have hcon : ∀ {φ : R3 → Slice}, IsNeckChart j φ G G₀ σ →
      0 < σ * chartDet (fderiv ℝ φ 0) →
      ∀ y ∈ ball (0 : R3) (11 / 10), 0 < σ * chartDet (fderiv ℝ φ y) := by
    intro φ hφ h0 y hy
    by_contra hneg
    obtain ⟨z, hz, e⟩ := (convex_ball (0 : R3) (11 / 10)).isPreconnected.intermediate_value hy
      (mem_ball_self (by norm_num))
      (continuousOn_const.mul (continuous_chartDet.comp_continuousOn
        (hφ.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))))
      ⟨not_lt.1 hneg, h0.le⟩
    exact mul_ne_zero hφ.sign_ne (chartDet_ne_zero (hφ.bijective z hz)) e
  have h00 : (0 : R3) ∈ ball (0 : R3) (11 / 10) := mem_ball_self (by norm_num)
  rcases (mul_ne_zero hψ.sign_ne (chartDet_ne_zero (hψ.bijective 0 h00))).lt_or_gt with hn | hp
  · refine ⟨_, hψ.flip, .inr rfl, hcon hψ.flip ?_⟩
    have hd : ∀ h, fderiv ℝ (ψ ∘ flipLast) 0 h = fderiv ℝ ψ 0 (flipLast h) := fun h => by
      rw [show ψ ∘ flipLast = ψ ∘ flipLast.toContinuousLinearEquiv from rfl,
        ContinuousLinearEquiv.comp_right_fderiv]
      simp
    have e : chartDet (fderiv ℝ (ψ ∘ flipLast) 0) = -chartDet (fderiv ℝ ψ 0) := by
      rw [chartDet, hd, hd, hd, sliceDet_chart]
      simp [Lasagna.TubeNeck.triple, flat_apply, flipLast_apply]
    rw [e, mul_neg]
    exact neg_pos.2 hn
  · exact ⟨ψ, hψ, .inl rfl, hcon hψ hp⟩

/-! ### The ball -/

/-- The coordinates of a point of four-space in a chart: the height scaled by `η`. -/
def neckCoord (ψ : R3 → Slice) (η : ℝ) (x : Space) : ℂ × ℂ :=
  lift (ψ (frontCoords x)) + (η * x 3 / Lasagna.FoldModel.fieldLength) • normalVec

theorem neckCoord_flat (ψ : R3 → Slice) (η : ℝ) (y : R3) :
    neckCoord ψ η (flat y) = lift (ψ y) := by
  simp [neckCoord, frontCoords_flat, flat_apply]

theorem neckCoord_fst (ψ : R3 → Slice) (η : ℝ) (x : Space) :
    (neckCoord ψ η x).1 = (ψ (frontCoords x)).1 ∧
      (neckCoord ψ η x).2.re = (ψ (frontCoords x)).2 := by
  simp [neckCoord, Lasagna.LevelSheet.lift_apply, normalVec]

/-- The domain of the ball. -/
def neckDomain : Set Space := frontCoords ⁻¹' ball 0 (11 / 10)

theorem hasFDerivAt_neckCoord (hψ : IsNeckChart j ψ G G₀ σ) (η : ℝ) {x : Space}
    (hx : x ∈ neckDomain) :
    HasFDerivAt (neckCoord ψ η)
      (lift.comp ((fderiv ℝ ψ (frontCoords x)).comp frontCoords) +
        (((η / Lasagna.FoldModel.fieldLength) •
          (EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ)).smulRight normalVec)) x := by
  have h3 : HasFDerivAt (fun z : Space => η * z 3 / Lasagna.FoldModel.fieldLength)
      ((η / Lasagna.FoldModel.fieldLength) •
        (EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul
      (η / Lasagna.FoldModel.fieldLength)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp; ring)
  exact (lift.hasFDerivAt.comp x
    ((hψ.hasFDerivAt hx).comp x frontCoords.hasFDerivAt)).add (h3.smul_const normalVec)

/-- **The differential of the coordinates.** -/
theorem fderiv_neckCoord (hψ : IsNeckChart j ψ G G₀ σ) (η : ℝ) {x : Space}
    (hx : x ∈ neckDomain) (h : Space) :
    fderiv ℝ (neckCoord ψ η) x h = lift (fderiv ℝ ψ (frontCoords x) (frontCoords h)) +
      (η * h 3 / Lasagna.FoldModel.fieldLength) • normalVec := by
  rw [(hasFDerivAt_neckCoord hψ η hx).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  congr 2
  simp
  ring

theorem eq_zero_of_lift_add_normalVec {a : Slice} {t : ℝ} (h : lift a + t • normalVec = 0) :
    a = 0 ∧ t = 0 := by
  have h2 := congrArg Prod.snd h
  refine ⟨Prod.ext (by simpa [Lasagna.LevelSheet.lift_apply, normalVec] using congrArg Prod.fst h)
    ?_, ?_⟩
  · simpa [Lasagna.LevelSheet.lift_apply, normalVec] using congrArg Complex.re h2
  · simpa [Lasagna.LevelSheet.lift_apply, normalVec] using congrArg Complex.im h2

theorem injOn_neckCoord (hψ : IsNeckChart j ψ G G₀ σ) {η : ℝ} (hη : η ≠ 0) :
    InjOn (neckCoord ψ η) neckDomain := fun x hx z hz e => by
  have h1 := hψ.injOn hx hz (Prod.ext ((neckCoord_fst ψ η x).1.symm.trans
    ((congrArg Prod.fst e).trans (neckCoord_fst ψ η z).1))
    ((neckCoord_fst ψ η x).2.symm.trans
      ((congrArg (fun p : ℂ × ℂ => p.2.re) e).trans (neckCoord_fst ψ η z).2)))
  have h2 := congrArg (fun p : ℂ × ℂ => p.2.im) e
  simp [neckCoord, Lasagna.LevelSheet.lift_apply, normalVec] at h2
  have h3 : x 3 = z 3 := by
    have := Lasagna.FoldModel.fieldLength_pos.ne'
    field_simp at h2
    exact h2
  ext i
  fin_cases i
  · simpa [frontCoords_apply] using congrArg (fun v : R3 => v 0) h1
  · simpa [frontCoords_apply] using congrArg (fun v : R3 => v 1) h1
  · simpa [frontCoords_apply] using congrArg (fun v : R3 => v 2) h1
  · exact h3

theorem mem_radialDomain_of_mem_paneBox {p : ℂ × ℂ} {h : ℝ} (hp : p ∈ paneBox j h) :
    p ∈ Lasagna.radialDomain :=
  ⟨fun e => by have := hp.1.1; rw [e, norm_zero] at this; linarith,
    lt_trans hp.1.2 (by norm_num)⟩

theorem neckCoord_mem (hψ : IsNeckChart j ψ G G₀ σ) (η : ℝ) {x : Space} (hx : x ∈ neckDomain) :
    neckCoord ψ η x ∈ paneBox j (21 / 4) := by
  obtain ⟨h1, h2⟩ := neckCoord_fst ψ η x
  have h : lift (ψ (frontCoords x)) ∈ paneBox j (21 / 4) := (hψ.mem _ hx).1
  simpa [paneBox, h1, h2, Lasagna.LevelSheet.lift_apply] using h

theorem closedBall_subset_neckDomain : closedBall (0 : Space) 1 ⊆ neckDomain := fun x hx =>
  mem_ball_zero_iff.2 ((norm_frontCoords_le x).trans_lt
    ((mem_closedBall_zero_iff.1 hx).trans_lt (by norm_num)))

theorem isOpen_neckDomain : IsOpen neckDomain := isOpen_ball.preimage frontCoords.continuous

/-- The half turn of the height. -/
def flipHeight : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipHeight_apply (x : Space) : flipHeight x = !₂[x 0, x 1, x 2, -x 3] := by
  ext i; fin_cases i <;> simp [flipHeight, LinearIsometryEquiv.piLpCongrRight]

theorem det_flipHeight :
    LinearMap.det (flipHeight.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, flipHeight_apply, Fin.succAbove]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L) (i : Fin n)

theorem contDiffAt_neckMap (hψ : IsNeckChart j ψ G G₀ σ) (η : ℝ) {x : Space}
    (hx : x ∈ neckDomain) : ContDiffAt ℝ ∞ (paneMap T i ∘ neckCoord ψ η) x :=
  (contDiffAt_paneMap (mem_radialDomain_of_mem_paneBox (neckCoord_mem hψ η hx))).comp x
    ((lift.contDiff.contDiffAt.comp x ((hψ.contDiffOn.contDiffAt
        (isOpen_ball.mem_nhds hx)).comp x frontCoords.contDiff.contDiffAt)).add
      (((contDiffAt_const.mul (EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ).contDiff.contDiffAt)
        |>.div_const _).smul contDiffAt_const))

theorem fderiv_neckMap (hψ : IsNeckChart j ψ G G₀ σ) (η : ℝ) {x : Space} (hx : x ∈ neckDomain)
    (h : Space) : fderiv ℝ (paneMap T i ∘ neckCoord ψ η) x h =
      fderiv ℝ (paneMap T i) (neckCoord ψ η x) (fderiv ℝ (neckCoord ψ η) x h) := by
  rw [fderiv_comp x ((contDiffAt_paneMap (mem_radialDomain_of_mem_paneBox
    (neckCoord_mem hψ η hx))).differentiableAt (by simp))
    (hasFDerivAt_neckCoord hψ η hx).differentiableAt]
  rfl

theorem det_fderiv_neckMap_ne_zero (hψ : IsNeckChart j ψ G G₀ σ) {η : ℝ} (hη : η ≠ 0)
    {x : Space} (hx : x ∈ neckDomain) :
    (fderiv ℝ (paneMap T i ∘ neckCoord ψ η) x).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  have hv' : fderiv ℝ (neckCoord ψ η) x v = 0 :=
    (bijective_fderiv_paneMap (mem_radialDomain_of_mem_paneBox (neckCoord_mem hψ η hx))).1
      ((fderiv_neckMap T i hψ η hx v).symm.trans ((LinearMap.mem_ker.1 hv).trans (map_zero _).symm))
  rw [fderiv_neckCoord hψ η hx] at hv'
  obtain ⟨h1, h2⟩ := eq_zero_of_lift_add_normalVec hv'
  have h3 := (hψ.bijective _ hx).1 (h1.trans (map_zero _).symm)
  have h4 : v 3 = 0 := by
    have := Lasagna.FoldModel.fieldLength_pos.ne'
    field_simp at h2
    simpa [hη] using h2
  exact hv0 (by rw [← flat_frontCoords h4, h3, map_zero])

/-- **The ball of a neck**: with the height up or down it is positive. -/
theorem exists_neckBall (hψ : IsNeckChart j ψ G G₀ σ) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∃ b : Lasagna.Ball (Manifold.Orientation.euclidean 4),
      b.toFun = paneMap T i ∘ neckCoord ψ η := by
  have hcd : ∀ η, ContDiffOn ℝ ∞ (paneMap T i ∘ neckCoord ψ η) neckDomain :=
    fun η x hx => (contDiffAt_neckMap T i hψ η hx).contDiffWithinAt
  have h0U : (0 : Space) ∈ neckDomain := closedBall_subset_neckDomain (by simp)
  have hball : ∀ η : ℝ, η ≠ 0 → 0 < (fderiv ℝ (paneMap T i ∘ neckCoord ψ η) 0).det →
      ∃ b : Lasagna.Ball (Manifold.Orientation.euclidean 4),
        b.toFun = paneMap T i ∘ neckCoord ψ η := by
    intro η hη h0
    refine ⟨⟨_, neckDomain, isOpen_neckDomain, closedBall_subset_neckDomain,
      fun x hx => (contMDiffAt_iff_contDiffAt.2
        (contDiffAt_neckMap T i hψ η hx)).contMDiffWithinAt,
      fun x hx z hz e => injOn_neckCoord hψ hη hx hz (injOn_paneMap
        (mem_radialDomain_of_mem_paneBox (neckCoord_mem hψ η hx))
        (mem_radialDomain_of_mem_paneBox (neckCoord_mem hψ η hz)) e),
      fun x hx => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩, rfl⟩
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    by_contra hneg
    obtain ⟨z, hz, e⟩ :=
      ((convex_ball (0 : R3) (11 / 10)).linear_preimage
        frontCoords.toLinearMap).isPreconnected.intermediate_value (show x ∈ neckDomain from hx) h0U
        (ContinuousLinearMap.continuous_det.comp_continuousOn
          ((hcd η).continuousOn_fderiv_of_isOpen isOpen_neckDomain (by simp)))
        ⟨not_lt.1 hneg, h0.le⟩
    exact det_fderiv_neckMap_ne_zero T i hψ hη hz e
  rcases (det_fderiv_neckMap_ne_zero T i hψ one_ne_zero h0U).lt_or_gt with hn | hp
  swap
  · exact ⟨1, .inl rfl, hball 1 one_ne_zero hp⟩
  refine ⟨-1, .inr rfl, hball (-1) (by norm_num) ?_⟩
  have e : paneMap T i ∘ neckCoord ψ (-1) = (paneMap T i ∘ neckCoord ψ 1) ∘ flipHeight :=
    funext fun x => by
      have hf : frontCoords (flipHeight x) = frontCoords x := by
        ext i; fin_cases i <;> simp [frontCoords_apply, flipHeight_apply]
      simp only [comp_apply, neckCoord, hf]
      congr 3
      simp [flipHeight_apply]
  rw [e, show (paneMap T i ∘ neckCoord ψ 1) ∘ flipHeight =
    (paneMap T i ∘ neckCoord ψ 1) ∘ flipHeight.toContinuousLinearEquiv from rfl,
    ContinuousLinearEquiv.comp_right_fderiv]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hz : flipHeight.toContinuousLinearEquiv (0 : Space) = 0 := map_zero _
  rw [hz]
  exact mul_pos_of_neg_of_neg hn (det_flipHeight.le.trans_lt (by norm_num))

/-! ### The insertions -/

variable {T i}

/-- **The insertions of the models.** -/
theorem exists_neckInsertions (hψ : IsNeckChart j ψ G G₀ σ) :
    ∃ θ : ℝ, (θ = 0 ∨ θ = 1) ∧ ∀ {K K' : Lasagna.SphereLink}
      (D D₀ : Lasagna.Diagram (fun _ : Unit => K) K') {r : ℝ}
      (S : Lasagna.Shape n), r ∈ Ioc (0 : ℝ) (1 / 4) →
      (∀ q ∈ closedBall (0 : Space) 1, (D.ball ()).toFun q = r • q) →
      (∀ q ∈ closedBall (0 : Space) 1, (D₀.ball ()).toFun q = r • q) →
      HasPane T i D.surface S G (turnedField j θ G) →
      HasPane T i D₀.surface S G₀ (turnedField j θ G₀) →
      Disjoint (Lasagna.Shape.carrier T.toSphere S) (paneMap T i '' paneBox j (21 / 4)) →
      ∃ (W M : Lasagna.Diagram (fun e : Empty => (e.elim : Lasagna.SphereLink))
          Lasagna.FoldModel.neckLink)
        (O : Lasagna.Diagram (fun o : Option Unit => o.elim Lasagna.FoldModel.neckLink
          fun _ => K) K'),
        Lasagna.TubeNeck.IsTubeModel W ∧ Lasagna.TubeNeck.IsDiscsModel M ∧
        Lasagna.IsInsertion W O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D.ball)
          D.surface ∧
        Lasagna.IsInsertion M O.ball O.surface (Sum.elim (fun e : Empty => e.elim) D₀.ball)
          D₀.surface ∧
        ∀ s, (O.ball none).toFun (Lasagna.TubeNeck.tipPoint s) =
          paneMap T i (lift (ψ !₂[Lasagna.TubeNeck.sideSign s * (3 / 10), 0, 0])) := by
  obtain ⟨φ, hφ, hφψ, hpos⟩ := hψ.exists_positive
  obtain ⟨η, hη, b, hb⟩ := exists_neckBall T i hφ
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  refine ⟨if η = 1 then 0 else 1, by split_ifs <;> simp, ?_⟩
  intro K K' D D₀ r S hr hbD hbD₀ hD hD₀ hdisj
  set θ : ℝ := if η = 1 then 0 else 1 with hθ
  have hcos : Real.cos (θ * Real.pi) = η ∧ Real.sin (θ * Real.pi) = 0 := by
    rcases hη with rfl | rfl
    · simp [hθ]
    · norm_num [hθ]
  have hbim : b.image ⊆ paneMap T i '' paneBox j (21 / 4) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hb]
    exact mem_image_of_mem _ (neckCoord_mem hφ η (closedBall_subset_neckDomain hx))
  have hbnorm : ∀ x ∈ b.image, ‖x‖ ∈ Ioo (1 / 4 : ℝ) 1 := fun x hx => by
    obtain ⟨p, ⟨⟨h1, h2⟩, -, -⟩, rfl⟩ := hbim hx
    rw [norm_paneMap (h2.le.trans (by norm_num))]
    constructor <;> linarith
  have hbout : ∀ u, Disjoint (D.ball u).image b.image := fun u => disjoint_left.2
    fun x ⟨p, hp, e⟩ hxb => by
      have h := (hbnorm x hxb).1
      rw [← e, show (D.ball u).toFun p = r • p from hbD p hp, norm_smul,
        Real.norm_of_nonneg hr.1.le] at h
      nlinarith [mem_closedBall_zero_iff.1 hp, hr.2, norm_nonneg p]
  have hin : ∀ {y : R3}, ‖y‖ ≤ 1 → flat y ∈ closedBall (0 : Space) 1 ∧
      y ∈ ball (0 : R3) (11 / 10) := fun {y} hy =>
    ⟨by rwa [mem_closedBall_zero_iff, norm_flat], by rw [mem_ball_zero_iff]; linarith⟩
  have hbflat : ∀ y : R3, b.toFun (flat y) = paneMap T i (lift (φ y)) := fun y => by
    rw [hb, comp_apply, neckCoord_flat]
  -- the differential of the ball at a point of the models
  have hdb : ∀ y : R3, ‖y‖ ≤ 1 → ∀ h : Space,
      tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨flat y, h⟩ : TangentBundle (𝓡 4) Space) =
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i) ⟨lift (φ y),
          lift (fderiv ℝ φ y (frontCoords h)) +
            (η * h 3 / Lasagna.FoldModel.fieldLength) • normalVec⟩ := fun y hy h => by
    have hx := closedBall_subset_neckDomain (hin hy).1
    rw [Lasagna.tangentMap_euclidean_apply]
    refine (tangentMap_eq_of_fderiv _ _ _ (hbflat y).symm ?_).symm
    rw [hb, fderiv_neckMap T i hφ η hx h, neckCoord_flat, fderiv_neckCoord hφ η hx,
      frontCoords_flat]
  -- points of a sheet in the ball
  have hzero : ∀ {H : Slice → ℝ} {F : R3 → ℝ}, (∀ y : R3, ‖y‖ ≤ 1 → (H (φ y) = 0 ↔ F y = 0)) →
      ∀ q ∈ paneSheet H, paneMap T i (lift q) ∈ b.image →
        ∃ y : R3, ‖y‖ ≤ 1 ∧ F y = 0 ∧ φ y = q := by
    intro H F hz q hq hqb
    obtain ⟨x, hx, e⟩ := hqb
    rw [hb] at e
    have e' := injOn_paneMap (mem_radialDomain_of_mem_paneBox
      (neckCoord_mem hφ η (closedBall_subset_neckDomain hx))) (lift_mem_radialDomain hq.2) e
    have h1 : φ (frontCoords x) = q := Prod.ext
      ((neckCoord_fst φ η x).1.symm.trans (congrArg Prod.fst e'))
      ((neckCoord_fst φ η x).2.symm.trans ((congrArg (fun p : ℂ × ℂ => p.2.re) e').trans
        (Complex.ofReal_re q.2)))
    have hn := (norm_frontCoords_le x).trans (mem_closedBall_zero_iff.1 hx)
    exact ⟨_, hn, (hz _ hn).1 (h1 ▸ hq.1), h1⟩
  have hsheet : ∀ {H : Slice → ℝ} {F : R3 → ℝ}, (∀ y : R3, ‖y‖ ≤ 1 → (H (φ y) = 0 ↔ F y = 0)) →
      ∀ y : R3, ‖y‖ ≤ 1 → F y = 0 → φ y ∈ paneSheet H := fun hz y hy h0 =>
    ⟨(hz y hy).2 h0, paneWindow_nonneg_iff.2 (Ioo_subset_Icc_self (hφ.mem y (hin hy).2).1.1)⟩
  have hbmem : ∀ y : R3, ‖y‖ ≤ 1 → paneMap T i (lift (φ y)) ∈ b.image := fun y hy =>
    ⟨flat y, (hin hy).1, hbflat y⟩
  have hoff : ∀ {x : Space}, x ∈ b.image → x ∉ Lasagna.Shape.carrier T.toSphere S := fun hx hS =>
    disjoint_left.1 hdisj hS (hbim hx)
  -- the three sets in the ball
  have key : ∀ {E : Lasagna.Diagram (fun _ : Unit => K) K'} {H : Slice → ℝ} {F : R3 → ℝ},
      HasPane T i E.surface S H (turnedField j θ H) →
      (∀ y : R3, ‖y‖ ≤ 1 → (H (φ y) = 0 ↔ F y = 0)) →
      (∀ y : R3, ‖y‖ ≤ 1 → F y = 0 → ∃ k, 0 < σ * k ∧
        ∀ h, fderiv ℝ H (φ y) (fderiv ℝ φ y h) = k * fderiv ℝ F y h) →
      E.surface.carrier ∩ b.image = b.toFun '' (flat '' {y | ‖y‖ ≤ 1 ∧ F y = 0}) ∧
      {q | q ∈ E.surface.frames ∧ q.1.proj ∈ b.image} =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
          modelBases F ∧
      {v | v ∈ E.surface.normal ∧ v.proj ∈ b.image} = tangentMap (𝓡 4) (𝓡 4) b.toFun ''
        Lasagna.TubeNeck.neckNormal (flat '' {y | ‖y‖ ≤ 1 ∧ F y = 0}) := by
    intro E H F hE hz hdF
    refine ⟨?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨hx, hxb⟩
        rcases hE.carrier_eq.subset hx with hx | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · exact absurd hx (hoff hxb)
        obtain ⟨y, hy, h0, rfl⟩ := hzero hz q hq hxb
        exact ⟨flat y, mem_image_of_mem _ ⟨hy, h0⟩, hbflat y⟩
      · rintro ⟨_, ⟨y, ⟨hy, h0⟩, rfl⟩, rfl⟩
        rw [hbflat]
        exact ⟨hE.carrier_eq.superset (.inr ⟨_, mem_image_of_mem _ (hsheet hz y hy h0), rfl⟩),
          hbmem y hy⟩
    · have hvec : ∀ y : R3, ‖y‖ ≤ 1 → ∀ u : R3,
          tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨flat y, flat u⟩ : TangentBundle (𝓡 4) Space) =
            tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i)
              (Lasagna.LevelSheet.liftVec (φ y) (fderiv ℝ φ y u)) := fun y hy u => by
        rw [hdb y hy, frontCoords_flat]
        simp [flat_apply, Lasagna.LevelSheet.liftVec]
      ext q
      constructor
      · rintro ⟨hq, hqb⟩
        rcases hE.frames_eq.subset hq with hq | ⟨_, ⟨w, u', v', hw, -, hu, hv, ho, rfl⟩, rfl⟩
        · obtain ⟨a, p, v, hm, t, _, _, _, _, -, rfl⟩ := hq
          exact absurd ⟨a, p, v, hm, t, rfl⟩ (hoff hqb)
        obtain ⟨y, hy, h0, rfl⟩ := hzero hz w hw hqb
        obtain ⟨u, rfl⟩ := (hφ.bijective y (hin hy).2).2 u'
        obtain ⟨v, rfl⟩ := (hφ.bijective y (hin hy).2).2 v'
        obtain ⟨k, hk, hd⟩ := hdF y hy h0
        have hk0 : k ≠ 0 := fun e => by simp [e] at hk
        rw [hd] at hu hv
        refine ⟨_, ⟨y, u, v, hy, h0, (mul_eq_zero.1 hu).resolve_left hk0,
          (mul_eq_zero.1 hv).resolve_left hk0, fun n hn => ?_, rfl⟩,
          Prod.ext (hvec y hy u) (hvec y hy v)⟩
        have h := ho (fderiv ℝ φ y (k • n)) (by
          rw [hd, map_smul, smul_eq_mul, ← mul_assoc]
          exact mul_pos (mul_self_pos.2 hk0) hn)
        rw [sliceDet_chart, map_smul] at h
        simp only [Lasagna.TubeNeck.triple, PiLp.smul_apply, smul_eq_mul] at h ⊢
        have hc := hpos y (hin hy).2
        set c := chartDet (fderiv ℝ φ y) with hcdef
        have hck : 0 < c * k := pos_of_mul_pos_right
          (show 0 < σ ^ 2 * (c * k) by nlinarith [mul_pos hk hc]) (sq_nonneg σ)
        set t := (flat n 0 * (flat u 1 * flat v 2 - flat u 2 * flat v 1) +
          flat n 1 * (flat u 2 * flat v 0 - flat u 0 * flat v 2) +
          flat n 2 * (flat u 0 * flat v 1 - flat u 1 * flat v 0))
        refine pos_of_mul_pos_right (show 0 < c * k * t by linear_combination h) hck.le
      · rintro ⟨_, ⟨y, u, v, hy, h0, hu, hv, ho, rfl⟩, rfl⟩
        obtain ⟨k, hk, hd⟩ := hdF y hy h0
        have hm := hsheet hz y hy h0
        rw [Prod.map_apply, hvec y hy u, hvec y hy v]
        refine ⟨hE.frames_eq.superset (.inr ⟨_, ⟨φ y, _, _, hm, hm.1, by rw [hd, hu, mul_zero],
          by rw [hd, hv, mul_zero], fun n' hn' => ?_, rfl⟩, rfl⟩), hbmem y hy⟩
        obtain ⟨n, rfl⟩ := (hφ.bijective y (hin hy).2).2 n'
        rw [hd] at hn'
        rw [sliceDet_chart]
        have h := ho (k • n) (by rwa [map_smul, smul_eq_mul])
        rw [map_smul] at h
        simp only [Lasagna.TubeNeck.triple, PiLp.smul_apply, smul_eq_mul] at h ⊢
        have hc := hpos y (hin hy).2
        set c := chartDet (fderiv ℝ φ y) with hcdef
        have hck : 0 < c * k := pos_of_mul_pos_right
          (show 0 < σ ^ 2 * (c * k) by nlinarith [mul_pos hk hc]) (sq_nonneg σ)
        set t := (flat n 0 * (flat u 1 * flat v 2 - flat u 2 * flat v 1) +
          flat n 1 * (flat u 2 * flat v 0 - flat u 0 * flat v 2) +
          flat n 2 * (flat u 0 * flat v 1 - flat u 1 * flat v 0)) with ht
        refine pos_of_mul_pos_right (show 0 < k ^ 2 * (c * t) from ?_) (sq_nonneg k)
        have h' : 0 < k * t := by linear_combination h
        linear_combination mul_pos hck h'
    · have hvec : ∀ y : R3, ‖y‖ ≤ 1 →
          tangentMap (𝓡 4) (𝓡 4) b.toFun (⟨flat y, Lasagna.FoldModel.fieldLength •
              EuclideanSpace.single (3 : Fin 4) (1 : ℝ)⟩ : TangentBundle (𝓡 4) Space) =
            tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (paneMap T i)
              ⟨lift (φ y), turnedField j θ H (φ y)⟩ := fun y hy => by
        rw [hdb y hy]
        congr 2
        rw [turnedField, (hφ.mem y (hin hy).2).2, mul_one, hcos.1, hcos.2, zero_smul, add_zero]
        have e0 : frontCoords (Lasagna.FoldModel.fieldLength •
            EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
          ext i; fin_cases i <;> simp [frontCoords_apply]
        rw [e0, map_zero, map_zero, zero_add]
        congr 1
        simp
        field_simp [Lasagna.FoldModel.fieldLength_pos.ne']
      ext v
      constructor
      · rintro ⟨hv, hvb⟩
        rcases hE.normal_eq.subset hv with hv | ⟨q, hq, rfl⟩
        · obtain ⟨a, p, w, hm, t, rfl⟩ := hv
          exact absurd ⟨a, p, w, hm, t, rfl⟩ (hoff hvb)
        obtain ⟨y, hy, h0, rfl⟩ := hzero hz q hq hvb
        exact ⟨_, ⟨flat y, mem_image_of_mem _ ⟨hy, h0⟩, rfl⟩, hvec y hy⟩
      · rintro ⟨_, ⟨_, ⟨y, ⟨hy, h0⟩, rfl⟩, rfl⟩, rfl⟩
        exact mem_of_eq_of_mem (hvec y hy)
          ⟨hE.normal_eq.superset (.inr ⟨φ y, hsheet hz y hy h0, rfl⟩), hbmem y hy⟩
  obtain ⟨hc, hf, hn⟩ := key hD hφ.zero hφ.fderiv_eq
  obtain ⟨hc₀, hf₀, hn₀⟩ := key hD₀ hφ.zero₀ hφ.fderiv_eq₀
  rw [← tubeSet_eq] at hc hn
  rw [← tubeFrames_eq] at hf
  rw [← discsSet_eq] at hc₀ hn₀
  rw [← discsFrames_eq] at hf₀
  -- outside
  have hnot : ∀ q : Slice, paneMap T i (lift q) ∉ b.toFun '' ball 0 1 → q ∉ φ '' ball 0 1 := by
    rintro q hq ⟨y, hy, rfl⟩
    exact hq ⟨flat y, by rwa [mem_ball_zero_iff, norm_flat, ← mem_ball_zero_iff], hbflat y⟩
  have hsame : ∀ q ∈ paneSheet G ∪ paneSheet G₀, paneMap T i (lift q) ∉ b.toFun '' ball 0 1 →
      (q ∈ paneSheet G ↔ q ∈ paneSheet G₀) ∧ fderiv ℝ G q = fderiv ℝ G₀ q := fun q hq hb' => by
    obtain ⟨e1, e2⟩ := hφ.agree q hq (hnot q hb')
    exact ⟨by simp [paneSheet, e1], e2⟩
  obtain ⟨W, M, O, h1, h2, h3, h4, h5⟩ := Lasagna.TubeNeck.exists_insertions_of_ball D D₀ b
    (fun x hx => mem_ball_zero_iff.2 (hbnorm x hx).2) hbout
    (fun u p hp => (hbD₀ p hp).trans (hbD p hp).symm) hc hf hn hc₀ hf₀ hn₀
    (by
      rw [hD.carrier_eq, hD₀.carrier_eq]
      ext x
      constructor <;> rintro ⟨hx | ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · exact ⟨.inr ⟨_, mem_image_of_mem _ ((hsame q (.inl hq) hxb).1.1 hq), rfl⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · exact ⟨.inr ⟨_, mem_image_of_mem _ ((hsame q (.inr hq) hxb).1.2 hq), rfl⟩, hxb⟩)
    (by
      rw [hD.frames_eq, hD₀.frames_eq]
      ext x
      constructor <;> rintro ⟨hx | ⟨_, ⟨q, u, v, hq, h0, hu, hv, ho, rfl⟩, rfl⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · obtain ⟨h', e⟩ := hsame q (.inl hq) hxb
        exact ⟨.inr ⟨_, ⟨q, u, v, h'.1 hq, (h'.1 hq).1, e ▸ hu, e ▸ hv, e ▸ ho, rfl⟩, rfl⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · obtain ⟨h', e⟩ := hsame q (.inr hq) hxb
        exact ⟨.inr ⟨_, ⟨q, u, v, h'.2 hq, (h'.2 hq).1, e.symm ▸ hu, e.symm ▸ hv, e.symm ▸ ho,
          rfl⟩, rfl⟩, hxb⟩)
    (by
      rw [hD.normal_eq, hD₀.normal_eq]
      have hfield : ∀ q, fderiv ℝ G q = fderiv ℝ G₀ q →
          turnedField j θ G q = turnedField j θ G₀ q := fun q e => by
        simp [turnedField, Lasagna.LevelSheet.gradient, e]
      ext x
      constructor <;> rintro ⟨hx | ⟨q, hq, rfl⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · obtain ⟨h', e⟩ := hsame q (.inl hq) hxb
        exact ⟨.inr ⟨q, h'.1 hq, by simp only [hfield q e]⟩, hxb⟩
      · exact ⟨.inl hx, hxb⟩
      · obtain ⟨h', e⟩ := hsame q (.inr hq) hxb
        exact ⟨.inr ⟨q, h'.2 hq, by simp only [hfield q e]⟩, hxb⟩)
  refine ⟨W, M, O, h1, h2, h3, h4, fun s => ?_⟩
  have htip : Lasagna.TubeNeck.tipPoint s = flat !₂[Lasagna.TubeNeck.sideSign s * (3 / 10), 0, 0] := by
    ext i
    fin_cases i <;> simp [Lasagna.TubeNeck.tipPoint, Lasagna.TubeNeck.axis_apply, flat_apply]
  rw [h5, htip, hbflat]
  rcases hφψ with rfl | rfl
  · rfl
  · rw [comp_apply, show flipLast !₂[Lasagna.TubeNeck.sideSign s * (3 / 10), 0, 0] =
      !₂[Lasagna.TubeNeck.sideSign s * (3 / 10), 0, 0] by ext i; fin_cases i <;> simp [flipLast_apply]]

end FoamCat.KirbyColour

end
