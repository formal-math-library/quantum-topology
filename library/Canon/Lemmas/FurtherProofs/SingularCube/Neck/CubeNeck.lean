/-
The surface of all changes of a cube stands still near an odd neck.
-/
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Curve
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Still
import Canon.Lemmas.FurtherProofs.SingularCube.TotalSurface
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap

/-!
# Odd necks in the surface of all changes of a cube

An odd neck goes round consecutive changes in one ball of a cube and round a circle of the links
which does not meet the balls.  Its time depends on the place: in the ball it runs from before the
first to after the last of these changes, off the ball it runs only while the first one happens.  So
off the ball the neck meets none of the graphs of the links.

## Main definitions

* `FurtherProofs.SingularCube.IsNeckTime φ k a b θ`: the function `θ` is the time of such a neck.
* `FurtherProofs.SingularCube.IsStillSurface`: a surface which stands still off a ball.

## Main results

* `FurtherProofs.SingularCube.exists_isNeckTime`: such times exist, with a given neck over the
  shell of the ball.
* `FurtherProofs.SingularCube.CubeEquations.isStillSurface`: the surface of all changes stands
  still near the neck, in its own time.
* `FurtherProofs.SingularCube.CubeEquations.isStillSurface_two`: the same for two changes.
* `FurtherProofs.SingularCube.exists_diffeomorph_neckCircle`: the small circle in the neck round
  two changes.
-/

open Filter Function Manifold Metric Set
open scoped ContDiff Interval Manifold Topology

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- **A change of the time** which depends on the place is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMk_snd {θ : ℝ × Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ θ)
    (h : ∀ t y, deriv (fun t => θ (t, y)) t ≠ 0) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun p => (θ p, p.2) := by
  rintro ⟨t, y⟩
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ fun p => (θ p, p.2) :=
    hθ.prodMk contMDiff_snd
  have hΦ' := hΦ.mdifferentiable (by simp) (t, y)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => hΦ.contMDiffAt) ?_
  let D : ℝ × E →L[ℝ] ℝ × E :=
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (fun p => (θ p, p.2)) (t, y)
  have h1 (u : ℝ × E) : (D u).2 = u.2 := by
    have h1 := mfderiv_comp (t, y) (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I)) hΦ'
    rw [mfderiv_snd] at h1
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod I) I (Prod.snd ∘ fun p : ℝ × Y => (θ p, p.2)) (t, y) =
      .snd ℝ ℝ E := mfderiv_snd
    exact (DFunLike.congr_fun (h1.symm.trans h2) u)
  have h2 : (D (1, 0)).1 ≠ 0 := by
    have h2 := mfderiv_comp t hΦ' ((mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk
      (mdifferentiableAt_const (c := y)))
    have h3 := mfderiv_comp t (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I))
      (hΦ'.comp t ((mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))).prodMk (mdifferentiableAt_const (c := y))))
    rw [mfderiv_fst, h2, mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id,
      mfderiv_const] at h3
    have h4 := DFunLike.congr_fun h3 1
    have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => θ (t, y)) t 1 = deriv (fun t => θ (t, y)) t := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact fun h6 => h t y (h5.symm.trans (h4.trans h6))
  have h3 : Injective D := (injective_iff_map_eq_zero D).2 fun u hu => by
    have h3 : u.2 = 0 := (h1 u).symm.trans (congrArg Prod.snd hu)
    have h4 : u = u.1 • (1, 0) := by ext <;> simp [h3]
    rw [h4, map_smul] at hu
    have h5 := (smul_eq_zero.1 (congrArg Prod.fst hu)).resolve_right h2
    rw [h4, h5, zero_smul]
  exact ⟨h3, LinearMap.surjective_of_injective (f := D.toLinearMap) h3⟩

end

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The turn which exchanges the two saddles. -/
private def exchange : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[-p 0, p 2, p 1]
  invFun p := !₂[-p 0, p 2, p 1]
  map_add' p q := by
    ext k
    fin_cases k <;> simp [add_comm]
  map_smul' c p := by
    ext k
    fin_cases k <;> simp
  left_inv p := by
    ext k
    fin_cases k <;> simp
  right_inv p := by
    ext k
    fin_cases k <;> simp
  norm_map' p := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    ring_nf

private theorem neckCurve_exchange (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    neckCurve K (exchange x) = 0 ↔ neckCurve K x = 0 := by
  have h : exchange x = !₂[-x 0, x 2, x 1] := rfl
  have h1 : (1 - -x 0) / 2 = 1 - (1 - x 0) / 2 := by ring
  simp only [neckCurve, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    LinearIsometryEquiv.norm_map]
  rw [h]
  simp only [Matrix.cons_val, h1, saddleTime_one_sub]
  refine and_congr (Eq.congr_left ?_) ⟨fun h => ?_, fun h => ?_⟩
  · ring_nf
  · rw [add_comm (x 1 ^ 2)]
    linarith
  · rw [add_comm (x 2 ^ 2)]
    linarith

/-- In the coordinates of the neck the saddles are the curve. -/
private theorem turnEquation_ballPoint {K : ℝ} (hK : K ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    turnEquation 2 ((1 - (ballPoint K x).1) / 2, (ballPoint K x).2) = 0 ↔ neckCurve K x = 0 := by
  have h : √3 • (Knot.saddleTurn 2).symm (ballPoint K x).2 = !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2] :=
    smul_inv_smul₀ (by positivity) _
  rw [turnEquation, ballEquation, h, saddleEquation_eq_zero, Complex.ext_iff]
  refine and_congr ?_ Iff.rfl
  show (9 - ‖x‖ ^ 2) / K - x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2) = 0 ↔
    9 - ‖x‖ ^ 2 - K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)) = 0
  rw [sub_eq_zero, div_eq_iff hK, mul_comm _ K, ← sub_eq_zero]

/-- The small circle in the neck. -/
theorem exists_diffeomorph_neckCircle : ∃ K₀ > 0, ∀ K, 0 < K → K ≤ K₀ →
    ∃ ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3), (∀ x, 4 ≤ ‖x‖ → ψ x = x) ∧
        ∀ x, turnEquation 2 ((1 - (ballPoint K (ψ x)).1) / 2, (ballPoint K (ψ x)).2) = 0 ↔
          ‖x‖ = 3 ∧ x 2 = 0 := by
  obtain ⟨K₀, hK₀, H⟩ := exists_isotopy_neckCurve
  refine ⟨K₀, hK₀, fun K hK hK' => ?_⟩
  obtain ⟨ψ, -, hψ, hψ1⟩ := H K hK hK'
  let A := exchange.toContinuousLinearEquiv.toDiffeomorph
  refine ⟨(A.trans (ψ 1)).trans A, fun x hx => ?_, fun x => ?_⟩
  · show exchange (ψ 1 (exchange x)) = x
    rw [hψ 1 _ (hx.trans_eq (exchange.norm_map x).symm)]
    exact exchange.symm_apply_apply x
  · refine (turnEquation_ballPoint hK.ne' _).trans ((neckCurve_exchange K (ψ 1 (exchange x))).trans
      ((hψ1 (exchange x)).eq_zero_iff.trans ?_))
    rw [Complex.ext_iff, exchange.norm_map]
    refine and_congr ?_ Iff.rfl
    show 9 - ‖x‖ ^ 2 = 0 ↔ ‖x‖ = 3
    rw [sub_eq_zero, eq_comm, ← sq_eq_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N m : ℕ}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y} {k : Fin N} {a b : Fin m}

/-- **The time near the neck round the changes** from the picture `a + 1` to `a` and from `b + 1` to
`b` in the ball `k`, where `a = b + 1`.  In the ball it runs from before the first to after the
second change, off the ball it runs while the first change happens. -/
structure IsNeckTime (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) (k : Fin N) (a b : Fin m)
    (θ : ℝ × Y → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ θ
  deriv_pos (t : ℝ) (y : Y) : 0 < deriv (fun t => θ (t, y)) t
  mem_Ioo (p : ℝ × Y) : θ p ∈ Ioo (eventTime k a - 4) (eventTime k b + 5)
  lt_eventTime {y : Y} : y ∈ φ k '' closedBall 0 1 → θ (-(3 / 4), y) < eventTime k a
  eventTime_lt {y : Y} : y ∈ φ k '' closedBall 0 1 → eventTime k b + 1 < θ (3 / 4, y)

/-- **Times near a neck** which lies over the place `y` at the times `± r y`.  There the time is an
affine function of `t`, the early part of the neck is flat, and the late part is the graph of a
function with the step `s`. -/
theorem exists_isNeckTime {r s : C^∞⟮𝓡 3, Y; 𝓘(ℝ), ℝ⟯} (hr : ∀ y, r y ∈ Icc (2 : ℝ) 4)
    (hs : ∀ y, s y ∈ Icc (0 : ℝ) 1) (hs1 : ∀ y ∈ φ k '' closedBall 0 1, s y = 1) (hab : b ≤ a) :
    ∃ θ, IsNeckTime φ k a b θ ∧
      (∀ t ∈ Icc (-5 : ℝ) (-(1 / 2)), ∀ y, θ (t, y) = eventTime k a - 3 + (t + r y) / 16) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) 5, ∀ y, θ (t, y) =
        eventTime k a + 9 / 2 + s y * (eventTime k b - eventTime k a) + (t - r y) / 16) ∧
      ∀ t y, θ (t, y) < eventTime k a + 5 + s y * (eventTime k b - eventTime k a) := by
  have he : eventTime k a ≤ eventTime k b := by
    obtain rfl | hab := hab.eq_or_lt
    · exact le_rfl
    · linarith [eventTime_add_period_le (i := k) hab, twenty_le_period m k]
  obtain ⟨η, hη, hη', hηr, hη0⟩ :=
    SplitCircles.exists_height (R := 5 / 7) (by norm_num) (by norm_num)
  let f (y : Y) : ℝ := 15 / 2 + s y * (eventTime k b - eventTime k a) - r y / 8
  have hf (y : Y) : 0 < f y := by
    have := mul_nonneg (hs y).1 (sub_nonneg.2 he)
    dsimp only [f]
    linarith [(hr y).2]
  let S (t : ℝ) : ℝ := Real.smoothTransition (t + 1 / 2)
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hS0 (t : ℝ) (ht : t ≤ -(1 / 2)) : S t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hS1 (t : ℝ) (ht : 1 / 2 ≤ t) : S t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hS' (t : ℝ) : 0 ≤ deriv S t := (Real.smoothTransition.monotone.comp
    (monotone_id.add_const (1 / 2 : ℝ))).deriv_nonneg
  have hS2 (t : ℝ) : S t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη1 (t : ℝ) : η t ∈ Ioo (-1 : ℝ) 1 := hηr.le (mem_range_self t)
  have hη2 (t : ℝ) (ht : t ∈ Icc (-5 : ℝ) 5) : 7 * η (t / 7) = t := by
    rw [hη0 _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), mul_div_cancel₀ _ (by norm_num)]
  let θ (p : ℝ × Y) : ℝ :=
    eventTime k a - 3 + (7 * η (p.1 / 7) + r p.2) / 16 + f p.2 * S p.1
  have hd (t : ℝ) (y : Y) :
      deriv (fun t => θ (t, y)) t = deriv η (t / 7) / 16 + f y * deriv S t := by
    have h1 := (hη.differentiable (by simp) (t / 7)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const 7)
    have h2 := ((((h1.const_mul 7).add_const (r y)).div_const 16).const_add (eventTime k a - 3)).add
      ((hS.differentiable (by simp) t).hasDerivAt.const_mul (f y))
    exact (h2.congr_deriv (by ring)).deriv
  have hθ0 (t : ℝ) (ht : t ∈ Icc (-5 : ℝ) (-(1 / 2))) (y : Y) :
      θ (t, y) = eventTime k a - 3 + (t + r y) / 16 := by
    simp only [θ, hS0 t ht.2, hη2 t ⟨ht.1, by linarith [ht.2]⟩, mul_zero, add_zero]
  have hθ1 (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 5) (y : Y) : θ (t, y) =
      eventTime k a + 9 / 2 + s y * (eventTime k b - eventTime k a) + (t - r y) / 16 := by
    simp only [θ, f, hS1 t ht.1, hη2 t ⟨by linarith [ht.1], ht.2⟩]
    ring
  have hle (t : ℝ) (y : Y) :
      θ (t, y) < eventTime k a + 5 + s y * (eventTime k b - eventTime k a) := by
    have h1 := mul_le_of_le_one_right (hf y).le (hS2 t).2
    have h2 := (hη1 (t / 7)).2
    dsimp only [θ, f] at h1 ⊢
    linarith [(hr y).1]
  refine ⟨θ, ⟨?_, fun t y => ?_, fun p => ⟨?_, (hle _ _).trans_le ?_⟩, @fun y hy => ?_,
    @fun y hy => ?_⟩, hθ0, hθ1, hle⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => 7 * η (p.1 / 7) + r p.2 :=
      ((contDiff_const.mul (hη.comp (contDiff_id.div_const 7))).contMDiff.comp contMDiff_fst).add
        (r.contMDiff.comp contMDiff_snd)
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
      (contMDiff_const.add (s.contMDiff.mul contMDiff_const)).sub (r.contMDiff.div_const 8)
    exact (contMDiff_const.add (h1.div_const 16)).add ((h2.comp contMDiff_snd).mul
      (hS.contMDiff.comp contMDiff_fst))
  · rw [hd]
    have := hη' (t / 7)
    have := mul_nonneg (hf y).le (hS' t)
    positivity
  · have h1 := mul_nonneg (hf p.2).le (hS2 p.1).1
    have h2 := (hη1 (p.1 / 7)).1
    simp only [θ]
    linarith [(hr p.2).1]
  · linarith [mul_le_of_le_one_left (sub_nonneg.2 he) (hs p.2).2]
  · rw [hθ0 _ ⟨by norm_num, by norm_num⟩]
    linarith [(hr y).2]
  · rw [hθ1 _ ⟨by norm_num, by norm_num⟩, hs1 y hy]
    linarith [(hr y).2]

theorem IsNeckTime.strictMono {θ : ℝ × Y → ℝ} (h : IsNeckTime φ k a b θ) (y : Y) :
    StrictMono fun t => θ (t, y) := strictMono_of_deriv_pos fun t => h.deriv_pos t y

/-- After the second change the ball shows the picture `b`. -/
theorem IsNeckTime.mem_restTimes_castSucc {θ : ℝ × Y → ℝ} (h : IsNeckTime φ k a b θ) {t : ℝ} {y : Y}
    (hy : y ∈ φ k '' closedBall 0 1) (ht : 3 / 4 ≤ t) : θ (t, y) ∈ restTimes k b.castSucc := by
  have h1 := (h.eventTime_lt hy).trans_le ((h.strictMono y).monotone ht)
  have h2 := (h.mem_Ioo (t, y)).2
  refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  · obtain rfl | hj := (Fin.le_def.2 (Fin.le_def.1 hj) : b ≤ j).eq_or_lt
    · exact h1
    · linarith [eventTime_add_period_le (i := k) hj, twenty_le_period m k]
  · linarith [eventTime_add_period_le (i := k) (Fin.lt_def.2 (Fin.le_def.1 hj) : j < b),
      twenty_le_period m k]

/-- Before the first change the ball shows the picture `a + 1`. -/
theorem IsNeckTime.mem_restTimes_succ {θ : ℝ × Y → ℝ} (h : IsNeckTime φ k a b θ) {t : ℝ} {y : Y}
    (hy : y ∈ φ k '' closedBall 0 1) (ht : t ≤ -(3 / 4)) : θ (t, y) ∈ restTimes k a.succ := by
  have h1 := ((h.strictMono y).monotone ht).trans_lt (h.lt_eventTime hy)
  have h2 := (h.mem_Ioo (t, y)).1
  refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  · linarith [eventTime_add_period_le (i := k) (Fin.lt_def.2 (Fin.le_def.1 hj) : a < j),
      twenty_le_period m k]
  · obtain rfl | hj := (Fin.le_def.2 (Nat.le_of_succ_le_succ (Fin.le_def.1 hj)) : j ≤ a).eq_or_lt
    · exact h1
    · linarith [eventTime_add_period_le (i := k) hj, twenty_le_period m k]

/-- The surface `S` in the line times `Y` has the local equations `g i`.  Off the unit ball it is
the product of the line with a link, which has the equation `f`, and in the ball `B` it is the
surface `P` when and where that stands still.  The time of `P` is changed by `T`. -/
structure IsStillSurface (f : Y → ℂ) (B : EuclideanSpace ℝ (Fin 3) → Y) (T : ℝ → ℝ) (O : Set Y)
    (P : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (S : Set (ℝ × Y)) {ι : Type*} (U : ι → Set (ℝ × Y))
    (g : ι → ℝ × Y → ℂ) : Prop where
  isEquationSystem : IsEquationSystem (𝓘(ℝ, ℝ).prod (𝓡 3)) S U g
  isClosed : IsClosed S
  exists_mem (p : ℝ × Y) : ∃ i, p ∈ U i
  isConformalAt {i : ι} {t : ℝ} {y : Y} : (T t, y) ∈ U i → y ∈ O → y ∉ B '' closedBall 0 1 →
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (g i) (f ∘ Prod.snd) (T t, y)
  mem_iff {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ < 2 → 3 / 4 ≤ |t| ∨ 7 / 8 ≤ ‖q‖ ^ 2 →
    ((T t, B q) ∈ S ↔ (t, q) ∈ P)

variable {T : SaddleEquations} {ι : Type*} {U : ι → Set (ℝ × Y)} {g : ι → ℝ × Y → ℂ}

/-- **The surface of all changes stands still** near a neck round changes in one ball, in the time
of the neck.  In the ball it is the surface `P` when and where that stands still. -/
theorem CubeEquations.isStillSurface [IsManifold (𝓡 3) ∞ Y] (Z : CubeEquations T L φ)
    (h : IsSaddleCube L φ)
    (hg : IsEquationSystem (𝓘(ℝ, ℝ).prod (𝓡 3)) (totalSurface m L φ) U g) (hU : ∀ p, ∃ i, p ∈ U i)
    (hgZ : ∀ (v : Fin N → Fin (m + 1)) i, ∀ p ∈ U i ∩ stillRegion φ v,
      IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (g i) (Z.equation (pictures v) ∘ Prod.snd) p)
    {θ : ℝ × Y → ℝ} (hθ : IsNeckTime φ k a b θ) {P : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ t q, (3 / 4 ≤ t → ((t, q) ∈ P ↔ ballEquation (0, q) = 0)) ∧ (t ≤ -(3 / 4) →
      ((t, q) ∈ P ↔ turnEquation (a + 1 : ℕ) (0, Knot.saddleTurn (b : ℕ) q) = 0)) ∧
        (7 / 8 ≤ ‖q‖ ^ 2 → ((t, q) ∈ P ↔ IsRayPoint q))) {O : Set Y}
    (hO : ∀ l ≠ k, Disjoint O (φ l '' closedBall 0 (3 / 2))) (v : Fin N → Fin 3) :
    IsStillSurface (Z.equation v) (φ k ∘ Knot.saddleTurn (b : ℕ)) id O P
      ((fun p => (θ p, p.2)) ⁻¹' totalSurface m L φ) (fun i => (fun p => (θ p, p.2)) ⁻¹' U i)
      fun i => g i ∘ fun p => (θ p, p.2) where
  isEquationSystem := hg.comp_isLocalDiffeomorph
    (isLocalDiffeomorph_prodMk_snd hθ.contMDiff fun t y => (hθ.deriv_pos t y).ne')
  exists_mem p := hU _
  isClosed := by
    refine IsClosed.preimage (hθ.contMDiff.continuous.prodMk continuous_snd) ?_
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    obtain ⟨i, hi⟩ := hU p
    have hi := (hg.isOpen i).mem_nhds hi
    filter_upwards [hi, ((hg.contMDiffOn i).continuousOn.continuousAt hi).eventually_ne
      fun h => hp ((hg.eq_zero_iff (mem_of_mem_nhds hi)).1 h)] with q hq h1 h2
    exact h1 ((hg.eq_zero_iff hq).2 h2)
  isConformalAt {i t y} hi hy hB := by
    have h1 (l) (hl : y ∈ φ l '' closedBall 0 1) : False := by
      obtain rfl | hlk := eq_or_ne l k
      · obtain ⟨q, hq, rfl⟩ := hl
        exact hB ⟨(Knot.saddleTurn (b : ℕ)).symm q, by simpa using hq, by simp⟩
      · exact disjoint_left.1 (hO l hlk) hy
          (image_mono (closedBall_subset_closedBall (by norm_num)) hl)
    have h2 : y ∉ ⋃ l, φ l '' ball 0 1 := fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact h1 l (image_mono ball_subset_closedBall hl)
    have h3 := ((hgZ 0 i (θ (t, y), y) ⟨hi, fun l hl => (h1 l hl).elim⟩).trans
      ((Z.isConformalAt (pictures 0) v h2).comp (x := (θ (t, y), y)) contMDiff_snd))
    exact h3.comp (φ := fun p : ℝ × Y => (θ p, p.2)) (x := (t, y))
      (hθ.contMDiff.prodMk contMDiff_snd)
  mem_iff {t q} hq ht := by
    have hq' : ‖Knot.saddleTurn (b : ℕ) q‖ < 2 := by rwa [LinearIsometryEquiv.norm_map]
    set y := φ k (Knot.saddleTurn (b : ℕ) q) with hy
    have hk {l : Fin N} {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : s ⊆ closedBall 0 2)
        (hl : y ∈ φ l '' s) : l = k := by
      by_contra hlk
      exact disjoint_left.1 (h.disjoint hlk) (image_mono hs hl)
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq'.le))
    have hs {c : Fin (m + 1)} (hc : θ (t, y) ∈ restTimes k c) :
        (θ (t, y), y) ∈ totalSurface m L φ ↔
          turnEquation (c : ℕ) (0, Knot.saddleTurn (b : ℕ) q) = 0 :=
      (h.mem_totalSurface_iff (v := fun _ => c) fun l hl => by
        rwa [hk (closedBall_subset_closedBall (by norm_num)) hl]).trans (h.mem_iff _ k hq'.le)
    by_cases hq8 : 7 / 8 ≤ ‖q‖ ^ 2
    · have hr (c : ZMod 3) (s : ℝ) :
          turnEquation c (s, Knot.saddleTurn (b : ℕ) q) = 0 ↔ (t, q) ∈ P :=
        ((turnEquation_eq_zero_iff_ray c (x := (s, _))
          (by rwa [LinearIsometryEquiv.norm_map])).trans (isRayPoint_saddleTurn _ q)).trans
            ((hP t q).2.2 hq8).symm
      obtain ⟨w, hw⟩ | ⟨⟨l, j⟩, hx⟩ := exists_mem_stillRegion_or_changeBox m φ (θ (t, y), y)
      · exact ((h.mem_totalSurface_iff hw).trans (h.mem_iff _ k hq'.le)).trans (hr _ _)
      · have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) ⊆ closedBall 0 2 :=
          ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
        obtain rfl := hk hb hx.2
        obtain ⟨q₁, hq₁, e⟩ := hx.2
        rw [h.injOn l (hb hq₁) (mem_closedBall_zero_iff.2 hq'.le) e, mem_ball_zero_iff] at hq₁
        exact (h.apply_mem_totalSurface_iff hx hq₁).trans (hr _ _)
    have hy1 : y ∈ φ k '' closedBall 0 1 := by
      refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
      rw [LinearIsometryEquiv.norm_map]
      nlinarith [norm_nonneg q]
    obtain ht | ht := le_abs.1 (ht.resolve_right hq8)
    · refine (hs (hθ.mem_restTimes_castSucc hy1 ht)).trans (Iff.trans (Eq.congr_left ?_)
        ((hP t q).1 ht).symm)
      exact congrArg (fun q => ballEquation (0, q)) ((Knot.saddleTurn (b : ℕ)).symm_apply_apply q)
    · exact (hs (hθ.mem_restTimes_succ hy1 (by linarith))).trans ((hP t q).2.1 (by linarith)).symm

/-- The surface of all changes near a neck round two changes in one ball. -/
theorem CubeEquations.isStillSurface_two [IsManifold (𝓡 3) ∞ Y] (Z : CubeEquations T L φ)
    (h : IsSaddleCube L φ)
    (hg : IsEquationSystem (𝓘(ℝ, ℝ).prod (𝓡 3)) (totalSurface m L φ) U g) (hU : ∀ p, ∃ i, p ∈ U i)
    (hgZ : ∀ (v : Fin N → Fin (m + 1)) i, ∀ p ∈ U i ∩ stillRegion φ v,
      IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (g i) (Z.equation (pictures v) ∘ Prod.snd) p)
    (hab : (a : ℕ) = b + 1) {θ : ℝ × Y → ℝ} (hθ : IsNeckTime φ k a b θ) {O : Set Y}
    (hO : ∀ l ≠ k, Disjoint O (φ l '' closedBall 0 (3 / 2))) (v : Fin N → Fin 3) :
    IsStillSurface (Z.equation v) (φ k ∘ Knot.saddleTurn (b : ℕ)) id O
      {x | turnEquation 2 ((1 - x.1) / 2, x.2) = 0}
      ((fun p => (θ p, p.2)) ⁻¹' totalSurface m L φ) (fun i => (fun p => (θ p, p.2)) ⁻¹' U i)
      fun i => g i ∘ fun p => (θ p, p.2) := by
  refine Z.isStillSurface h hg hU hgZ hθ (fun t q => ⟨fun ht => ?_, fun ht => ?_, fun hq => ?_⟩)
    hO v
  · exact Eq.congr_left (turnEquation_of_le 2 (by linarith) q)
  · refine (turnEquation_of_ge 2 (by linarith) q).trans (Eq.congr_left ?_)
    have h3 : ((a + 1 : ℕ) : ZMod 3) = (b : ℕ) - 1 := by
      rw [hab]
      push_cast
      linear_combination (by rfl : (3 : ZMod 3) = 0)
    have e := saddleTurn_thirdTurn (b : ℕ) (Knot.thirdTurn.symm q)
    rw [LinearIsometryEquiv.apply_symm_apply] at e
    rw [h3, e]
    exact congrArg (fun q => ballEquation (0, q))
      ((Knot.saddleTurn ((b : ℕ) - 1)).symm_apply_apply (Knot.thirdTurn.symm q)).symm
  · exact turnEquation_eq_zero_iff_ray 2 (x := ((1 - t) / 2, q)) hq

end FurtherProofs.SingularCube
