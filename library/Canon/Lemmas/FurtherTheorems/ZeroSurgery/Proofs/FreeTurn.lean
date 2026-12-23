/-
Turns of a sheet that cross it without discs.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossingRemoval
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GeneralTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies

/-!
# Turns of a sheet that cross it without discs

Let two sheet maps be equal on the edge and differ by the exponential of a continuous function that
is zero there.  Turned back by a small angle the second sheet is off the first one near the edge and
crosses it transversally, and it is compressed along the discs that the crossing bounds in the first
sheet.  The result is the first map turned by a function that is constant near the edge.

## Main definitions

* `FurtherTheorems.ZeroSurgery.sideAngle`
* `FurtherTheorems.ZeroSurgery.IsFreeTurn`

## Main results

* `FurtherTheorems.ZeroSurgery.isSheet_of_eventuallyEq`
* `FurtherTheorems.ZeroSurgery.hasMFDerivAt_turn_im`
* `FurtherTheorems.ZeroSurgery.exists_isFreeTurn`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ χ : N → ℂ} {u v w : N → ℝ} {c r : ℝ}

/-- The angle of a turned sheet off the sheet, in full turns. -/
def sideAngle (φ : N → ℂ) (u : N → ℝ) (x : N) : ℝ := sheetTurn (φ x) + u x

/-- The sheet map `φ` turned by `u` is a sheet map that crosses `φ` transversally; the turn is the
constant `-c` up to the height `r`, and the crossing bounds no disc in the sheet of `φ`. -/
structure IsFreeTurn (P : Piece N) (φ : N → ℂ) (u : N → ℝ) (c r : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  isSheet : P.IsSheet (Sutured.turn φ u)
  eq_neg : ∀ x, P.height x ≤ r → u x = -c
  crosses : ∀ x ∈ P.sheet φ, ∀ k : ℤ, u x = k →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, u y)) x)
  exists_rim_ne : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
    MapsTo D (closedBall 0 1) {x | 0 < P.height x} → ∃ z ∈ sphere (0 : ℂ) 1, ∀ k : ℤ, u (D z) ≠ k

/-- A smooth map to the circle that agrees with a sheet map near each of its ones is a sheet map. -/
theorem isSheet_of_eventuallyEq (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hn : ∀ x ∈ P.side, ‖φ x‖ = 1)
    (h : ∀ x ∈ P.sheet φ, ∃ ψ, P.IsSheet ψ ∧ φ =ᶠ[𝓝 x] ψ) : P.IsSheet φ := by
  have h' : ∀ x ∈ P.side, φ x = 1 → ∃ ψ, P.IsSheet ψ ∧ ψ x = 1 ∧
      (fun y => (φ y).im) =ᶠ[𝓝 x] fun y => (ψ y).im := fun x hx h1 =>
    let ⟨ψ, hψ, he⟩ := h x ⟨hx, h1⟩
    ⟨ψ, hψ, he.self_of_nhds.symm.trans h1, he.mono fun _ => congrArg Complex.im⟩
  refine ⟨hφ, hn, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx h1 => ?_⟩
  · obtain ⟨ψ, hψ, hψx, he⟩ := h' x hx h1
    rw [he.mfderiv_eq]
    exact hψ.regular x hx hψx
  · obtain ⟨ψ, hψ, hψx, he⟩ := h' x hx.ge h1
    rw [(EventuallyEq.rfl.prodMk he : (fun y => (P.height y, (φ y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, (ψ y).im)).mfderiv_eq]
    exact hψ.transverse x hx hψx
  · obtain ⟨ψ, hψ, hψx, he⟩ := h' x hx.ge h1
    rw [(EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk he) :
      (fun y => (P.height y, P.sign y, (φ y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (ψ y).im)).mfderiv_eq]
    exact hψ.transverse_sutures x hx hs hψx
  · obtain ⟨ψ, hψ, hψx, -⟩ := h' x (P.filled_subset hx).1.ge h1
    exact hψ.ne_one_of_filled x hx hψx

/-- A smooth map to the plane turned by a smooth angle is smooth. -/
private theorem contMDiff_mul_exp (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ y * (Circle.exp (u y) : ℂ) := by
  have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp (p.2 * Complex.I) :=
    contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  exact (hF.contMDiff.comp (hφ.prodMk_space hu)).congr fun y => by simp [Circle.coe_exp]

private theorem hasFDerivAt_turn_im {k : ℤ} : HasFDerivAt
    (fun p : ℂ × ℝ => (p.1 * (Circle.exp (2 * π * p.2) : ℂ)).im)
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      (2 * π) • ContinuousLinearMap.snd ℝ ℂ ℝ) ((1 : ℂ), (k : ℝ)) := by
  have hcos : Real.cos (2 * π * k) = 1 := by rw [mul_comm]; exact Real.cos_int_mul_two_pi k
  have hsin : Real.sin (2 * π * k) = 0 := by
    rw [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi _
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => 2 * π * p.2) ((2 * π) • ContinuousLinearMap.snd ℝ ℂ ℝ)
      ((1 : ℂ), (k : ℝ)) := hasFDerivAt_snd.const_mul _
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((1 : ℂ), (k : ℝ)) :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => p.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) ((1 : ℂ), (k : ℝ)) :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h := (h3.mul h2.sin).add (h1.mul h2.cos)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)).congr_fderiv ?_
  · simp only [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re]
    rfl
  · ext <;> simp [hcos, hsin]

/-- Where the sheet meets the turned one, the imaginary part of the turned map has the derivative of
the imaginary part and that of the turn. -/
theorem hasMFDerivAt_turn_im {v : N → ℝ} {x : N} (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) φ x)
    (h1 : φ x = 1) {k : ℤ} (hk : v x = k) {A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hA : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x A)
    (hB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) v x B) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Sutured.turn φ v y).im) x (A + (2 * π) • B) := by
  have h := (hasFDerivAt_turn_im (k := k)).hasMFDerivAt
  rw [← h1, ← hk] at h
  have h' := HasMFDerivAt.comp x (f := fun y => (φ y, v y)) (I' := 𝓘(ℝ, ℂ × ℝ)) h
    (hφ.prodMk_space hB.mdifferentiableAt).hasMFDerivAt
  refine h'.congr_mfderiv (ContinuousLinearMap.ext fun z => ?_)
  have e := mfderiv_pair_apply hφ hB.mdifferentiableAt z
  have eA : A z = ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x) z).im :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) (hA.mfderiv.symm.trans
      (HasMFDerivAt.comp x (g := fun w : ℂ => w.im) (I' := 𝓘(ℝ, ℂ))
        Complex.imCLM.hasFDerivAt.hasMFDerivAt hφ.hasMFDerivAt).mfderiv)
  have eB : B z = (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x) z :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hB.mfderiv.symm
  exact (congrArg (fun p : ℂ × ℝ => p.1.im + 2 * π * p.2) e).trans
    (congrArg₂ (fun r s => r + 2 * π * s) eA.symm eB.symm)

/-- What holds in a piece near each point of the edge holds at small heights. -/
private theorem exists_forall_of_height_lt {p : N → Prop} [T2Space N]
    (h : ∀ x ∈ P.edge, ∀ᶠ y in 𝓝[P.side] x, p y) :
    ∃ r > (0 : ℝ), ∀ x ∈ P.side, P.height x < r → p x := by
  obtain ⟨r, hr, hr'⟩ := (P.isCompact_side.diff
    (isOpen_interior (s := {y | y ∈ P.side → p y}))).exists_forall_le'
      P.continuous_height.continuousOn (a := 0) fun x hx => lt_of_le_of_ne hx.1 fun h0 =>
        hx.2 (mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (h x h0.symm)))
  exact ⟨r, hr, fun x hx hxr => by_contra fun hp =>
    (hr' x ⟨hx, fun hi => hp (interior_subset hi hx)⟩).not_gt hxr⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A sheet that crosses another one is compressed along discs of that one until none of them has
its rim in the crossing. -/
private theorem exists_compressed (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hp : P.IsTransversePair ψ φ)
    (hfree : SphereFree (P.sheet ψ)) (hv : ContinuousOn v P.side)
    (heq : ∀ x ∈ P.side, ψ x = φ x * (Circle.exp (2 * π * v x) : ℂ)) :
    ∃ (χ : N → ℂ) (w : N → ℝ), P.IsTransversePair χ φ ∧ SphereFree (P.sheet χ) ∧
      eulerCharacteristic ↥(P.sheet ψ) ≤ eulerCharacteristic ↥(P.sheet χ) ∧
      ContinuousOn w P.side ∧ EqOn w v P.edge ∧
      (∀ x ∈ P.side, χ x = φ x * (Circle.exp (2 * π * w x) : ℂ)) ∧
      ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        MapsTo D (closedBall 0 1) {x | 0 < P.height x} → ¬ MapsTo D (sphere 0 1) (P.sheet χ) := by
  induction hn : Piece.crossings P ψ φ using Nat.strong_induction_on generalizing ψ v with
  | h n ih =>
    by_cases hD : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        MapsTo D (closedBall 0 1) {x | 0 < P.height x} → ¬ MapsTo D (sphere 0 1) (P.sheet ψ)
    · exact ⟨ψ, v, hp, hfree, le_rfl, hv, fun _ _ => rfl, heq, hD⟩
    push Not at hD
    obtain ⟨D, hD, hDφ, hDP, hDψ⟩ := hD
    obtain ⟨ψ', d, hp', hfree', hχ, hlt, -, hd0, hd, hd'⟩ :=
      hp.exists_compressed_of_crossing hN hB hfree hD hDP hDφ hDψ
    obtain ⟨χ, w, h1, h2, h3, h4, h5, h6, h7⟩ := ih _ (hn ▸ hlt) hp' hfree'
      (v := fun x => v x + d x) (hv.add hd) (fun x hx => by
        rw [hd' x hx, heq x hx, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, mul_add]) rfl
    exact ⟨χ, w, h1, h2, hχ.trans h3, h4, fun x hx => by simp [h5 hx, hd0 hx], h6, h7⟩

/-- A sheet that is on the edge a turned copy of another one is moved near the edge to one that is
this copy near its rim; near the other sheet it stays. -/
private theorem exists_eq_near_rim (hφ : P.IsSheet φ) (hχ : P.IsSheet χ)
    (hw : ContinuousOn w P.side)
    (heq : ∀ x ∈ P.side, χ x = φ x * (Circle.exp (2 * π * w x) : ℂ)) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hwe : ∀ x ∈ P.edge, w x = -c) :
    ∃ (χ' : N → ℂ) (w' : N → ℝ), P.IsSheet χ' ∧ Nonempty (P.sheet χ ≃ₜ P.sheet χ') ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w' ∧ (∀ x ∈ P.edge, w' x = -c) ∧
      (∀ x ∈ P.side, χ' x = φ x * (Circle.exp (2 * π * w' x) : ℂ)) ∧
      (∀ x, φ x = 1 → χ' =ᶠ[𝓝 x] χ) ∧
      ∀ x ∈ P.edge, turnedMap φ c x = 1 → ∀ᶠ y in 𝓝[P.side] x, w' y = -c := by
  obtain ⟨w₀, _, hd, hw₀⟩ := Piece.exists_isLiftedPair hχ hφ hw heq
  have hs := hd.contMDiff
  -- a function of the value that is one near the turned one and zero near one
  set e : ℂ := (Circle.exp (2 * π * c) : ℂ)
  have he : 0 < ‖e - 1‖ := norm_pos_iff.2 <| sub_ne_zero.2 fun h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.coe_eq_one.1 h)
    have hn' : c = n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h0 : (0 : ℤ) < n := by exact_mod_cast hn' ▸ hc.1
    have h1 : n < (1 : ℤ) := by exact_mod_cast hn' ▸ hc.2
    omega
  let b : ContDiffBump e := ⟨‖e - 1‖ / 3, ‖e - 1‖ / 2, by positivity, by linarith⟩
  set D : ℝ × N → ℝ := fun p => -(2 * π * (p.1 * (b (φ p.2) * (w₀ p.2 + c))))
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D :=
    (contMDiff_const.mul (contMDiff_fst.mul (((b.contDiff.contMDiff.comp hφ.contMDiff).mul
      (hs.add contMDiff_const)).comp contMDiff_snd))).neg
  have hD0 : ∀ x, D (0, x) = 0 := fun x => by simp [D]
  have hDe : ∀ t, ∀ x ∈ P.edge, D (t, x) = 0 := fun t x hx => by
    simp [D, hw₀ (Piece.edge_subset_side hx), hwe x hx]
  have him : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x := fun hf x =>
    (Complex.imCLM.contDiff.contMDiff.comp hf x).mdifferentiableAt (by simp)
  have hχD : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => χ y * (Circle.exp (D (t, y)) : ℂ) :=
    fun t => contMDiff_mul_exp hχ.contMDiff (hD.comp (contMDiff_const.prodMk contMDiff_id))
  have hrim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      χ x * (Circle.exp (D (t, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (χ y * (Circle.exp (D (t, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (χ y * (Circle.exp (D (t, y)) : ℂ)).im)) x)) := by
    intro t _ x hx h1
    rw [hDe t x hx, Circle.exp_zero, Circle.coe_one, mul_one] at h1
    have hσ := (P.contMDiff_sign x).mdifferentiableAt (n := ∞) (by simp)
    refine ⟨(Piece.surjective_mfderiv_congr_edge hx (him (hχD t) x) (him hχ.contMDiff x) ?_).2
      (hχ.transverse x hx h1), fun h0 => (Piece.surjective_mfderiv_congr_edge (V := ℝ × ℝ) hx
        (hσ.prodMk_space (him (hχD t) x)) (hσ.prodMk_space (him hχ.contMDiff x)) ?_).2
          (hχ.transverse_sutures x hx h0 h1)⟩ <;>
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hDe t y hy, Circle.exp_zero, Circle.coe_one, mul_one]
  obtain ⟨Φ, hΦ, hΦ0, hΦe, ⟨U, hU, hEU, hΦU⟩, hΦfix⟩ := hχ.exists_turned hD hD0 hrim
    (fun t _ x hx => by
      rw [hDe t x (P.filled_subset hx).1, Circle.exp_zero, Circle.coe_one, mul_one]
      exact hχ.ne_one_of_filled x hx) isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hΦF, hFe⟩ := exists_angle_of_isSheetPath hΦ hD.continuous hD0
    fun t x hx => by rw [hΦe t x hx, hΦ0]
  have h1 : P.IsSheet (Φ 1) := hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩
  have hval : ∀ x ∈ P.side, Φ 1 x = φ x * (Circle.exp (2 * π * (w x + F x / (2 * π))) : ℂ) :=
    fun x hx => by
      rw [hΦF x hx, hΦ0, heq x hx, mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add,
        Circle.coe_mul, mul_assoc]
  obtain ⟨w', _, hd', hw'⟩ := Piece.exists_isLiftedPair h1 hφ (u := fun x => w x + F x / (2 * π))
    (hw.add (hF.div_const _)) hval
  have hw'e : ∀ x ∈ P.edge, w' x = -c := fun x hx => by
    simp [hw' (Piece.edge_subset_side hx), hFe x hx, hDe 1 x hx, hwe x hx]
  have hval' : ∀ x ∈ P.side, Φ 1 x = φ x * (Circle.exp (2 * π * w' x) : ℂ) := fun x hx => by
    rw [hval x hx, hw' hx]
  refine ⟨Φ 1, w', h1, ?_, hd'.contMDiff, hw'e, hval', fun x hx => ?_, fun x hx hx1 => ?_⟩
  · obtain ⟨r, -, -, -, -, hr⟩ := hΦ.isSheetFamily.exists_endMotion isOpen_univ (subset_univ _)
    have h := (hr 1 ⟨zero_le_one, le_rfl⟩).2.1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, hΦ0] at h
    exact ⟨(r 1).toHomeomorph.subtype fun x => (h x).symm⟩
  · have hφx : ‖e - 1‖ / 2 < dist (φ x) e := by
      rw [hx, dist_comm, dist_eq_norm]
      linarith
    filter_upwards [(hφ.contMDiff.continuous.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hφx)] with y hy
    exact hΦfix 1 y (.inr fun t => by simp [D, b.zero_of_le_dist hy.le])
  · have hφx : φ x ∈ ball e (‖e - 1‖ / 3) := by
      rw [turnedMap_eq_one_iff.1 hx1]
      exact mem_ball_self (by positivity)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hEU hx)),
      mem_nhdsWithin_of_mem_nhds (hφ.contMDiff.continuous.continuousAt (isOpen_ball.mem_nhds hφx)),
      mem_nhdsWithin_of_mem_nhds ((hd'.contMDiff.continuous.sub continuous_const).abs.continuousAt
        (gt_mem_nhds (show |w' x - -c| < 1 by simp [hw'e x hx])))] with y hy hyU hyb hyw
    have hφy : φ y ≠ 0 := norm_ne_zero_iff.1 (by rw [hφ.norm_eq_one y hy]; exact one_ne_zero)
    have h : φ y * (Circle.exp (2 * π * w' y) : ℂ) = φ y * (Circle.exp (2 * π * -c) : ℂ) := by
      rw [← hval' y hy, hΦU y hyU, heq y hy, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
        ← hw₀ hy]
      simp only [D, b.one_of_mem_closedBall (ball_subset_closedBall hyb)]
      ring_nf
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (Circle.coe_injective (mul_left_cancel₀ hφy h))
    have hn1 : |w' y - -c| < 1 := hyw
    rw [hn, add_sub_cancel_left] at hn1
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn1)
    simpa using hn

/-- **Free turns.**  A sheet map without sphere components that is on the edge the map `φ`, and
differs from it by the exponential of a function that is zero there, gives a small turn of `φ` near
the edge whose sheet crosses the one of `φ` without discs and has no smaller Euler
characteristic. -/
theorem exists_isFreeTurn (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (hfree : SphereFree (P.sheet ψ)) (hv : ContinuousOn v P.side) (hv0 : EqOn v 0 P.edge)
    (heq : ∀ x ∈ P.side, ψ x = φ x * (Circle.exp (2 * π * v x) : ℂ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (u : N → ℝ) (c r : ℝ), c ∈ Ioo 0 c₀ ∧ 0 < r ∧ IsFreeTurn P φ u c r ∧
      SphereFree (P.sheet (Sutured.turn φ u)) ∧
      eulerCharacteristic ↥(P.sheet ψ) ≤ eulerCharacteristic ↥(P.sheet (Sutured.turn φ u)) := by
  -- the second sheet turned back
  obtain ⟨η₁, hη₁, hη4, hφη⟩ := hφ.exists_turnedMap
  obtain ⟨η₂, hη₂, -, hψη⟩ := hψ.exists_turnedMap
  obtain ⟨c, ⟨hc0, hc⟩, hcross⟩ := hφ.exists_crossing_turnedMap hψ
    (lt_min hc₀ (lt_min hη₁ hη₂)) ((min_le_right _ _).trans ((min_le_left _ _).trans hη4))
  obtain ⟨hcc₀, hc⟩ := lt_min_iff.1 hc
  obtain ⟨hc1, hc2⟩ := lt_min_iff.1 hc
  have hφc : P.IsSheet (turnedMap φ c) := (hφη c (by rwa [abs_of_pos hc0])).1
  obtain ⟨hψc, ⟨e₁⟩⟩ := hψη c (by rwa [abs_of_pos hc0])
  have hψφ : ∀ x ∈ P.side, turnedMap ψ c x = φ x * (Circle.exp (2 * π * (v x - c)) : ℂ) :=
    fun x hx => by
      rw [turnedMap, heq x hx, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
  have hp : P.IsTransversePair φ (turnedMap ψ c) := by
    refine ⟨hφ, hψc, fun x hx => hcross x hx.1 hx.2.2, fun x hx => ?_⟩
    have h1 := hψφ x (Piece.edge_subset_side hx.1.1)
    rw [hx.2.2, hx.1.2, hv0 hx.1.1, one_mul, eq_comm, Circle.coe_eq_one, Circle.exp_eq_one] at h1
    obtain ⟨n, hn⟩ := h1
    have hn' : -c = n := mul_left_cancel₀ Real.two_pi_pos.ne' (by simpa [mul_comm] using hn)
    have h0 : n < (0 : ℤ) := by exact_mod_cast hn' ▸ neg_neg_of_pos hc0
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hn' ▸ (by linarith : -1 < -c)
    omega
  -- the crossing without discs
  obtain ⟨χ, w, hχφ, hχfree, hχle, hw, hwe, hχw, hdisc⟩ := exists_compressed hN hB hp.symm
    (hfree.of_homeomorph e₁) (hv.sub continuousOn_const) hψφ
  replace hwe : ∀ x ∈ P.edge, w x = -c := fun x hx => by simp [hwe hx, hv0 hx]
  obtain ⟨χ', w', hχ', ⟨e₂⟩, hw's, hw'e, hχ'w, hχ'χ, hrim⟩ :=
    exists_eq_near_rim hφ hχφ.isSheet_left hw hχw ⟨hc0, by linarith⟩ hwe
  -- near the edge a copy between the two is one only where they agree
  obtain ⟨r, hr, hlow⟩ := exists_forall_of_height_lt (P := P)
    (p := fun y => |w' y + c| < c ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      φ y * (Circle.exp (2 * π * (-c + t * (w' y + c))) : ℂ) = 1 →
        ∀ᶠ z in 𝓝[P.side] y, w' z = -c) fun x hx => by
    have hw' := hw's.continuous
    refine Eventually.and (nhdsWithin_le_nhds <| (hw'.add continuous_const).abs.continuousAt
      |>.eventually (gt_mem_nhds (show |w' x + c| < c by simpa [hw'e x hx]))) ?_
    by_cases h1 : turnedMap φ c x = 1
    · exact (eventually_eventually_nhdsWithin.2 (hrim x hx h1)).mono fun y hy t _ _ => hy
    have hne : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
        φ y * (Circle.exp (2 * π * (-c + t * (w' y + c))) : ℂ) ≠ 1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hφ' := hφ.contMDiff.continuous
      have hcont : Continuous fun p : N × ℝ =>
          φ p.1 * (Circle.exp (2 * π * (-c + p.2 * (w' p.1 + c))) : ℂ) := by fun_prop
      refine hcont.continuousAt.eventually_ne ?_
      simpa [hw'e x hx, turnedMap] using h1
    exact mem_nhdsWithin_of_mem_nhds (hne.mono fun y hy t ht h => absurd h (hy t ht))
  set u : N → ℝ := fun x => -c + Real.smoothTransition (4 * P.height x / r - 1) * (w' x + c)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_const.add (((Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const r).sub contDiff_const)).contMDiff.comp
        P.isCompactSide.contMDiff).mul (hw's.add contMDiff_const))
  have hu0 : ∀ x, P.height x ≤ r / 4 → u x = -c := fun x hx => by
    have h : 4 * P.height x / r - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hr]
      linarith
    simp [u, Real.smoothTransition.zero_of_nonpos h]
  have hu1 : ∀ x, r / 2 ≤ P.height x → u x = w' x := fun x hx => by
    have h : 1 ≤ 4 * P.height x / r - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hr]
      linarith
    simp [u, Real.smoothTransition.one_of_one_le h]
  have hw'u : ∀ x ∈ P.side, P.height x < r → Sutured.turn φ u x = 1 ∨ χ' x = 1 →
      ∀ᶠ y in 𝓝[P.side] x, w' y = -c := fun x hx hxr h => h.elim
    ((hlow x hx hxr).2 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    fun h => (hlow x hx hxr).2 1 ⟨zero_le_one, le_rfl⟩ (by
      rw [← h, hχ'w x hx]
      ring_nf)
  have huc : ∀ y, w' y = -c → u y = -c := fun y hy => by simp [u, hy]
  have hsheet : P.sheet (Sutured.turn φ u) = P.sheet χ' := by
    ext x
    refine and_congr_right fun hx => ?_
    rcases lt_or_ge (P.height x) r with hxr | hxr
    · have h : w' x = -c → (Sutured.turn φ u x = 1 ↔ χ' x = 1) := fun h => by
        rw [hχ'w x hx, h, Sutured.turn, huc x h]
      exact ⟨fun h1 => (h ((hw'u x hx hxr (.inl h1)).self_of_nhdsWithin hx)).1 h1,
        fun h1 => (h ((hw'u x hx hxr (.inr h1)).self_of_nhdsWithin hx)).2 h1⟩
    · rw [hχ'w x hx, Sutured.turn, hu1 x (by linarith)]
  have hturn : ∀ x, r ≤ P.height x → Sutured.turn φ u =ᶠ[𝓝 x] χ' := fun x hxr => by
    filter_upwards [P.continuous_height.continuousAt.eventually
      (lt_mem_nhds (show r / 2 < P.height x by linarith))] with y hy
    rw [hχ'w y (show 0 ≤ P.height y by linarith), Sutured.turn, hu1 y hy.le]
  have hsh : P.IsSheet (Sutured.turn φ u) := by
    refine isSheet_of_eventuallyEq (contMDiff_mul_exp hφ.contMDiff (contMDiff_const.mul hu))
      (fun x hx => by
        rw [Sutured.turn, norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, one_mul]) fun x hx => ?_
    rcases lt_or_ge (P.height x) r with hxr | hxr
    · have h : ∀ᶠ y in 𝓝 x, u y = -c := by
        rcases lt_or_ge (P.height x) (r / 4) with h | h
        · exact (P.continuous_height.continuousAt.eventually (gt_mem_nhds h)).mono
            fun y hy => hu0 y hy.le
        · have hside : P.side ∈ 𝓝 x := (P.continuous_height.continuousAt.eventually
            (lt_mem_nhds (show 0 < P.height x by linarith))).mono fun y hy => le_of_lt hy
          exact (nhdsWithin_eq_nhds.2 hside ▸ hw'u x hx.1 hxr (.inl hx.2)).mono huc
      exact ⟨turnedMap φ c, hφc, h.mono fun y hy => by simp [Sutured.turn, turnedMap, hy]⟩
    · exact ⟨χ', hχ', hturn x hxr⟩
  have hone : ∀ x, φ x = 1 → ∀ k : ℤ, u x = k → Sutured.turn φ u x = 1 := fun x hx k hk => by
    rw [Sutured.turn, hx, hk, Circle.exp_two_pi_mul_int, Circle.coe_one, mul_one]
  obtain ⟨a, ha⟩ := hψ.exists_hasEulerChar hN
  obtain ⟨b, hb⟩ := hχφ.isSheet_left.exists_hasEulerChar hN
  refine ⟨u, c, r / 4, ⟨hc0, hcc₀⟩, by positivity, ⟨hu, hsh, hu0, fun x hx k hk => ?_,
    fun D hD hDφ hDP => ?_⟩, ?_, ?_⟩
  · have hxr : r ≤ P.height x := by
      by_contra! hlt
      have h1 : |u x + c| < c := by
        rw [show u x + c = _ from neg_add_cancel_comm _ _, abs_mul,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
          (hlow x hx.1 hlt).1
      rw [hk, abs_lt] at h1
      have h2 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      have h3 : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 0)
      omega
    have he := (hturn x hxr).trans (hχ'χ x hx.2)
    have hφd := (hφ.contMDiff_im x).mdifferentiableAt (n := ∞) (by simp)
    have hud := (hu x).mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
    have hT := (hasMFDerivAt_turn_im (A := A) (B := B)
      ((hφ.contMDiff x).mdifferentiableAt (by simp)) hx.2 hk hφd.hasMFDerivAt
        hud.hasMFDerivAt).congr_of_eventuallyEq (he.symm.mono fun y hy => congrArg Complex.im hy)
    intro p
    obtain ⟨z, hz⟩ := hχφ.regular x ⟨⟨hx.1, he.self_of_nhds.symm.trans (hone x hx.2 k hk)⟩, hx⟩
      (((show ℝ × ℝ from p).1 + 2 * π * (show ℝ × ℝ from p).2, (show ℝ × ℝ from p).1) : ℝ × ℝ)
    have e := (mfderiv_pair_apply hT.mdifferentiableAt hφd z).symm.trans hz
    have eA : A z = (show ℝ × ℝ from p).1 := congrArg Prod.snd e
    have eT : A z + 2 * π * B z = (show ℝ × ℝ from p).1 + 2 * π * (show ℝ × ℝ from p).2 :=
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hT.mfderiv).symm.trans
        (congrArg Prod.fst e)
    refine ⟨z, (mfderiv_pair_apply hφd hud z).trans (Prod.ext eA ?_)⟩
    rw [eA] at eT
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel eT)
  · by_contra! h
    refine hdisc D hD hDφ hDP fun z hz => ?_
    obtain ⟨k, hk⟩ := h z hz
    have hz' := hDφ (sphere_subset_closedBall hz)
    have h1 := hsheet.le ⟨hz'.1, hone _ hz'.2 k hk⟩
    exact ⟨hz'.1, (hχ'χ _ hz'.2).self_of_nhds.symm.trans h1.2⟩
  · rw [hsheet]
    exact hχfree.of_homeomorph e₂
  · rw [hsheet, (hb.of_homeomorph e₂).eulerCharacteristic_eq, ← hb.eulerCharacteristic_eq,
      ha.eulerCharacteristic_eq, ← (ha.of_homeomorph e₁).eulerCharacteristic_eq]
    exact hχle

end FurtherTheorems.ZeroSurgery
