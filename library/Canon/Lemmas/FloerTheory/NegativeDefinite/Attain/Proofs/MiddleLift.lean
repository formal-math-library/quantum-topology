/-
Lemmas only: the logarithm of a map to the circle along the middle circle of a twisted frame.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.StepSlope
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.Convex.Contractible

/-!
# The lift along the middle circle of a twisted frame

Let the coordinates of `G` be those of `F` turned `N` times by the step of width `W`, let `f` have
the logarithms `U` about the longitude of `F` and `V` about a parallel of the meridian, and push
`G` round a thin annulus.  Over the middle circle of the pushed frame, carried back by the push,
`f` has a logarithm that follows `2 π m N` times the step up to a bound free of `N`, `W`, the
width of the annulus and `ε`, and that is `U` exactly on the climbing half of the step.

## Main results

* `FloerTheory.NegativeDefinite.middleHeight_mem_Icc`: the middle height off the corners.
* `FloerTheory.NegativeDefinite.map_symm_middle`: the middle circle carried back by the push.
* `FloerTheory.NegativeDefinite.exists_middleLift`: the logarithm.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding
  Bruschlinsky

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Between the corners the middle height is within `ε` below the axis. -/
theorem middleHeight_mem_Icc {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {u : ℝ}
    (hu : u ∈ Icc ε (1 - ε)) : middleHeight hε hε' u ∈ Icc (-ε) 0 := by
  have hanti := (strictAnti_middleHeight hε hε').antitone
  refine ⟨?_, (hanti hu.1).trans ((hanti (by linarith : 3 / 10 * ε ≤ ε)).trans
    (middleHeight_three_tenths hε hε').le)⟩
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have hm := strictMono_squeeze hη hη' hε hε'
  -- beyond `-ε` the curve is within `ε` of the height one
  have hs : (squeezeHomeo hη hη' hε hε').symm (-ε) ≤ -(14 / 40) := by
    refine hm.le_iff_le.1 ?_
    rw [← squeezeHomeo_apply hη hη' hε hε', Homeomorph.apply_symm_apply,
      squeeze_of_abs_le hη hη' (m := 0) (by norm_num [abs_lt])]
    norm_num
    linarith
  have h1 : 1 - ε ≤ middleHeight hε hε' (-ε) := by
    refine le_trans ?_ (hm.monotone (show (26 / 40 : ℝ) ≤ 3 / 10 -
      (squeezeHomeo hη hη' hε hε').symm (-ε) by linarith))
    rw [squeeze_of_abs_le hη hη' (m := 1) (by norm_num [abs_lt])]
    norm_num
    linarith
  have h2 := diagonalHeight_add_intCast hη hη' hε hε' (3 / 10) (-ε) 1
  rw [Int.cast_one, show -ε + 1 = 1 - ε by ring] at h2
  exact le_trans (by linarith) ((le_of_eq h2.symm).trans (hanti hu.2))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F G : TriangleFrame S t} {a : ℕ} {w₀ ε : ℝ}

/-- **The middle circle carried back by the push.**  On one period the push moves it down by its
profile. -/
theorem map_symm_middle [T2Space S] (hP : IsPush G a w₀) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hεr : ε ≤ G.radius) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    hP.map.symm (G.torus (u, middleHeight hε hε' u)) =
      G.torus (u, middleHeight hε hε' u - pushTurns a (u / w₀ - 2)) := by
  have hw := hP.pos
  have hle := hP.le_radius
  have key : ∀ {x y : S}, hP.map y = x → hP.map.symm x = y := fun e => by
    rw [← e, hP.map.symm_apply_apply]
  rcases lt_or_ge |u| G.radius with h | h
  · refine key ?_
    rw [hP.map_torus h, sub_add_cancel]
  have hT : pushTurns a (u / w₀ - 2) = 0 := pushTurns_of_le a (by
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have : 3 ≤ u / w₀ := (le_div_iff₀ hw).2 (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : u / w₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hw.le
      rw [abs_of_nonpos (by linarith)]
      linarith)
  rw [hT, sub_zero]
  refine key ((hP.map_eventuallyEq fun p hp e => ?_).self_of_nhds)
  rw [pushBand_apply G w₀ (hp.trans (by norm_num))] at e
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  have hr := G.radius_lt
  obtain ⟨⟨k, hk⟩, -⟩ := G.torus_injective _ (mem_cross.2 (Or.inl ⟨0, by
      rw [Int.cast_zero, sub_zero, abs_lt]
      constructor <;> nlinarith⟩)) _
    (diagonalHeight_mem_cross (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (by norm_num)
      (by norm_num) hεr u) e
  dsimp only at hk
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have hk0 : k = 0 := by
    have h1 : |((k : ℤ) : ℝ)| < 1 := by
      rw [← hk, abs_lt]
      constructor <;> nlinarith
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |k| < 1)
  rw [hk0, Int.cast_zero, sub_eq_zero] at hk
  refine absurd h (not_le.2 ?_)
  rw [← hk, abs_lt]
  constructor <;> nlinarith

/-- **The lift along the middle circle.**  A map with the logarithms `U` and `V` has along the
middle circle of the pushed twisted frame, carried back by the push, a logarithm that follows the
twist up to a bound free of the twist and is `U` exactly on the climbing half. -/
theorem exists_middleLift [RiemannSurface S] {c W : ℝ} {N : ℤ}
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    (hW : 0 < W) (hGW : G.radius ≤ W / 4) (hP : IsPush G a w₀) (ha : 0 < a) {i : ℕ} (hi : i ≤ a)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hεw : ε ≤ w₀) (f : C(S, Circle)) {m : ℤ} {W₁ C : ℝ}
    {U V : ℝ × ℝ → ℝ} (hW₁ : |c| + W₁ < F.radius) (hWW : W ≤ W₁)
    (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
    (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
    (hUp : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * m)
    (hUb : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * m * x.1| ≤ C)
    (hVc : ContinuousOn V {x | |x.1 - c| ≤ W₁ ∧ |x.2| ≤ 1})
    (hVe : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → Circle.exp (V x) = f (F.torus x))
    (hVb : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → |V x| ≤ C)
    (hUV : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ W₁ → U x = V x) :
    ∃ H : C(ℝ, ℝ),
      (∀ s, Circle.exp (H s) =
        f (hP.map.symm ((hP.frame ha hi).middleSystem hε hε' (Fin.last t) (Circle.exp s)))) ∧
      (∀ u ∈ Ioc (-W) 0, H (2 * π * u) =
        U (middleHeight hε hε' u + c + N * Real.periodicStep 0 (2 * W) id u, -u)) ∧
      ∀ u : ℝ, |u| ≤ 1 / 2 → |H (2 * π * u) - 2 * π * m * N * Real.periodicStep 0 (2 * W) id u| ≤
        C + 2 * π * |(m : ℝ)| * (a + 2) := by
  have hw := hP.pos
  have hle := hP.le_radius
  have hW₁r : W₁ < 1 / 2 := by linarith [abs_nonneg c, F.radius_lt]
  have hW2 : W < 1 / 2 := hWW.trans_lt hW₁r
  have hc : |c| ≤ 1 / 2 := by linarith [F.radius_lt]
  have hεr : ε ≤ G.radius := by linarith
  set h := middleHeight hε hε'
  set st := Real.periodicStep 0 (2 * W) id
  have hhc : Continuous h := (contDiff_diagonalHeight _ _ hε hε' _).continuous
  have hstc : Continuous st := (contDiff_periodicStep_id hW hW2).continuous
  have hTc : Continuous fun u : ℝ => pushTurns a (u / w₀ - 2) :=
    (contDiff_pushTurns a).continuous.comp ((continuous_id.div_const _).sub continuous_const)
  have hstep : ∀ u : ℝ, |u| ≤ 1 / 2 → st u = Real.smoothStep (-W) W u := fun u hu => by
    simpa using periodicStep_id_eq hW hW2 0 (u := u) (by simpa using hu.trans (by linarith))
  have hadd : ∀ u : ℝ, h (u + 1) = h u - 1 := fun u => by
    rw [← Int.cast_one]
    exact diagonalHeight_add_intCast _ _ hε hε' _ u 1
  have hh : ∀ u : ℝ, |u| ≤ 1 / 2 → |h u| ≤ 1 := fun u hu => by
    have hanti := (strictAnti_middleHeight hε hε').antitone
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    have hhalf := middleHeight_mem_Icc hε hε' (u := 1 / 2)
      ⟨by linarith [G.radius_lt], by linarith [G.radius_lt]⟩
    have := hadd (-(1 / 2))
    norm_num at this
    rw [abs_le]
    exact ⟨le_trans (by linarith [hhalf.1]) (hanti u2),
      (hanti u1).trans (by linarith [hhalf.2])⟩
  have hs01 : ∀ lo hi x : ℝ, Real.smoothStep lo hi x ∈ Icc (0 : ℝ) 1 := fun lo hi x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hT : ∀ u, |pushTurns a (u / w₀ - 2)| ≤ a := fun u => by
    obtain ⟨p1, p2⟩ := hs01 (-(1 / 2)) 0 (u / w₀ - 2)
    obtain ⟨q1, q2⟩ := hs01 0 (1 / 2) (u / w₀ - 2)
    rw [pushTurns, abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg a) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hT0 : ∀ u : ℝ, u ≤ 0 ∨ W ≤ u → pushTurns a (u / w₀ - 2) = 0 := fun u hu => by
    refine pushTurns_of_le a ?_
    rcases hu with hu | hu
    · have : u / w₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hw.le
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : 3 ≤ u / w₀ := (le_div_iff₀ hw).2 (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
  -- whole periods of the first logarithm
  have hUz : ∀ (j : ℤ) (x : ℝ × ℝ), |x.2| ≤ W₁ → U (x.1 + j, x.2) = U x + 2 * π * m * j :=
    fun j x hx => by
    have hper : Periodic (fun r => U (r, x.2) - 2 * π * m * r) 1 := fun r => by
      simp only [hUp (r, x.2) hx]
      ring
    have := hper.int_mul j x.1
    simp only [mul_one] at this
    linarith
  -- the logarithm on the whole line
  have hper : ∀ u : ℝ, ∃ k : ℤ, h (u + 1) = h u + k := fun u => ⟨-1, by
    rw [hadd]
    push_cast
    ring⟩
  have hmid : ∀ s : ℝ, (hP.frame ha hi).middleSystem hε hε' (Fin.last t) (Circle.exp s) =
      G.torus (s / (2 * π), h (s / (2 * π))) := fun s => by
    show G.middleSystem hε hε' (Fin.last t) (Circle.exp s) = _
    simp only [TriangleFrame.middleSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (G.periodic_longitudeChart hper) s
  have hcross : ∀ u, (u, h u) ∈ cross G.radius := diagonalHeight_mem_cross
    (η := 1 / 8) (c := 3 / 10) _ _ hε hε' (by norm_num) (by norm_num) hεr
  have hGc : Continuous fun s : ℝ => G.torus (s / (2 * π), h (s / (2 * π))) :=
    continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := G.torus) (f := fun s : ℝ => (s / (2 * π), h (s / (2 * π))))
        (G.torus_isLocalDiffeomorphAt _ (hcross _)).contMDiffAt.continuousAt (by fun_prop)
  obtain ⟨H₀, hH₀⟩ := isNull_of_contractibleSpace
    (⟨fun s => f (hP.map.symm (G.torus (s / (2 * π), h (s / (2 * π))))),
      f.continuous.comp (hP.map.symm.continuous.comp hGc)⟩ : C(ℝ, Circle))
  have hb : ∀ u : ℝ, |u| ≤ 1 / 2 → Circle.exp (H₀ (2 * π * u)) =
      f (F.torus (h u - pushTurns a (u / w₀ - 2) + c + N * st u, -u)) := fun u hu => by
    rw [← hH₀]
    show f (hP.map.symm (G.torus (2 * π * u / (2 * π), h (2 * π * u / (2 * π))))) = _
    rw [mul_div_cancel_left₀ u Real.two_pi_pos.ne', map_symm_middle hP hε hε' hεr hu, htor]
  have hmem : ∀ u ∈ Icc (-W) W, |u| ≤ 1 / 2 ∧ |(-u)| ≤ W₁ := fun u hu => by
    rw [abs_neg]
    exact ⟨(abs_le.2 hu).trans hW2.le, (abs_le.2 hu).trans hWW⟩
  set g : ℝ → ℝ := fun u => U (h u - pushTurns a (u / w₀ - 2) + c + N * st u, -u)
  obtain ⟨k₀, hk₀⟩ := Circle.exp_eq_exp.1 ((hUe
    (h 0 - pushTurns a (0 / w₀ - 2) + c + N * st 0, -0) (by simpa using hW.le.trans hWW)).trans
    (hb 0 (by simp)).symm)
  set H : C(ℝ, ℝ) := ⟨fun s => H₀ s + k₀ * (2 * π), by fun_prop⟩ with hH
  have hHe : ∀ u : ℝ, |u| ≤ 1 / 2 → Circle.exp (H (2 * π * u)) =
      f (F.torus (h u - pushTurns a (u / w₀ - 2) + c + N * st u, -u)) := fun u hu => by
    simp only [hH, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one,
      hb u hu]
  have hgc : ContinuousOn g (Icc (-W) W) :=
    hUc.comp (by fun_prop) fun u hu => (hmem u hu).2
  -- on the climbing of the step it is `U`
  have hin : EqOn (fun u => H (2 * π * u)) g (Icc (-W) W) :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc (by fun_prop) hgc
      (fun u hu => (hHe u (hmem u hu).1).trans (hUe _ (hmem u hu).2).symm)
      (show (0 : ℝ) ∈ Icc (-W) W by constructor <;> linarith) (by
        simp only [hH, ContinuousMap.coe_mk, g]
        rw [hk₀, mul_zero])
  -- off it, on one side, it is `V` moved by whole turns
  have hout : ∀ (k n : ℤ) (I : Set ℝ) (u₀ : ℝ), IsPreconnected I → u₀ ∈ I → u₀ ∈ Icc (-W) W →
      (∀ u ∈ I, |u| ≤ 1 / 2 ∧ (u ≤ 0 ∨ W ≤ u) ∧ st u = n ∧ |h u - k| ≤ W₁) →
      ∀ u ∈ I, H (2 * π * u) = V (h u - k + c, -u) + 2 * π * m * (k + N * n) := by
    intro k n I u₀ hI hu₀ hu₀' hdata
    have hdom : ∀ u ∈ I, |(h u - k + c, -u).1 - c| ≤ W₁ ∧ |(h u - k + c, -u).2| ≤ 1 :=
      fun u hu => ⟨by simpa using (hdata u hu).2.2.2, by
        simp only [abs_neg]
        linarith [(hdata u hu).1]⟩
    refine Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hI (by fun_prop)
      ((hVc.comp (by fun_prop) hdom).add continuousOn_const) (fun u hu => ?_) hu₀ ?_
    · obtain ⟨hu2, hu0, hst, -⟩ := hdata u hu
      simp only [comp_apply, hHe u hu2, hT0 u hu0, hst, sub_zero, Circle.exp_add,
        hVe _ (hdom u hu).1 (hdom u hu).2]
      rw [show (2 * π * m * (k + N * n) : ℝ) = ((m * (k + N * n) : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, Circle.exp_int_mul_two_pi, mul_one]
      refine congrArg f (F.torus_eq_of_sub ⟨k + N * n, ?_⟩ ⟨0, by simp⟩)
      push_cast
      ring
    · obtain ⟨-, hu0, hst, hd⟩ := hdata u₀ hu₀
      have hy : |(h u₀ - k + c, -u₀).2| ≤ W₁ := (hmem u₀ hu₀').2
      rw [show H (2 * π * u₀) = g u₀ from hin hu₀', ← hUV _ (by simpa using hd) hy]
      simp only [g, hT0 u₀ hu0, hst, sub_zero]
      have := hUz (k + N * n) (h u₀ - k + c, -u₀) hy
      push_cast at this
      rw [← this]
      congr 2
      ring
  have hεW : ε ≤ W := by linarith
  have hright : ∀ u ∈ Icc W (1 / 2),
      |u| ≤ 1 / 2 ∧ (u ≤ 0 ∨ W ≤ u) ∧ st u = ((1 : ℤ) : ℝ) ∧ |h u - ((0 : ℤ) : ℝ)| ≤ W₁ :=
    fun u hu => by
    have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
    obtain ⟨h1, h2⟩ := middleHeight_mem_Icc hε hε' (u := u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨hu2, Or.inr hu.1, ?_, ?_⟩
    · rw [hstep u hu2, Real.smoothStep_of_ge (by linarith) hu.1, Int.cast_one]
    · rw [Int.cast_zero, sub_zero, abs_le]
      constructor <;> linarith
  have hleft : ∀ u ∈ Icc (-(1 / 2)) (-W),
      |u| ≤ 1 / 2 ∧ (u ≤ 0 ∨ W ≤ u) ∧ st u = ((0 : ℤ) : ℝ) ∧ |h u - ((1 : ℤ) : ℝ)| ≤ W₁ :=
    fun u hu => by
    have hu2 : |u| ≤ 1 / 2 := abs_le.2 ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨h1, h2⟩ : h (u + 1) ∈ Icc (-ε) 0 := middleHeight_mem_Icc hε hε'
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hadd] at h1 h2
    refine ⟨hu2, Or.inl (by linarith [hu.2]), ?_, ?_⟩
    · rw [hstep u hu2, Real.smoothStep_of_le (by linarith) hu.2, Int.cast_zero]
    · rw [Int.cast_one, abs_le]
      constructor <;> linarith
  have hC : 0 ≤ 2 * π * |(m : ℝ)| := by positivity
  refine ⟨H, fun s => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hmid]
    simp only [hH, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact (hH₀ s).symm
  · refine (hin ⟨hu.1.le, hu.2.trans hW.le⟩).trans ?_
    simp only [g, hT0 u (Or.inl hu.2), sub_zero]
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  rcases lt_or_ge u (-W) with hlo | hlo
  · have hd := hleft u ⟨u1, hlo.le⟩
    rw [hout 1 0 (Icc (-(1 / 2)) (-W)) (-W) isPreconnected_Icc ⟨by linarith, le_rfl⟩
      ⟨le_rfl, by linarith⟩ hleft u ⟨u1, hlo.le⟩, hd.2.2.1]
    have hV := hVb (h u - ((1 : ℤ) : ℝ) + c, -u) (by simpa using hd.2.2.2)
      (by simpa using hu.trans (by norm_num))
    rw [show ∀ y : ℝ, y + 2 * π * m * (((1 : ℤ) : ℝ) + N * ((0 : ℤ) : ℝ)) -
      2 * π * m * N * ((0 : ℤ) : ℝ) = y + 2 * π * m from fun y => by push_cast; ring]
    refine (abs_add_le _ _).trans (add_le_add hV ?_)
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_right hC (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  rcases lt_or_ge W u with hhi | hhi
  · have hd := hright u ⟨hhi.le, u2⟩
    rw [hout 0 1 (Icc W (1 / 2)) W isPreconnected_Icc ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩ hright u ⟨hhi.le, u2⟩, hd.2.2.1]
    have hV := hVb (h u - ((0 : ℤ) : ℝ) + c, -u) (by simpa using hd.2.2.2)
      (by simpa using hu.trans (by norm_num))
    rw [show ∀ y : ℝ, y + 2 * π * m * (((0 : ℤ) : ℝ) + N * ((1 : ℤ) : ℝ)) -
      2 * π * m * N * ((1 : ℤ) : ℝ) = y from fun y => by push_cast; ring]
    exact hV.trans (le_add_of_nonneg_right (mul_nonneg hC (by positivity)))
  rw [show H (2 * π * u) = g u from hin ⟨hlo, hhi⟩]
  set y := h u - pushTurns a (u / w₀ - 2) + c with hy
  have hU := hUb (y + N * st u, -u) (hmem u ⟨hlo, hhi⟩).2
  simp only [g, ← hy]
  rw [show U (y + N * st u, -u) - 2 * π * m * N * st u =
    (U (y + N * st u, -u) - 2 * π * m * (y + N * st u)) + 2 * π * m * y by ring]
  refine (abs_add_le _ _).trans (add_le_add hU ?_)
  rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc |y| ≤ |h u| + |pushTurns a (u / w₀ - 2)| + |c| := by
        rw [hy]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ a + 2 := by linarith [hh u hu, hT u]

end FloerTheory.NegativeDefinite

end
