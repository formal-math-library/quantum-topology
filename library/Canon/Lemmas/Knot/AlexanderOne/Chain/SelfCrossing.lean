/-
The self-crossings of a movie counted by the linking numbers of its ends with push-offs.
-/
import Canon.Lemmas.Analysis.ImmersionOpen
import Canon.Lemmas.Knot.AlexanderOne.Chain.Crossing
import Canon.Lemmas.Knot.FramedTwist
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Self-crossings of a movie

Let `F` be a smooth movie of closed curves and `N` a field nowhere parallel to their velocities.
For small nonzero `δ` the crossings of `F` and `F + δ N` correspond, with signs, to the crossings
of `F` with itself at two different angles.  Hence the signs of the latter add up to the change of
the linking number of the curves with their push-offs.

## Main definitions

* `Knot.AlexanderOne.Chain.selfCrossings`

## Main results

* `Knot.AlexanderOne.Chain.exists_local_zero_section`
* `Knot.AlexanderOne.Chain.finite_selfCrossings`
* `Knot.AlexanderOne.Chain.eventually_sum_selfCrossings`
-/

open scoped ContDiff Topology
open Set Real Function Filter Module

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- Near a regular zero of a member of a family the zeros of the members are one continuous
section. -/
theorem exists_local_zero_section {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : P → V → W} {v : P}
    {z : V} (hf : ContDiffAt ℝ 1 (uncurry f) (v, z)) (h0 : f v z = 0)
    (hinj : Injective (fderiv ℝ (f v) z)) (hdim : finrank ℝ V = finrank ℝ W) :
    ∃ ψ : P → V, ψ v = z ∧ ContinuousAt ψ v ∧ (∀ᶠ x in 𝓝 v, f x (ψ x) = 0) ∧
      ∀ᶠ w in 𝓝 (v, z), f w.1 w.2 = 0 → ψ w.1 = w.2 := by
  have hs := hf.hasStrictFDerivAt one_ne_zero
  set L := (fderiv ℝ (uncurry f) (v, z)).comp (ContinuousLinearMap.inr ℝ P V)
  have hL : fderiv ℝ (f v) z = L :=
    ImmersionOpen.fderiv_eq_comp_inr (hf.differentiableAt one_ne_zero)
  rw [hL] at hinj
  have hinv : L.IsInvertible := ⟨(LinearEquiv.ofBijective (L : V →ₗ[ℝ] W)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
      ).toContinuousLinearEquiv, by ext; rfl⟩
  refine ⟨hs.implicitFunctionOfProdDomain hinv, ?_, ?_, ?_, ?_⟩
  · exact ((hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds).1 rfl
  · exact (hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).continuousAt
  · filter_upwards [hs.eventually_apply_implicitFunctionOfProdDomain hinv] with x hx
    exact hx.trans h0
  · filter_upwards [hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv] with w hw h
    exact hw.1 (h.trans h0.symm)

/-- The crossings of a movie with itself at two different angles. -/
def selfCrossings (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (p q : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x ∈ crossings F F p q | x.2.1 ≠ x.2.2}

variable {F N : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {p q : ℝ}

/-- The movie pushed `δ` times along the field. -/
def pushed (F N : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (δ c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  F c t + δ • N c t

/-- Two angles in one period are equal modulo `2π` only if equal. -/
theorem eq_of_angle_eq_of_mem_Ico {s t : ℝ} (hs : s ∈ Ico 0 (2 * π)) (ht : t ∈ Ico 0 (2 * π))
    (h : (s : Real.Angle) = t) : s = t := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < k := by
      by_contra h1
      push Not at h1
      nlinarith [hs.1, ht.2, pi_pos]
    have h2 : (k : ℝ) < 1 := by
      by_contra h2
      push Not at h2
      nlinarith [hs.2, ht.1, pi_pos]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0] at hk
  simp at hk
  linarith

/-- A movie with a transverse field meets its small push-offs only at different angles. -/
theorem eventually_eq_of_pushed_eq (hF : ContDiff ℝ ∞ (uncurry F))
    (hN : ContDiff ℝ ∞ (uncurry N)) {c t : ℝ} (h : cross (deriv (F c) t) (N c t) ≠ 0) :
    ∀ᶠ w : ℝ × ℝ × ℝ × ℝ in 𝓝 (c, t, t, 0),
      F w.1 w.2.1 = pushed F N w.2.2.2 w.1 w.2.2.1 → w.2.1 = w.2.2.1 ∧ w.2.2.2 = 0 := by
  set K : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun c y => pushed F N y.2 c y.1
  have hK : ContDiff ℝ ∞ (uncurry K) :=
    (hF.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      ((contDiff_snd.comp contDiff_snd).smul
        (hN.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
  have hsl : ∀ (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ (uncurry G) →
      Differentiable ℝ (G c) := fun G hG =>
    (hG.differentiable (by simp)).comp ((differentiable_const c).prodMk differentiable_id)
  have hd : HasFDerivAt (K c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (F c) t) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N c t)) (t, 0) := by
    have h1 := (hsl F hF t).hasDerivAt.hasFDerivAt.comp (f := fun y : ℝ × ℝ => y.1) (t, 0)
      hasFDerivAt_fst
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℝ))).smul
      ((hsl N hN t).hasDerivAt.hasFDerivAt.comp (f := fun y : ℝ × ℝ => y.1) (t, 0)
        hasFDerivAt_fst)
    refine (h1.add h2).congr_fderiv ?_
    ext <;> simp
  have hinj : Injective (fderiv ℝ (K c) (t, 0)) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    simp at hy
    have e1 := congrArg (fun v => cross v (N c t)) hy
    have e2 := congrArg (fun v => cross (deriv (F c) t) v) hy
    have hz : ∀ v : EuclideanSpace ℝ (Fin 3), cross 0 v = 0 ∧ cross v 0 = 0 := fun v =>
      ⟨by ext i; fin_cases i <;> simp [cross], by ext i; fin_cases i <;> simp [cross]⟩
    have el : ∀ (a b : ℝ) (x z w : EuclideanSpace ℝ (Fin 3)),
        cross (a • x + b • z) w = a • cross x w + b • cross z w := fun a b x z w => by
      ext i; fin_cases i <;> simp [cross] <;> ring
    simp only [el, cross_self, smul_zero, add_zero, hz] at e1
    simp only [cross_add_smul, cross_self, smul_zero, zero_add, hz] at e2
    exact Prod.ext ((smul_eq_zero.1 e1).resolve_right h) ((smul_eq_zero.1 e2).resolve_right h)
  have key := ImmersionOpen.eventually_eq_of_injective_fderiv
    (hK.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hinj
  have hmap : ContinuousAt
      (fun w : ℝ × ℝ × ℝ × ℝ => (w.1, (w.2.1, (0 : ℝ)), (w.2.2.1, w.2.2.2))) (c, t, t, 0) := by
    fun_prop
  filter_upwards [hmap.eventually key] with w hw he
  have := hw (by simpa [K, pushed] using he)
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.symm⟩

/-- The separation from the push-offs depends smoothly on the push. -/
theorem contDiff_separation_pushed (hF : ContDiff ℝ ∞ (uncurry F))
    (hN : ContDiff ℝ ∞ (uncurry N)) :
    ContDiff ℝ ∞ (uncurry fun δ => separation F (pushed F N δ)) :=
  (hF.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).sub
    ((hF.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).add
      (contDiff_fst.smul (hN.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))

/-- A pushed movie is smooth. -/
theorem contDiff_pushed (hF : ContDiff ℝ ∞ (uncurry F)) (hN : ContDiff ℝ ∞ (uncurry N)) (δ : ℝ) :
    ContDiff ℝ ∞ (uncurry (pushed F N δ)) :=
  hF.add (hN.const_smul δ)

/-- The zero push. -/
theorem pushed_zero : pushed F N 0 = F := by
  funext c t
  simp [pushed]

/-- The crossing determinant with the push-offs is continuous. -/
theorem continuous_crossingDet_pushed (hF : ContDiff ℝ ∞ (uncurry F))
    (hN : ContDiff ℝ ∞ (uncurry N)) :
    Continuous fun w : ℝ × ℝ × ℝ × ℝ => crossingDet F (pushed F N w.1) w.2 := by
  have hG : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => pushed F N w.1 w.2.1 w.2.2 :=
    (hF.comp contDiff_snd).add (contDiff_fst.smul (hN.comp contDiff_snd))
  have e1 : ∀ c t : ℝ, deriv (F c) t = fderiv ℝ (uncurry F) (c, t) (0, 1) := fun c t =>
    ((hF.differentiable (by simp) (c, t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (c, u)) t
      ((hasDerivAt_const t c).prodMk (hasDerivAt_id t))).deriv
  have e2 : ∀ c t : ℝ, deriv (fun u => F u t) c = fderiv ℝ (uncurry F) (c, t) (1, 0) := fun c t =>
    ((hF.differentiable (by simp) (c, t)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, t)) c
      ((hasDerivAt_id c).prodMk (hasDerivAt_const c t))).deriv
  have e3 : ∀ δ c t : ℝ, deriv (pushed F N δ c) t =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ => pushed F N w.1 w.2.1 w.2.2) (δ, c, t) (0, 0, 1) :=
    fun δ c t => ((hG.differentiable (by simp) (δ, c, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (δ, c, u)) t
      ((hasDerivAt_const t δ).prodMk ((hasDerivAt_const t c).prodMk (hasDerivAt_id t)))).deriv
  have e4 : ∀ δ c t : ℝ, deriv (fun u => pushed F N δ u t) c =
      fderiv ℝ (fun w : ℝ × ℝ × ℝ => pushed F N w.1 w.2.1 w.2.2) (δ, c, t) (0, 1, 0) :=
    fun δ c t => ((hG.differentiable (by simp) (δ, c, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (δ, u, t)) c
      ((hasDerivAt_const c δ).prodMk ((hasDerivAt_id c).prodMk (hasDerivAt_const c t)))).deriv
  have hdF : Continuous (fderiv ℝ (uncurry F)) := hF.continuous_fderiv (by simp)
  have hdG : Continuous (fderiv ℝ fun w : ℝ × ℝ × ℝ => pushed F N w.1 w.2.1 w.2.2) :=
    hG.continuous_fderiv (by simp)
  simp only [crossingDet, tripleProduct, e1, e2, e3, e4]
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Self-crossings are regular in finite number. -/
theorem finite_selfCrossings (hF : ContDiff ℝ ∞ (uncurry F)) (hN : ContDiff ℝ ∞ (uncurry N))
    (hpF : ∀ u, Periodic (F u) (2 * π))
    (hcross : ∀ c ∈ Icc p q, ∀ t, cross (deriv (F c) t) (N c t) ≠ 0)
    (hreg : ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc p q → (x.2.1 : Real.Angle) ≠ x.2.2 →
      F x.1 x.2.1 = F x.1 x.2.2 → crossingDet F F x ≠ 0) :
    (selfCrossings F p q).Finite := by
  have hc : Continuous (separation F F) := by
    have := (contDiff_separation_pushed hF hN).continuous.comp
      (Continuous.prodMk (continuous_const (y := (0 : ℝ))) continuous_id)
    simpa [pushed_zero, Function.comp_def] using this
  -- by compactness it suffices that each point of the box has a neighbourhood with at most one
  set K := Icc p q ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, (U ∩ selfCrossings F p q).Subsingleton := fun x hx => by
    by_cases hz : F x.1 x.2.1 = F x.1 x.2.2
    · by_cases ha : (x.2.1 : Real.Angle) = x.2.2
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
        have hev := eventually_eq_of_pushed_eq hF hN (hcross x.1 hx.1 x.2.2)
        have hm : ContinuousAt
            (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - k * (2 * π), y.2.2, (0 : ℝ))) x := by fun_prop
        have hm0 : (x.1, x.2.1 - k * (2 * π), x.2.2, (0 : ℝ)) = (x.1, x.2.2, x.2.2, 0) := by
          rw [show x.2.1 - k * (2 * π) = x.2.2 by linarith]
        refine ⟨_, hm.eventually (hm0 ▸ hev), fun y hy => absurd hy fun ⟨hyU, hyS⟩ => ?_⟩
        refine hyS.2 (eq_of_angle_eq_of_mem_Ico hyS.1.2.1 hyS.1.2.2.1 ?_)
        have := (hyU (by rw [pushed_zero, (hpF y.1).sub_int_mul_eq k]; exact hyS.1.2.2.2)).1
        exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by simp only at this; linarith⟩
      · have hinj := (crossingDet_ne_zero_iff hF hF x).1 (hreg x hx.1 ha hz)
        obtain ⟨ψ, -, -, -, hu⟩ := exists_local_zero_section
          (f := fun δ => separation F (pushed F N δ)) (v := (0 : ℝ)) (z := x)
          ((contDiff_separation_pushed hF hN).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (by simp [separation, pushed_zero, hz]) (by simpa [pushed_zero] using hinj) (by simp)
        have hm : ContinuousAt (fun y : ℝ × ℝ × ℝ => ((0 : ℝ), y)) x := by fun_prop
        refine ⟨_, hm.eventually hu, fun y hy y' hy' => ?_⟩
        exact (hy.1 (by simpa [separation, pushed_zero, sub_eq_zero] using hy.2.1.2.2.2)).symm.trans
          (hy'.1 (by simpa [separation, pushed_zero, sub_eq_zero] using hy'.2.1.2.2.2))
    · exact ⟨_, hc.continuousAt.eventually_ne (show separation F F x ≠ 0 from sub_ne_zero.2 hz),
        fun y hy => absurd (sub_eq_zero.2 hy.2.1.2.2.2) hy.1⟩
  choose! U hU hsub using hloc
  obtain ⟨T, hT, hcov⟩ := hK.elim_nhds_subcover U hU
  refine (T.finite_toSet.biUnion fun x hx => (hsub x (hT x hx)).finite).subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov (show y ∈ K from
    ⟨hy.1.1, Ico_subset_Icc_self hy.1.2.1, Ico_subset_Icc_self hy.1.2.2.1⟩))
  exact mem_biUnion hx ⟨hyx, hy⟩

/-- The representative in one period. -/
def reduceAngle (t : ℝ) : ℝ := toIcoMod two_pi_pos 0 t

/-- It lies in one period. -/
theorem reduceAngle_mem (t : ℝ) : reduceAngle t ∈ Ico 0 (2 * π) := by
  simpa [reduceAngle] using toIcoMod_mem_Ico two_pi_pos 0 t

/-- It differs by a multiple of `2π`. -/
theorem exists_reduceAngle (t : ℝ) : ∃ k : ℤ, reduceAngle t = t + k * (2 * π) :=
  ⟨-toIcoDiv two_pi_pos 0 t, by
    rw [reduceAngle, toIcoMod, zsmul_eq_mul]; push_cast; ring⟩

/-- Crossing determinants are periodic in both angles. -/
theorem crossingDet_add_int_mul {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hpF : ∀ u, Periodic (F u) (2 * π)) (hpG : ∀ u, Periodic (G u) (2 * π)) (c s t : ℝ) (m n : ℤ) :
    crossingDet F G (c, s + m * (2 * π), t + n * (2 * π)) = crossingDet F G (c, s, t) := by
  have hd : ∀ (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (_ : ∀ u, Periodic (H u) (2 * π)) (x : ℝ)
      (k : ℤ), deriv (H c) (x + k * (2 * π)) = deriv (H c) x ∧
        (fun u => H u (x + k * (2 * π))) = fun u => H u x := fun H hH x k => by
    refine ⟨?_, funext fun u => (hH u).int_mul k x⟩
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f x) (funext fun y => (hH c).int_mul k y)
  simp only [crossingDet, (hd F hpF s m).1, (hd F hpF s m).2, (hd G hpG t n).1, (hd G hpG t n).2]

/-- **Self-crossings are counted by the push-offs of the ends.** -/
theorem eventually_sum_selfCrossings (hF : ContDiff ℝ ∞ (uncurry F))
    (hN : ContDiff ℝ ∞ (uncurry N)) (hpF : ∀ u, Periodic (F u) (2 * π))
    (hpN : ∀ u, Periodic (N u) (2 * π)) (hpq : p ≤ q)
    (hcross : ∀ c ∈ Icc p q, ∀ t, cross (deriv (F c) t) (N c t) ≠ 0)
    (hend : ∀ s t : ℝ, (s : Real.Angle) ≠ t → F p s ≠ F p t ∧ F q s ≠ F q t)
    (hreg : ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc p q → (x.2.1 : Real.Angle) ≠ x.2.2 →
      F x.1 x.2.1 = F x.1 x.2.2 → crossingDet F F x ≠ 0) {S : Finset (ℝ × ℝ × ℝ)}
    (hS : ∀ x, x ∈ S ↔ x ∈ selfCrossings F p q) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∑ x ∈ S, crossingSign F F x =
      curveLinkingNumber (F q) (pushed F N δ q) - curveLinkingNumber (F p) (pushed F N δ p) := by
  classical
  have hang : ∀ z ∈ S, (z.2.1 : Real.Angle) ≠ z.2.2 := fun z hz h =>
    ((hS z).1 hz).2 (eq_of_angle_eq_of_mem_Ico ((hS z).1 hz).1.2.1 ((hS z).1 hz).1.2.2.1 h)
  have hmid : ∀ z ∈ S, z.1 ∈ Ioo p q := fun z hz => by
    obtain ⟨h1, -, -, h4⟩ := ((hS z).1 hz).1
    refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
    · rintro rfl; exact (hend _ _ (hang z hz)).1 h4
    · intro h; exact (hend _ _ (hang z hz)).2 (h ▸ h4)
  have hregS : ∀ z ∈ S, crossingDet F F z ≠ 0 := fun z hz =>
    hreg z ((hS z).1 hz).1.1 (hang z hz) ((hS z).1 hz).1.2.2.2
  have hsec : ∀ z ∈ S, ∃ ψ : ℝ → ℝ × ℝ × ℝ, ψ 0 = z ∧ ContinuousAt ψ 0 ∧
      (∀ᶠ δ in 𝓝 0, separation F (pushed F N δ) (ψ δ) = 0) ∧
      ∀ᶠ w in 𝓝 ((0 : ℝ), z), separation F (pushed F N w.1) w.2 = 0 → ψ w.1 = w.2 := fun z hz =>
    exists_local_zero_section (f := fun δ => separation F (pushed F N δ)) (z := z)
      ((contDiff_separation_pushed hF hN).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (by simp [separation, pushed_zero, ((hS z).1 hz).1.2.2.2])
      (by simpa [pushed_zero] using (crossingDet_ne_zero_iff hF hF z).1 (hregS z hz)) (by simp)
  choose! ψ hψ0 hψc hψz hψu using hsec
  set cls : ℝ × ℝ × ℝ → ℝ × Real.Angle × Real.Angle := fun y => (y.1, ↑y.2.1, ↑y.2.2) with hcls
  set Box := Icc p q ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))
  have hcover : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ Box, separation F (pushed F N δ) y = 0 → δ ≠ 0 →
      ∃ z ∈ S, cls y = cls (ψ z δ) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hz : F x.1 x.2.1 = F x.1 x.2.2
    · by_cases ha : (x.2.1 : Real.Angle) = x.2.2
      · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
        have hev := eventually_eq_of_pushed_eq hF hN (hcross x.1 hx.1 x.2.2)
        have hm : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ =>
            (w.2.1, w.2.2.1 - k * (2 * π), w.2.2.2, w.1)) ((0 : ℝ), x) := by fun_prop
        have hm0 : (x.1, x.2.1 - k * (2 * π), x.2.2, (0 : ℝ)) = (x.1, x.2.2, x.2.2, 0) := by
          rw [show x.2.1 - k * (2 * π) = x.2.2 by linarith]
        filter_upwards [hm.eventually (hm0 ▸ hev)] with w hw hsep hne
        exact absurd (hw (by rw [(hpF _).sub_int_mul_eq k]; exact sub_eq_zero.1 hsep)).2 hne
      · obtain ⟨z, hz', hzc, ⟨m, hm⟩, n, hn⟩ := exists_mem_crossings hpF hpF hx.1 hz
        have hzne : z.2.1 ≠ z.2.2 := fun h => ha
          (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m - n, by rw [hm, hn, h]; push_cast; ring⟩)
        have hzS : z ∈ S := (hS z).2 ⟨hz', hzne⟩
        have hmap : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ =>
            (w.1, (w.2.1, w.2.2.1 - m * (2 * π), w.2.2.2 - n * (2 * π)))) ((0 : ℝ), x) := by
          fun_prop
        have hm0 : ((0 : ℝ), (x.1, x.2.1 - m * (2 * π), x.2.2 - n * (2 * π))) = (0, z) := by
          rw [hm, hn, ← hzc]
          simp
        filter_upwards [hmap.eventually (hm0 ▸ hψu z hzS)] with w hw hsep _
        refine ⟨z, hzS, ?_⟩
        have := hw (by
          simp only [separation, pushed, (hpF _).sub_int_mul_eq, (hpN _).sub_int_mul_eq] at hsep ⊢
          exact hsep)
        rw [this]
        simp only [hcls, Prod.mk.injEq, true_and]
        exact ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by ring⟩,
          Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n, by ring⟩⟩
    · have hcont : Continuous fun w : ℝ × ℝ × ℝ × ℝ => separation F (pushed F N w.1) w.2 :=
        (contDiff_separation_pushed hF hN).continuous
      filter_upwards [hcont.continuousAt.eventually_ne (x := ((0 : ℝ), x)) (y := 0)
        (by simpa [separation, pushed_zero, sub_eq_zero] using hz)] with w hw hsep
      exact absurd hsep hw
  have hclsc : Continuous cls := continuous_fst.prodMk
    ((Real.Angle.continuous_coe.comp (continuous_fst.comp continuous_snd)).prodMk
      (Real.Angle.continuous_coe.comp (continuous_snd.comp continuous_snd)))
  have hgood : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ S, (ψ z δ).1 ∈ Ioo p q ∧
      separation F (pushed F N δ) (ψ z δ) = 0 ∧ crossingDet F (pushed F N δ) (ψ z δ) ≠ 0 ∧
      crossingSign F (pushed F N δ) (ψ z δ) = crossingSign F F z ∧
      ∀ z' ∈ S, z' ≠ z → cls (ψ z δ) ≠ cls (ψ z' δ) := by
    rw [eventually_all_finset]
    intro z hz
    have hcd : ContinuousAt (fun δ => crossingDet F (pushed F N δ) (ψ z δ)) 0 :=
      (continuous_crossingDet_pushed hF hN).continuousAt.comp
        (f := fun δ => (δ, ψ z δ)) (continuousAt_id.prodMk (hψc z hz))
    have h0 : crossingDet F (pushed F N 0) (ψ z 0) = crossingDet F F z := by
      rw [hψ0 z hz, pushed_zero]
    have hsgn : ∀ᶠ δ in 𝓝 (0 : ℝ), crossingSign F (pushed F N δ) (ψ z δ) = crossingSign F F z := by
      rcases lt_or_gt_of_ne (hregS z hz) with h | h
      · filter_upwards [hcd.eventually (eventually_lt_nhds (h0 ▸ h))] with δ hδ
        simp [crossingSign, not_lt.2 hδ.le, not_lt.2 h.le]
      · filter_upwards [hcd.eventually (eventually_gt_nhds (h0 ▸ h))] with δ hδ
        simp [crossingSign, hδ, h]
    have hdis : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z' ∈ S, z' ≠ z → cls (ψ z δ) ≠ cls (ψ z' δ) := by
      rw [eventually_all_finset]
      intro z' hz'
      by_cases hzz : z' = z
      · exact Eventually.of_forall fun _ h => absurd hzz h
      · have hne : cls (ψ z 0) ≠ cls (ψ z' 0) := fun h => by
          rw [hψ0 z hz, hψ0 z' hz'] at h
          simp only [hcls, Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          exact hzz (Prod.ext h1.symm (Prod.ext (eq_of_angle_eq_of_mem_Ico
            ((hS z').1 hz').1.2.1 ((hS z).1 hz).1.2.1 h2.symm) (eq_of_angle_eq_of_mem_Ico
            ((hS z').1 hz').1.2.2.1 ((hS z).1 hz).1.2.2.1 h3.symm)))
        have hc1 := hclsc.continuousAt.comp (hψc z hz)
        have hc2 := hclsc.continuousAt.comp (hψc z' hz')
        filter_upwards [(hc1.prodMk hc2).eventually
          ((isClosed_diagonal.isOpen_compl).mem_nhds hne)] with δ hδ _ using hδ
    filter_upwards [hψz z hz, hcd.eventually_ne (h0 ▸ hregS z hz), hsgn, hdis,
      ((continuous_fst.continuousAt.comp (hψc z hz)).eventually_mem
        (Ioo_mem_nhds (by rw [Function.comp_apply, hψ0 z hz]; exact (hmid z hz).1)
          (by rw [Function.comp_apply, hψ0 z hz]; exact (hmid z hz).2)))]
      with δ h1 h2 h3 h4 h5 using ⟨h5, h1, h2, h3, h4⟩
  filter_upwards [nhdsWithin_le_nhds hcover, nhdsWithin_le_nhds hgood, self_mem_nhdsWithin]
    with δ hcov hg hδ
  set φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    ((ψ z δ).1, reduceAngle (ψ z δ).2.1, reduceAngle (ψ z δ).2.2) with hφ
  have hclsφ : ∀ z, cls (φ z) = cls (ψ z δ) := fun z => by
    obtain ⟨m, hm⟩ := exists_reduceAngle (ψ z δ).2.1
    obtain ⟨n, hn⟩ := exists_reduceAngle (ψ z δ).2.2
    simp only [hcls, hφ, Prod.mk.injEq, true_and]
    exact ⟨Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by rw [hm]; ring⟩,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n, by rw [hn]; ring⟩⟩
  have hpP : ∀ u, Periodic (pushed F N δ u) (2 * π) := fun u t => by
    simp [pushed, hpF u t, hpN u t]
  have hdet : ∀ z, crossingDet F (pushed F N δ) (φ z) = crossingDet F (pushed F N δ) (ψ z δ) :=
    fun z => by
      obtain ⟨m, hm⟩ := exists_reduceAngle (ψ z δ).2.1
      obtain ⟨n, hn⟩ := exists_reduceAngle (ψ z δ).2.2
      simp only [hφ, hm, hn]
      exact crossingDet_add_int_mul hpF hpP _ _ _ m n
  have hmem : ∀ y, y ∈ S.image φ ↔ y ∈ crossings F (pushed F N δ) p q := fun y => by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, -, -, -⟩ := hg z hz
      obtain ⟨m, hm⟩ := exists_reduceAngle (ψ z δ).2.1
      obtain ⟨n, hn⟩ := exists_reduceAngle (ψ z δ).2.2
      refine ⟨Ioo_subset_Icc_self h1, reduceAngle_mem _, reduceAngle_mem _, ?_⟩
      simp only [hφ, hm, hn, (hpF _).int_mul m _, (hpP _).int_mul n _]
      exact sub_eq_zero.1 h2
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨z, hz, hcl⟩ := hcov y
        ⟨h1, Ico_subset_Icc_self h2, Ico_subset_Icc_self h3⟩ (sub_eq_zero.2 h4) hδ
      refine ⟨z, hz, ?_⟩
      rw [← hclsφ] at hcl
      simp only [hcls, Prod.mk.injEq] at hcl
      obtain ⟨e1, e2, e3⟩ := hcl
      exact Prod.ext e1.symm (Prod.ext (eq_of_angle_eq_of_mem_Ico (reduceAngle_mem _) h2 e2.symm)
        (eq_of_angle_eq_of_mem_Ico (reduceAngle_mem _) h3 e3.symm))
  have hinj : Set.InjOn φ S := fun z hz z' hz' h => by
    by_contra hne
    exact (hg z hz).2.2.2.2 z' hz' (Ne.symm hne) (by rw [← hclsφ, ← hclsφ, h])
  have hdisj : ∀ u ∈ ({p, q} : Set ℝ), ∀ s t, F u s ≠ pushed F N δ u t := fun u hu s t h => by
    obtain ⟨y, hy, hyu, -⟩ := exists_mem_crossings (p := p) (q := q) hpF hpP
      (by rcases hu with rfl | rfl; exacts [left_mem_Icc.2 hpq, right_mem_Icc.2 hpq]) h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ((hmem y).2 hy)
    obtain ⟨h5, -⟩ := hg z hz
    rcases hu with rfl | rfl <;> simp only [hφ] at hyu
    · exact h5.1.ne' hyu
    · exact h5.2.ne hyu
  rw [← sum_crossingSign hF (contDiff_pushed hF hN δ) hpF hpP hpq
    (hdisj p (Or.inl rfl)) (hdisj q (Or.inr rfl)) hmem (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [hdet]
      exact (hg z hz).2.2.1),
    Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← (hg z hz).2.2.2.1]
  simp only [crossingSign, hdet]

end Knot.AlexanderOne.Chain
