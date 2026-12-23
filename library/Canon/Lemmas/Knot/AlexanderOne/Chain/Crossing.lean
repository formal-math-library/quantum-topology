/-
Counting the crossings of two moving closed curves by linking numbers.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingJump

/-!
# Crossings of two movies of closed curves

Two smooth movies `F`, `G` of closed curves of `ℝ³` are disjoint at the ends of an interval of
time, and at each crossing in between the two velocities and the velocity of separation are
linearly independent.  Then there are only finitely many crossings, and their signs add up to the
change of the linking number.

## Main definitions

* `Knot.AlexanderOne.Chain.separation`, `Knot.AlexanderOne.Chain.crossings`,
  `Knot.AlexanderOne.Chain.crossingSign`

## Main results

* `Knot.AlexanderOne.Chain.finite_crossings`
* `Knot.AlexanderOne.Chain.sum_crossingSign`
-/

open scoped ContDiff Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- A triple of vectors with nonzero triple product is linearly independent. -/
theorem eq_zero_of_tripleProduct_ne_zero {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : tripleProduct x y z ≠ 0) {a b c : ℝ} (he : a • x + b • y + c • z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1 e2
  rw [tripleProduct, Matrix.det_fin_three] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  refine ⟨(mul_eq_zero.1 ?_).resolve_right h, (mul_eq_zero.1 ?_).resolve_right h,
    (mul_eq_zero.1 ?_).resolve_right h⟩
  · linear_combination (y 1 * z 2 - y 2 * z 1) * e0 + (y 2 * z 0 - y 0 * z 2) * e1 +
      (y 0 * z 1 - y 1 * z 0) * e2
  · linear_combination (x 2 * z 1 - x 1 * z 2) * e0 + (x 0 * z 2 - x 2 * z 0) * e1 +
      (x 1 * z 0 - x 0 * z 1) * e2
  · linear_combination (x 1 * y 2 - x 2 * y 1) * e0 + (x 2 * y 0 - x 0 * y 2) * e1 +
      (x 0 * y 1 - x 1 * y 0) * e2

/-- A linearly independent triple of vectors has nonzero triple product. -/
theorem tripleProduct_ne_zero_of_forall {x y z : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ a b c : ℝ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    tripleProduct x y z ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  obtain ⟨ha, hb, hc⟩ := h (v 0) (v 1) (v 2) (by
    ext i
    have hi := congrFun hv0 i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hi)
  exact hv (funext fun i => by fin_cases i <;> assumption)

variable {F G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {p q : ℝ}

/-- The displacement between the two movies at a time and two angles. -/
def separation (F G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  F x.1 x.2.1 - G x.1 x.2.2

/-- The triple product of the two velocities and the velocity of separation. -/
def crossingDet (F G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) : ℝ :=
  tripleProduct (deriv (F x.1) x.2.1) (deriv (G x.1) x.2.2)
    (deriv (fun u => F u x.2.1) x.1 - deriv (fun u => G u x.2.2) x.1)

/-- The sign of a crossing. -/
def crossingSign (F G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ × ℝ × ℝ) : ℤ :=
  if 0 < crossingDet F G x then 1 else -1

/-- The crossings in an interval of time, with angles in one period. -/
def crossings (F G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (p q : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc p q ∧ x.2.1 ∈ Ico 0 (2 * π) ∧ x.2.2 ∈ Ico 0 (2 * π) ∧
    F x.1 x.2.1 = G x.1 x.2.2}

/-- The sign of a crossing as a real number. -/
theorem cast_crossingSign {x : ℝ × ℝ × ℝ} (h : crossingDet F G x ≠ 0) :
    (crossingSign F G x : ℝ) = Real.sign (crossingDet F G x) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [crossingSign, not_lt.2 h'.le, Real.sign_of_neg h']
  · simp [crossingSign, h', Real.sign_of_pos h']

/-- The sign of a crossing is `1` or `-1`. -/
theorem abs_crossingSign (x : ℝ × ℝ × ℝ) : |crossingSign F G x| = 1 := by
  unfold crossingSign
  split_ifs <;> simp

/-- The differential of the separation, in the partial derivatives of the movies. -/
theorem fderiv_separation (hF : ContDiff ℝ ∞ (uncurry F)) (hG : ContDiff ℝ ∞ (uncurry G))
    (x v : ℝ × ℝ × ℝ) : fderiv ℝ (separation F G) x v =
      v.1 • (deriv (fun u => F u x.2.1) x.1 - deriv (fun u => G u x.2.2) x.1) +
        v.2.1 • deriv (F x.1) x.2.1 - v.2.2 • deriv (G x.1) x.2.2 := by
  have part : ∀ {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (uncurry H) → ∀ c s,
      deriv (fun u => H u s) c = fderiv ℝ (uncurry H) (c, s) (1, 0) ∧
      deriv (H c) s = fderiv ℝ (uncurry H) (c, s) (0, 1) := fun hH c s =>
    ⟨((hH.differentiable (by simp) (c, s)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, s))
      c ((hasDerivAt_id c).prodMk (hasDerivAt_const c s))).deriv,
    ((hH.differentiable (by simp) (c, s)).hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (c, u))
      s ((hasDerivAt_const s c).prodMk (hasDerivAt_id s))).deriv⟩
  have h1 := (hF.differentiable (by simp) (x.1, x.2.1)).hasFDerivAt.comp
    (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) x
    (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp x hasFDerivAt_snd))
  have h2 := (hG.differentiable (by simp) (x.1, x.2.2)).hasFDerivAt.comp
    (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.2)) x
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp x hasFDerivAt_snd))
  rw [show separation F G = _ from rfl]
  erw [(h1.sub h2).fderiv]
  rw [(part hF x.1 x.2.1).1, (part hF x.1 x.2.1).2, (part hG x.1 x.2.2).1, (part hG x.1 x.2.2).2]
  have e : ∀ (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a b : ℝ),
      L (a, b) = a • L (1, 0) + b • L (0, 1) := fun L a b => by
    rw [← map_smul, ← map_smul, ← map_add]; simp
  show fderiv ℝ (uncurry F) (x.1, x.2.1) (v.1, v.2.1) -
    fderiv ℝ (uncurry G) (x.1, x.2.2) (v.1, v.2.2) = _
  rw [e, e (fderiv ℝ (uncurry G) (x.1, x.2.2))]
  module

/-- A crossing is regular exactly where the differential of the separation is injective. -/
theorem crossingDet_ne_zero_iff (hF : ContDiff ℝ ∞ (uncurry F)) (hG : ContDiff ℝ ∞ (uncurry G))
    (x : ℝ × ℝ × ℝ) :
    crossingDet F G x ≠ 0 ↔ Injective (fderiv ℝ (separation F G) x) := by
  refine ⟨fun h => (injective_iff_map_eq_zero _).2 fun v hv => ?_,
    fun h => tripleProduct_ne_zero_of_forall fun a b c he => ?_⟩
  · rw [fderiv_separation hF hG] at hv
    obtain ⟨ha, hb, hc⟩ := eq_zero_of_tripleProduct_ne_zero h
      (a := v.2.1) (b := -v.2.2) (c := v.1) (by rw [← hv]; module)
    exact Prod.ext hc (Prod.ext ha (neg_eq_zero.1 hb))
  · have h0 := h (a₁ := (c, a, -b)) (a₂ := 0) (by
      rw [map_zero, fderiv_separation hF hG, ← he]; module)
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
    exact ⟨h0.2.1, h0.2.2, h0.1⟩

/-- Every pair of meeting angles is represented in one period. -/
theorem exists_mem_crossings (hpF : ∀ u, Periodic (F u) (2 * π))
    (hpG : ∀ u, Periodic (G u) (2 * π)) {u s t : ℝ} (hu : u ∈ Icc p q) (h : F u s = G u t) :
    ∃ x ∈ crossings F G p q, x.1 = u ∧ (∃ m : ℤ, s = x.2.1 + m * (2 * π)) ∧
      ∃ n : ℤ, t = x.2.2 + n * (2 * π) := by
  have key : ∀ s : ℝ, ∃ s' ∈ Ico (0 : ℝ) (2 * π), ∃ m : ℤ, s = s' + m * (2 * π) := fun s => by
    refine ⟨toIcoMod two_pi_pos 0 s, by simpa using toIcoMod_mem_Ico two_pi_pos 0 s,
      toIcoDiv two_pi_pos 0 s, ?_⟩
    simp [← zsmul_eq_mul]
  obtain ⟨s', hs', m, rfl⟩ := key s
  obtain ⟨t', ht', n, rfl⟩ := key t
  refine ⟨(u, s', t'), ⟨hu, hs', ht', ?_⟩, rfl, ⟨m, rfl⟩, n, rfl⟩
  rwa [(hpF u).int_mul m s', (hpG u).int_mul n t'] at h

/-- Regular crossings are finite in number. -/
theorem finite_crossings (hF : ContDiff ℝ ∞ (uncurry F)) (hG : ContDiff ℝ ∞ (uncurry G))
    (hreg : ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc p q → F x.1 x.2.1 = G x.1 x.2.2 → crossingDet F G x ≠ 0) :
    (crossings F G p q).Finite := by
  have hc : Continuous (separation F G) :=
    (hF.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (hG.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  set K : Set (ℝ × ℝ × ℝ) :=
    (Icc p q ×ˢ (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π))) ∩ separation F G ⁻¹' {0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_singleton.preimage hc)
  refine (hK.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2
    fun x hx => ?_))).subset
      fun x hx => ⟨⟨hx.1, Ico_subset_Icc_self hx.2.1, Ico_subset_Icc_self hx.2.2.1⟩, ?_⟩
  · have hd : DifferentiableAt ℝ (separation F G) x :=
      ((hF.differentiable (by simp) (x.1, x.2.1)).comp (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) x
        (differentiableAt_fst.prodMk differentiableAt_snd.fst)).sub
      ((hG.differentiable (by simp) (x.1, x.2.2)).comp (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.2)) x
        (differentiableAt_fst.prodMk differentiableAt_snd.snd))
    have hx0 : separation F G x = 0 := hx.2
    have hinj := (crossingDet_ne_zero_iff hF hG x).1 (hreg x hx.1.1 (sub_eq_zero.1 hx0))
    obtain ⟨C, -, hC⟩ := (fderiv ℝ (separation F G) x).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hinj)
    rw [inf_principal_eq_bot]
    filter_upwards [hd.hasFDerivAt.eventually_ne ⟨C, hC⟩
      (c := 0)] with y hy hyK
    exact hy hyK.2
  · exact sub_eq_zero.2 hx.2.2.2

/-- **The jump at a single time.** -/
theorem linkingIntegral_sub_of_eq_time (hF : ContDiff ℝ ∞ (uncurry F))
    (hG : ContDiff ℝ ∞ (uncurry G)) (hpF : ∀ u, Periodic (F u) (2 * π))
    (hpG : ∀ u, Periodic (G u) (2 * π)) {S : Finset (ℝ × ℝ × ℝ)}
    (hS : ∀ x, x ∈ S ↔ x ∈ crossings F G p q) (hreg : ∀ x ∈ S, crossingDet F G x ≠ 0)
    {a b c : ℝ} (hac : a < c) (hcb : c < b) (hpa : p ≤ a) (hbq : b ≤ q)
    (honly : ∀ x ∈ S, x.1 ∈ Icc a b → x.1 = c) :
    linkingIntegral (F b) (G b) - linkingIntegral (F a) (G a) =
      4 * π * ∑ x ∈ S.filter (fun x => x.1 = c), (crossingSign F G x : ℝ) := by
  set S₀ := S.filter fun x => x.1 = c with hS₀
  obtain ⟨x₀, hx₀0, hx₀⟩ : ∃ x₀ < (0 : ℝ), ∀ x ∈ S₀, x.2.1 < x₀ + 2 * π := by
    by_cases hne : S₀.Nonempty
    · set M := S₀.sup' hne fun x => x.2.1
      have hM : M < 2 * π := (Finset.sup'_lt_iff hne).2 fun x hx =>
        ((hS x).1 (Finset.mem_filter.1 hx).1).2.1.2
      exact ⟨(M - 2 * π) / 2, by linarith, fun x hx => by
        have : x.2.1 ≤ M := Finset.le_sup' (fun x : ℝ × ℝ × ℝ => x.2.1) hx
        linarith⟩
    · exact ⟨-1, by norm_num, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨y₀, hy₀0, hy₀⟩ : ∃ y₀ < (0 : ℝ), ∀ x ∈ S₀, x.2.2 < y₀ + 2 * π := by
    by_cases hne : S₀.Nonempty
    · set M := S₀.sup' hne fun x => x.2.2
      have hM : M < 2 * π := (Finset.sup'_lt_iff hne).2 fun x hx =>
        ((hS x).1 (Finset.mem_filter.1 hx).1).2.2.1.2
      exact ⟨(M - 2 * π) / 2, by linarith, fun x hx => by
        have : x.2.2 ≤ M := Finset.le_sup' (fun x : ℝ × ℝ × ℝ => x.2.2) hx
        linarith⟩
    · exact ⟨-1, by norm_num, fun x hx => absurd ⟨x, hx⟩ hne⟩
  have hshift : ∀ {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (uncurry H) →
      ContDiff ℝ 2 fun z : ℝ × ℝ => H (c + z.1) z.2 := fun hH =>
    (hH.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have key := linkingIntegral_sub_eq_of_crossings (g₁ := fun u => F (c + u))
    (g₂ := fun u => G (c + u)) (a := a - c) (b := b - c) (x₀ := x₀) (y₀ := y₀)
    (by linarith) (by linarith) (hshift hF) (hshift hG) (fun u s => hpF _ s) (fun u t => hpG _ t)
    (S₀.image Prod.snd) ?_ ?_ ?_ ?_
  · simp only [add_sub_cancel] at key
    rw [key, Finset.sum_image]
    · refine congrArg (4 * π * ·) (Finset.sum_congr rfl fun x hx => ?_)
      obtain ⟨hxS, hxc⟩ := Finset.mem_filter.1 hx
      rw [cast_crossingSign (hreg x hxS), crossingDet, hxc]
      simp only [add_zero]
      rw [deriv_comp_const_add (f := fun u => F u x.2.1) (x := (0 : ℝ)),
        deriv_comp_const_add (f := fun u => G u x.2.2) (x := (0 : ℝ)), add_zero]
    · intro x hx y hy h
      exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) h
  · simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxS, -⟩ := Finset.mem_filter.1 hx
    exact ⟨⟨by linarith [((hS x).1 hxS).2.1.1], hx₀ x hx⟩,
      by linarith [((hS x).1 hxS).2.2.1.1], hy₀ x hx⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxS, hxc⟩ := Finset.mem_filter.1 hx
    simpa [← hxc] using ((hS x).1 hxS).2.2.2
  · intro u hu s t h
    obtain ⟨x, hx, hxu, hs, ht⟩ := exists_mem_crossings (p := p) (q := q) hpF hpG
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ h
    have hxS := (hS x).2 hx
    have hxc := honly x hxS ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨by linarith, x.2, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hxS, hxc⟩, rfl⟩, hs, ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxS, hxc⟩ := Finset.mem_filter.1 hx
    have := hreg x hxS
    rw [crossingDet, hxc] at this
    simp only [add_zero]
    rwa [deriv_comp_const_add (f := fun u => F u x.2.1) (x := (0 : ℝ)),
      deriv_comp_const_add (f := fun u => G u x.2.2) (x := (0 : ℝ)), add_zero]

/-- **The signs of the crossings add up to the change of the linking number.** -/
theorem sum_crossingSign (hF : ContDiff ℝ ∞ (uncurry F)) (hG : ContDiff ℝ ∞ (uncurry G))
    (hpF : ∀ u, Periodic (F u) (2 * π)) (hpG : ∀ u, Periodic (G u) (2 * π)) (hpq : p ≤ q)
    (hp : ∀ s t, F p s ≠ G p t) (hq : ∀ s t, F q s ≠ G q t) {S : Finset (ℝ × ℝ × ℝ)}
    (hS : ∀ x, x ∈ S ↔ x ∈ crossings F G p q) (hreg : ∀ x ∈ S, crossingDet F G x ≠ 0) :
    ∑ x ∈ S, crossingSign F G x =
      curveLinkingNumber (F q) (G q) - curveLinkingNumber (F p) (G p) := by
  have hne : ∀ u ∈ Icc p q, (∀ x ∈ S, x.1 ≠ u) → ∀ s t, F u s ≠ G u t := fun u hu h s t he => by
    obtain ⟨x, hx, hxu, -⟩ := exists_mem_crossings hpF hpG hu he
    exact h x ((hS x).2 hx) hxu
  have main : ∀ n a b, ((S.image Prod.fst).filter fun c => c ∈ Ioo a b).card = n → p ≤ a →
      a ≤ b → b ≤ q → (∀ x ∈ S, x.1 ≠ a) → (∀ x ∈ S, x.1 ≠ b) →
      linkingIntegral (F b) (G b) - linkingIntegral (F a) (G a) =
        4 * π * ∑ x ∈ S.filter (fun x => x.1 ∈ Ioo a b), (crossingSign F G x : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro a b hn hpa hab hbq ha hb
    set T := (S.image Prod.fst).filter fun c => c ∈ Ioo a b with hT
    have hmemT : ∀ x ∈ S, x.1 ∈ Ioo a b → x.1 ∈ T := fun x hx h =>
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hx, h⟩
    rcases T.eq_empty_or_nonempty with he | hTne
    · have h0 : S.filter (fun x => x.1 ∈ Ioo a b) = ∅ := Finset.filter_eq_empty_iff.2
        fun x hx h => by simpa [he] using hmemT x hx h
      rw [h0, Finset.sum_empty, mul_zero, sub_eq_zero]
      refine (linkingIntegral_eq_of_disjoint_on_uIcc (hF.of_le (WithTop.coe_le_coe.2 le_top))
        (hG.of_le (WithTop.coe_le_coe.2 le_top)) hpF hpG fun v hv => hne v ?_ ?_).symm
      · rw [uIcc_of_le hab] at hv
        exact ⟨hpa.trans hv.1, hv.2.trans hbq⟩
      · intro x hx hxv
        rw [uIcc_of_le hab, ← hxv] at hv
        have := hmemT x hx ⟨lt_of_le_of_ne hv.1 (ha x hx).symm, lt_of_le_of_ne hv.2 (hb x hx)⟩
        simp [he] at this
    · set c := T.min' hTne
      have hc : c ∈ Ioo a b := (Finset.mem_filter.1 (T.min'_mem hTne)).2
      by_cases h1 : ∀ c' ∈ T, c' = c
      · have honly : ∀ x ∈ S, x.1 ∈ Icc a b → x.1 = c := fun x hx h => h1 _ (hmemT x hx
          ⟨lt_of_le_of_ne h.1 (ha x hx).symm, lt_of_le_of_ne h.2 (hb x hx)⟩)
        rw [linkingIntegral_sub_of_eq_time hF hG hpF hpG hS hreg hc.1 hc.2 hpa hbq honly]
        refine congrArg (4 * π * ·) (Finset.sum_congr (Finset.filter_congr fun x hx => ?_)
          fun _ _ => rfl)
        exact ⟨fun h => h ▸ hc, fun h => h1 _ (hmemT x hx h)⟩
      · push Not at h1
        obtain ⟨c', hc', hcc'⟩ := h1
        have hlt : c < c' := lt_of_le_of_ne (T.min'_le c' hc') hcc'.symm
        obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ : ∃ m ∈ Ioo c c', ∀ x ∈ S, x.1 ≠ m := by
          obtain ⟨m, hm, hm'⟩ :=
            (Ioo_infinite hlt).exists_notMem_finset (S.image Prod.fst)
          exact ⟨m, hm, fun x hx h => hm' (h ▸ Finset.mem_image_of_mem _ hx)⟩
        have hc'b := (Finset.mem_filter.1 hc').2
        have hcardl : ((S.image Prod.fst).filter fun z => z ∈ Ioo a m).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2
            ⟨c', hc', fun h => ?_⟩)
          · rw [Finset.mem_filter] at hz
            exact Finset.mem_filter.2 ⟨hz.1, hz.2.1, by linarith [hz.2.2, hc'b.2]⟩
          · linarith [(Finset.mem_filter.1 h).2.2]
        have hcardr : ((S.image Prod.fst).filter fun z => z ∈ Ioo m b).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2
            ⟨c, T.min'_mem hTne, fun h => ?_⟩)
          · rw [Finset.mem_filter] at hz
            exact Finset.mem_filter.2 ⟨hz.1, by linarith [hz.2.1, hc.1], hz.2.2⟩
          · linarith [(Finset.mem_filter.1 h).2.1]
        have hl := ih _ hcardl a m rfl hpa (by linarith [hc.1]) (by linarith [hc'b.2]) ha hm
        have hr := ih _ hcardr m b rfl (by linarith [hc.1]) (by linarith [hc'b.2]) hbq hm hb
        have hsplit : S.filter (fun x => x.1 ∈ Ioo a b) =
            S.filter (fun x => x.1 ∈ Ioo a m) ∪ S.filter (fun x => x.1 ∈ Ioo m b) := by
          rw [← Finset.filter_or]
          refine Finset.filter_congr fun x hx => ⟨fun h => ?_, fun h => ?_⟩
          · rcases lt_or_gt_of_ne (hm x hx) with h' | h'
            exacts [Or.inl ⟨h.1, h'⟩, Or.inr ⟨h', h.2⟩]
          · rcases h with h | h
            · exact ⟨h.1, by linarith [h.2, hc'b.2]⟩
            · exact ⟨by linarith [h.1, hc.1], h.2⟩
        rw [hsplit, Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => by
          linarith [h.2, h'.1]), mul_add, ← hl, ← hr]
        ring
  have hmem : ∀ x ∈ S, x.1 ≠ p ∧ x.1 ≠ q := fun x hx => by
    have h := ((hS x).1 hx).2.2.2
    exact ⟨fun e => hp _ _ (e ▸ h), fun e => hq _ _ (e ▸ h)⟩
  have h := main _ p q rfl le_rfl hpq le_rfl (fun x hx => (hmem x hx).1) fun x hx => (hmem x hx).2
  rw [Finset.filter_true_of_mem (fun x hx => ⟨lt_of_le_of_ne ((hS x).1 hx).1.1 (hmem x hx).1.symm,
    lt_of_le_of_ne ((hS x).1 hx).1.2 (hmem x hx).2⟩), ← Int.cast_sum] at h
  have hint : ∀ u, (∀ s t, F u s ≠ G u t) →
      linkingIntegral (F u) (G u) = 4 * π * curveLinkingNumber (F u) (G u) := fun u hu => by
    have hsm : ∀ {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (uncurry H) →
        ContDiff ℝ 1 (H u) := fun hH =>
      (hH.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
    obtain ⟨k, hk⟩ := exists_int_linkingIntegral (hsm hF) (hsm hG) (hpF u) (hpG u) hu
    rw [curveLinkingNumber, hk, mul_div_cancel_left₀ (k : ℝ) (by positivity), round_intCast]
  rw [hint q hq, hint p hp, ← mul_sub] at h
  have := mul_left_cancel₀ (by positivity) h
  exact_mod_cast this.symm

end Knot.AlexanderOne.Chain
