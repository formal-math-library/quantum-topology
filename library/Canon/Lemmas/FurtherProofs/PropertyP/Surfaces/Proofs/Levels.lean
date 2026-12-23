/-
A map to the circle is a product of maps across bands around a regular level, up to homotopy.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandPairing
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Bridge.Proofs.Manifold.NullDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.FibreBands

/-!
# Levels and pairings

A smooth map of a closed oriented surface to the circle is, up to a null-homotopic factor, the
product of the maps across disjoint bands around the circles of a regular level.  So its pairing
with a second map is the sum of the degrees of the latter along these circles, with signs.

## Main results

* `FurtherProofs.PropertyP.abs_circlePairing_eq`
* `FurtherProofs.PropertyP.exists_int_circlePairing_eq`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

section Angle

variable {X : Type*} [TopologicalSpace X] {f g : X → ℂ}

/-- The point of the circle at angle `π`. -/
private theorem circleExp_pi : Circle.exp Real.pi = -1 :=
  Circle.coe_inj.1 ((Circle.coe_exp _).trans exp_pi_mul_I)

/-- A number of modulus one other than `-1` has a continuous argument. -/
private theorem mem_slitPlane_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) (hz : z ≠ -1) :
    z ∈ slitPlane :=
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩
  Circle.coe_mem_slitPlane fun e : w = -1 => hz (congrArg ((↑) : Circle → ℂ) e)

/-- Two maps to the circle with the same level `-1`, whose imaginary parts have the same sign next
to it, differ by an angle. -/
theorem exists_angle_of_sign (hf : Continuous f) (hg : Continuous g) (hf1 : ∀ x, ‖f x‖ = 1)
    (hg1 : ∀ x, ‖g x‖ = 1) (h : ∀ x, g x = -1 ↔ f x = -1)
    (hs : ∀ x, f x = -1 → ∀ᶠ y in 𝓝 x, f y ≠ -1 → 0 < (f y).im * (g y).im) :
    ∃ η : X → ℝ, Continuous η ∧ ∀ x, g x * exp (η x * I) = f x := by
  refine ⟨fun x => arg (f x) - arg (g x), continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : f x = -1
    · have h1 : ContinuousAt (fun y => arg (-f y) - arg (-g y)) x := by
        refine ((continuousAt_arg ?_).comp (f := fun y => -f y) hf.neg.continuousAt).sub
          ((continuousAt_arg ?_).comp (f := fun y => -g y) hg.neg.continuousAt)
        · simp [hx]
        · simp [(h x).2 hx]
      refine h1.congr ?_
      filter_upwards [hs x hx] with y hy
      by_cases hy1 : f y = -1
      · simp [hy1, (h y).2 hy1]
      · rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hy hy1) with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [arg_neg_eq_arg_sub_pi_of_im_pos h2, arg_neg_eq_arg_sub_pi_of_im_pos h3]
          ring
        · rw [arg_neg_eq_arg_add_pi_of_im_neg h2, arg_neg_eq_arg_add_pi_of_im_neg h3]
          ring
    · exact ((continuousAt_arg (mem_slitPlane_of_norm_eq_one (hf1 x) hx)).comp hf.continuousAt).sub
        ((continuousAt_arg (mem_slitPlane_of_norm_eq_one (hg1 x) fun e => hx ((h x).1 e))).comp
          hg.continuousAt)
  · have h1 := norm_mul_exp_arg_mul_I (f x)
    have h2 := norm_mul_exp_arg_mul_I (g x)
    rw [hf1, ofReal_one, one_mul] at h1
    rw [hg1, ofReal_one, one_mul] at h2
    calc g x * exp ((arg (f x) - arg (g x) : ℝ) * I)
        = exp (arg (g x) * I) * exp ((arg (f x) - arg (g x) : ℝ) * I) := by rw [h2]
      _ = exp (arg (f x) * I) := by
        rw [← exp_add]
        push_cast
        ring_nf
      _ = f x := h1

/-- Where a map to the circle is real, its imaginary part moves if the map does. -/
theorem mfderiv_im_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℂ} {x : M} (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f x)
    (h1 : ∀ y, ‖f y‖ = 1) (h0 : (f x).im = 0) (hd : mfderiv J 𝓘(ℝ, ℂ) f x ≠ 0) :
    mfderiv J 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0 := by
  intro h
  refine hd (ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_)
  · have h2 := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
    have h3 : (fun z : ℂ => ‖z‖ ^ 2) ∘ f = fun _ => 1 := funext fun y => by simp [h1]
    rw [h3] at h2
    have h4 : ∀ z w : ℂ, ‖z‖ = 1 → z.im = 0 → 2 • inner ℝ z w = 0 → w.re = 0 :=
      fun z w hz hz0 hzw => by
        have h5 : z.re ≠ 0 := fun h => by simp [show z = 0 from Complex.ext h hz0] at hz
        simpa [Complex.inner, hz0, h5] using hzw
    exact h4 _ _ (h1 x) h0 (DFunLike.congr_fun (h2.mfderiv.symm.trans mfderiv_const) v)
  · have h2 := imCLM.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt
    exact DFunLike.congr_fun (h2.mfderiv.symm.trans h) v

end Angle

section Bands

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ}
  {e : Fin n → ℝ × ℝ → S}

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- In a band the product of the maps across disjoint bands is the map across that band. -/
theorem prod_dualMap_apply (hd : Pairwise (Disjoint on fun c => range (e c))) (c : Fin n)
    (q : ℝ × ℝ) : ∏ d, dualMap (e d) (e c q) = dualMap (e c) (e c q) :=
  Finset.prod_eq_single c (fun _ _ hdc => extend_apply' _ _ _ fun h =>
    disjoint_left.1 (hd hdc) h (mem_range_self q)) (by simp)

/-- The level `-1` of the product of the maps across disjoint bands consists of the cores. -/
theorem prod_dualMap_eq_neg_one_iff (he : ∀ c, IsAnnularBand (𝓡 2) (e c))
    (hd : Pairwise (Disjoint on fun c => range (e c))) {x : S} :
    ∏ d, dualMap (e d) x = -1 ↔ ∃ c t, e c (t, 0) = x := by
  have hπ : (-1 : Circle) = Circle.exp Real.pi := circleExp_pi.symm
  constructor
  · intro h
    by_cases hx : ∃ c, x ∈ range (e c)
    · obtain ⟨c, q, rfl⟩ := hx
      rw [prod_dualMap_apply hd, hπ, (he c).dualMap_eq_exp_pi_iff] at h
      exact ⟨c, h⟩
    · have h1 : ∀ d, dualMap (e d) x = 1 := fun d => extend_apply' _ _ _ fun h => hx ⟨d, h⟩
      rw [Finset.prod_eq_one fun d _ => h1 d, hπ] at h
      exact absurd h.symm Circle.exp_pi_ne_one
  · rintro ⟨c, t, rfl⟩
    rw [prod_dualMap_apply hd, hπ, (he c).dualMap_eq_exp_pi_iff]
    exact ⟨t, rfl⟩

/-- A finite product of smooth maps to the complex numbers is smooth. -/
theorem contMDiff_prod {ι : Type*} {f : ι → S → ℂ} (hf : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f i))
    (s : Finset ι) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff ((hf i).prodMk_space ih)

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **A smooth map to the circle is, up to an angle, the product of the maps across disjoint bands
around a regular level.** -/
theorem exists_eq_prod_dualMap (o : Manifold.Orientation (𝓡 2) S) {θ : C(S, Circle)}
    (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ)) {β : ℝ}
    (hr : ∀ x, θ x = Circle.exp (2 * Real.pi * β) →
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (Canon.offValue θ β y).im) x ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℝ × ℝ → S) (η : S → ℝ), (∀ c, IsAnnularBand (𝓡 2) (e c)) ∧
      Pairwise (Disjoint on fun c => range (e c)) ∧
      (∀ x, θ x = Circle.exp (2 * Real.pi * β) ↔ ∃ c t, e c (t, 0) = x) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η ∧
      ∀ x, (∏ c, dualMap (e c) x : Circle) * exp (η x * I) = -Canon.offValue θ β x := by
  let T : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o.toOther }
  obtain ⟨n, e, he, hd, -, hfib, hs⟩ := Canon.exists_fibreBands (S := T) hθ hr isOpen_univ
    fun _ _ => mem_univ _
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => -Canon.offValue θ β x := by
    rw [Canon.offValue_eq]
    exact ((contDiff_id (𝕜 := ℝ) (E := ℂ)).mul contDiff_const).neg.contMDiff.comp hθ
  have hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => ((∏ c, dualMap (e c) x : Circle) : ℂ) :=
    (contMDiff_prod (fun c => (he c).contMDiff_dualMap) Finset.univ).congr fun x =>
      map_prod Circle.coeHom _ _
  have hF1 : ∀ x, ‖-Canon.offValue θ β x‖ = 1 := fun x => by
    rw [norm_neg]
    exact Circle.norm_coe _
  have hlevel : ∀ x, ((∏ c, dualMap (e c) x : Circle) : ℂ) = -1 ↔ -Canon.offValue θ β x = -1 :=
    fun x => by
      rw [neg_inj, Canon.offValue_eq_one_iff, hfib, ← prod_dualMap_eq_neg_one_iff he hd,
        ← Circle.coe_inj]
      rfl
  have hsign : ∀ x, -Canon.offValue θ β x = -1 → ∀ᶠ y in 𝓝 x, -Canon.offValue θ β y ≠ -1 →
      0 < (-Canon.offValue θ β y).im * ((∏ c, dualMap (e c) y : Circle) : ℂ).im := fun x hx => by
    rw [neg_inj, Canon.offValue_eq_one_iff, hfib] at hx
    obtain ⟨c, t, rfl⟩ := hx
    have h0 : Canon.bandHeight (e c) (e c (t, 0)) = 0 := (he c).bandHeight_apply _
    have h1 := ((he c).contMDiffAt_bandHeight (t, 0)).continuousAt.tendsto
    rw [h0] at h1
    filter_upwards [(he c).isOpen_range.mem_nhds (mem_range_self (t, 0)),
      h1.eventually (eventually_abs_sub_lt 0 (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hy1 hy2
    obtain ⟨q, rfl⟩ := hy
    rw [mem_ofPred_eq, (he c).bandHeight_apply, sub_zero] at hy1
    have hq : q.2 ≠ 0 := fun h => hy2 (by
      rw [neg_inj, Canon.offValue_eq_one_iff, hfib]
      exact ⟨c, q.1, congrArg (e c) (Prod.ext rfl h.symm)⟩)
    have h2 := mul_im_phase_neg hy1 hq
    rw [← (he c).dualMap_apply] at h2
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hs c q
    have h3 : (-Canon.offValue θ β (e c q)).im = -Real.sin (2 * Real.pi * (s - β)) := by
      rw [Canon.offValue, hs2, ← Circle.exp_sub, Circle.coe_exp, neg_im, exp_ofReal_mul_I_im,
        mul_sub]
    obtain ⟨h4, h5⟩ := abs_lt.1 hs1
    have hπ := Real.pi_pos
    rw [h3, prod_dualMap_apply hd]
    rcases lt_or_gt_of_ne hq with h | h
    · refine mul_pos (neg_pos.2 (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_))
        (pos_of_mul_neg_right h2 h.le)
      · nlinarith [hs4 h]
      · nlinarith
    · refine mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_))
        (neg_of_mul_neg_right h2 h.le)
      · nlinarith [hs3 h]
      · nlinarith
  obtain ⟨η, hη, hη'⟩ := exists_angle_of_sign hF.continuous hG.continuous hF1
    (fun x => Circle.norm_coe _) hlevel hsign
  exact ⟨n, e, η, he, hd, hfib, contMDiff_of_mul_exp_eq hG hF (fun x => Circle.coe_ne_zero _) hη
    hη', hη'⟩

variable (o : Manifold.Orientation (𝓡 2) S) {f b : S → ℂ}

/-- The pairing is additive on finite products. -/
theorem circlePairing_prod_left {ι : Type*} {f : ι → S → ℂ}
    (hf : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f i)) (hf1 : ∀ i s, ‖f i s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) (s : Finset ι) :
    circlePairing o (fun x => ∏ i ∈ s, f i x) b = ∑ i ∈ s, circlePairing o (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := circlePairing_exp_left o (η := fun _ => 0) contMDiff_const hb hb1
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [circlePairing_mul_left o (hf i) (hf1 i) (contMDiff_prod hf s)
      (fun x => by simp [norm_prod, hf1]) hb hb1, ih, Finset.sum_insert hi]

/-- **The pairing is the sum of the pairings with the maps across disjoint bands around a regular
level.** -/
theorem exists_circlePairing_eq_sum {θ : C(S, Circle)}
    (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ)) {β : ℝ}
    (hr : ∀ x, θ x = Circle.exp (2 * Real.pi * β) →
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (Canon.offValue θ β y).im) x ≠ 0)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ (n : ℕ) (e : Fin n → ℝ × ℝ → S), (∀ c, IsAnnularBand (𝓡 2) (e c)) ∧
      Pairwise (Disjoint on fun c => range (e c)) ∧
      (∀ x, θ x = Circle.exp (2 * Real.pi * β) ↔ ∃ c t, e c (t, 0) = x) ∧
      circlePairing o (fun x => (θ x : ℂ)) b =
        ∑ c, circlePairing o (fun x => (dualMap (e c) x : ℂ)) b := by
  obtain ⟨n, e, η, he, hd, hfib, hη, h⟩ := exists_eq_prod_dualMap o hθ hr
  refine ⟨n, e, he, hd, hfib, ?_⟩
  have hG := contMDiff_prod (fun c => (he c).contMDiff_dualMap) Finset.univ
  have hG1 : ∀ x, ‖∏ c, (dualMap (e c) x : ℂ)‖ = 1 := fun x =>
    (norm_prod _ _).trans (Finset.prod_eq_one fun c _ => Circle.norm_coe _)
  rw [← circlePairing_prod_left o (fun c => (he c).contMDiff_dualMap) (fun _ _ => Circle.norm_coe _)
      hb hb1, ← circlePairing_mul_exp_left o hη hG hG1 hb hb1,
    ← circlePairing_mul_exp_left o (η := fun _ => Real.pi - 2 * Real.pi * β) contMDiff_const hθ
      (fun x => Circle.norm_coe _) hb hb1]
  congr 1
  funext x
  refine Eq.trans ?_ ((h x).symm.trans (congrArg (· * _) (map_prod Circle.coeHom _ _)))
  have h1 : ((Real.pi - 2 * Real.pi * β : ℝ) : ℂ) * I =
      Real.pi * I + ((-(2 * Real.pi * β) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [Canon.offValue_eq, Circle.coe_exp, h1, exp_add, exp_pi_mul_I]
  ring

/-- A map has whole pairings with the maps across bands. -/
private theorem exists_int_circlePairing_dualMap {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ n : ℤ, circlePairing o (fun x => (dualMap e x : ℂ)) b = n := by
  obtain ⟨k, hk⟩ := exists_hasDegree (f := b) (c := fun t => e (t, 0))
    (hb.continuous.comp (he.contMDiff.continuous.comp (by fun_prop))) (fun t => hb1 _)
    fun t => he.periodic t 0
  rcases abs_eq_abs.1 (abs_circlePairing_dualMap o he hb hb1 hk) with h | h
  · exact ⟨k, h⟩
  · exact ⟨-k, by rw [h, Int.cast_neg]⟩

/-- **The pairing of two smooth maps to the circle is a whole number.** -/
theorem exists_int_circlePairing_eq (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ n : ℤ, circlePairing o f b = n := by
  let θ : C(S, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (hf1 x)⟩,
    hf.continuous.subtype_mk _⟩
  obtain ⟨β, -, hr⟩ := Canon.exists_regularValue_offValue
    { carrier := S, orientation := o.toOther } (θ := θ) hf
  obtain ⟨m, e, he, -, -, hsum⟩ := exists_circlePairing_eq_sum o (θ := θ) hf hr hb hb1
  choose k hk using fun c => exists_int_circlePairing_dualMap o (he c) hb hb1
  refine ⟨∑ c, k c, hsum.trans ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun c _ => hk c

/-- **The pairing of a map with a simple closed curve as regular level `-1`** is the degree of the
other map along it, up to sign. -/
theorem abs_circlePairing_eq (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (hr : ∀ s, f s = -1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f s ≠ 0) {c : ℝ → S} {n : ℤ}
    (hc : IsClosedCurve {s | f s = -1} c) (hinj : InjOn c (Ico 0 1))
    (hrange : range c = {s | f s = -1}) (hn : HasDegree b c n) :
    |circlePairing o f b| = |(n : ℝ)| := by
  let θ : C(S, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (hf1 x)⟩,
    hf.continuous.subtype_mk _⟩
  have hπ : Circle.exp (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    exact circleExp_pi
  have hθf : ∀ x, θ x = Circle.exp (2 * Real.pi * (1 / 2)) ↔ f x = -1 := fun x => by
    rw [hπ, ← Circle.coe_inj]
    rfl
  have hr' : ∀ x, θ x = Circle.exp (2 * Real.pi * (1 / 2)) →
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (Canon.offValue θ (1 / 2) y).im) x ≠ 0 := fun x hx => by
    have h1 : (fun y => (Canon.offValue θ (1 / 2) y).im) = -fun y => (f y).im := funext fun y => by
      rw [Canon.offValue, hπ, Circle.coe_div, show ((-1 : Circle) : ℂ) = -1 from rfl, div_neg,
        div_one, neg_im]
      rfl
    have hx' := (hθf x).1 hx
    rw [h1, mfderiv_neg]
    exact fun h => mfderiv_im_ne_zero (hf.mdifferentiableAt (by simp)) hf1 (by simp [hx'])
      (hr x hx') (neg_eq_zero.1 h)
  obtain ⟨m, e, he, hd, hfib, hsum⟩ := exists_circlePairing_eq_sum o (θ := θ) hf hr' hb hb1
  -- there is one band
  have hmem : ∀ t, c t ∈ ⋃ d, range (e d) := fun t => by
    obtain ⟨d, u, hu⟩ := (hfib _).1 ((hθf _).2 (hc.mem t))
    exact mem_iUnion.2 ⟨d, _, hu⟩
  obtain ⟨d, hd0⟩ := mem_iUnion.1 (hmem 0)
  have hsub : range c ⊆ range (e d) := by
    refine IsPreconnected.subset_left_of_subset_union (he d).isOpen_range
      (isOpen_iUnion fun d' : {d' // d' ≠ d} => (he d').isOpen_range)
      (disjoint_iUnion_right.2 fun d' => hd d'.2.symm) ?_ ⟨_, mem_range_self 0, hd0⟩
      (isPreconnected_range hc.continuous)
    rintro _ ⟨t, rfl⟩
    obtain ⟨d', hd'⟩ := mem_iUnion.1 (hmem t)
    rcases eq_or_ne d' d with rfl | h
    · exact Or.inl hd'
    · exact Or.inr (mem_iUnion.2 ⟨⟨d', h⟩, hd'⟩)
  have hone : ∀ d', d' = d := fun d' => by
    by_contra hne
    have h1 : e d' (0, 0) ∈ range c := hrange ▸ (hθf _).1 ((hfib _).2 ⟨d', 0, rfl⟩)
    exact disjoint_left.1 (hd hne) (mem_range_self _) (hsub h1)
  have hcore : range (fun t => e d (t, 0)) = range c := by
    rw [hrange]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, rfl⟩
      exact (hθf _).1 ((hfib _).2 ⟨d, t, rfl⟩)
    · obtain ⟨d', t, rfl⟩ := (hfib _).1 ((hθf _).2 hx)
      exact ⟨t, by rw [hone d']⟩
  have hcont : Continuous fun t : ℝ => e d (t, 0) :=
    (he d).contMDiff.continuous.comp (by fun_prop)
  have hper : Periodic (fun t : ℝ => e d (t, 0)) 1 := fun t => (he d).periodic t 0
  have hinj' : InjOn (fun t : ℝ => e d (t, 0)) (Ico 0 1) := fun s hs t ht hst => by
    obtain ⟨-, m, hm⟩ := (he d).injective_mod _ _ hst
    rw [← Int.fract_eq_self.2 hs, ← Int.fract_add_intCast s m]
    exact (congrArg Int.fract hm.symm).trans (Int.fract_eq_self.2 ht)
  obtain ⟨k, hk⟩ := exists_hasDegree (f := b) (c := fun t => e d (t, 0))
    (hb.continuous.comp hcont) (fun t => hb1 _) hper
  have h1 := hn.natAbs_eq hc.continuous hc.periodic hinj hcont hper hinj' hcore hk
  have h2 : circlePairing o f b = ∑ c, circlePairing o (fun x => (dualMap (e c) x : ℂ)) b := hsum
  rw [h2, Fintype.sum_eq_single d fun d' h => absurd (hone d') h,
    abs_circlePairing_dualMap o (he d) hb hb1 hk, ← Int.cast_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.abs_eq_natAbs, h1]

end Bands

end FurtherProofs.PropertyP
