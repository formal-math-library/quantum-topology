/-
A manifold cut along a fibre of a map to the circle, pressed together at its ends.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# The ends of a cut manifold

Let `J` be a collar of the fibre over `1` of a map `E` to the circle.  A manifold over `N` on which
`E` has an angle between `-ρ` and `2π + ρ`, as the manifold cut along the fibre with prolonged ends,
can be pressed together along the collar, so that the angle is changed by any increasing function.

## Main definitions and results

* `FurtherProofs.PropertyP.IsSqueeze`: the isotopies that do this.
* `FurtherProofs.PropertyP.exists_squeezeProfile`
* `FurtherProofs.PropertyP.IsCollar.exists_isSqueeze`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff Real

namespace FurtherProofs.PropertyP

/-- An increasing function with small values which is the identity near `0`. -/
theorem exists_squeezeProfile {c r : ℝ} (hc : 0 ≤ c) (hcr : c < r) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ u, 0 < deriv b u) ∧ (∀ u, |u| ≤ c → b u = u) ∧
      ∀ u, |b u| < r := by
  obtain ⟨f, hf, hf', hf0, hfr⟩ := Real.exists_squash hcr
  have hm := strictMono_of_deriv_pos hf'
  refine ⟨fun u => -f (-f u), (hf.comp hf.neg).neg, fun u => ?_, fun u hu => ?_, fun u => ?_⟩
  · have h1 : HasDerivAt (fun u => -f (-f u)) (-(deriv f (-f u) * -deriv f u)) u :=
      (((hf.differentiable (by simp) _).hasDerivAt).comp u
        ((hf.differentiable (by simp) u).hasDerivAt.neg)).neg
    rw [h1.deriv]
    nlinarith [mul_pos (hf' (-f u)) (hf' u)]
  · show -f (-f u) = u
    rw [hf0 u (le_of_abs_le hu), hf0 (-u) (neg_le.1 (neg_le_of_abs_le hu)), neg_neg]
  · refine abs_lt.2 ⟨neg_lt_neg (hfr _), ?_⟩
    show -f (-f u) < r
    rcases le_or_gt (-f u) c with h | h
    · rw [hf0 _ h, neg_neg]
      exact hfr u
    · have := hm h
      rw [hf0 c le_rfl] at this
      linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {p : W → N}
  {τ : W → ℝ} {b : ℝ → ℝ}

/-- The angle at the time `t`, on the way from `x` to `π + b (x - π)`. -/
def squeezeAngle (b : ℝ → ℝ) (t x : ℝ) : ℝ := x + Real.smoothTransition t * (b (x - π) - (x - π))

/-- An isotopy of maps to `N` that begins with `p` and moves the points along the collar `J`, so
that the angle `τ` becomes `π + b (τ - π)`. -/
structure IsSqueeze (E : N → ℂ) (J : S × ℝ → N) (ρ : ℝ) (p : W → N) (τ : W → ℝ) (b : ℝ → ℝ)
    (ψ : ℝ × W → N) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ ψ
  apply_zero (w : W) : ψ (0, w) = p w
  injective_mfderiv (t : ℝ) (w : W) : Injective (mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (t, w)) w)
  apply_angle (t : ℝ) (w : W) : E (ψ (t, w)) = exp (squeezeAngle b t (τ w) * I)
  apply_eq (t : ℝ) {w : W} (h : b (τ w - π) = τ w - π) : ψ (t, w) = p w
  apply_collar (t : ℝ) {w : W} {s : S} {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) (h : p w = J (s, x)) :
    x + (squeezeAngle b t (τ w) - τ w) ∈ Ioo (-ρ) ρ ∧
      ψ (t, w) = J (s, x + (squeezeAngle b t (τ w) - τ w))
  eq_of_eq {t : ℝ} {w w' : W} (h : ψ (t, w) = ψ (t, w')) (hτ : τ w = τ w') : p w = p w'

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The angle at the end of the isotopy. -/
theorem IsSqueeze.arg_neg_apply_one {ψ : ℝ × W → N} (hψ : IsSqueeze E J ρ p τ b ψ) {w : W}
    (h : |b (τ w - π)| < π) : arg (-E (ψ (1, w))) = b (τ w - π) := by
  have h1 : squeezeAngle b 1 (τ w) = π + b (τ w - π) := by
    rw [squeezeAngle, Real.smoothTransition.one_of_one_le le_rfl]
    ring
  rw [hψ.apply_angle, h1, ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul, neg_neg,
    arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  exact ⟨neg_lt_of_abs_lt h, by linarith [lt_of_abs_lt h]⟩

/-- The derivative of a map to a product, given by a function of one coordinate, and on. -/
private theorem mfderiv_collar {Q : W → S} {g : ℝ → ℝ} {κ : ℝ} {w : W}
    (hQ : MDifferentiableAt (𝓡 3) (𝓡 2) Q w) (hτ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) τ w)
    (hg : HasDerivAt g κ (τ w))
    (hJ : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (Q w, g (τ w)))
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (fun v => J (Q v, g (τ v))) w v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (Q w, g (τ w))
        (mfderiv (𝓡 3) (𝓡 2) Q w v, κ * mvfderiv (𝓡 3) τ w v) := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ τ) w _ :=
    hg.hasFDerivAt.hasMFDerivAt.comp w hτ.hasMFDerivAt
  have h2 := hJ.hasMFDerivAt.comp w (hQ.hasMFDerivAt.prodMk h1)
  refine (DFunLike.congr_fun h2.mfderiv v).trans ?_
  exact congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (Q w, g (τ w)))
    (Prod.ext rfl (mul_comm (mvfderiv (𝓡 3) τ w v) κ))

/-- An angle that is not near `π` is that of a point of the collar, and stays one. -/
private theorem exists_collarAngle {c x : ℝ} (hρ : ρ ≤ π) (hb' : ∀ u, 0 < deriv b u)
    (hc : π - ρ < c) (hbc : ∀ u, |u| ≤ c → b u = u) (hbρ : ∀ u, |b u| < π + ρ)
    (hx : π - ρ < |x - π|) :
    ∃ k : ℝ, ∀ᶠ y in 𝓝 x, |y - π| < π + ρ → π - ρ < |y - π| ∧ arg (exp (y * I)) = y - k ∧
      y - k ∈ Ioo (-ρ) ρ ∧ ∀ t, squeezeAngle b t y - k ∈ Ioo (-ρ) ρ := by
  have hmix : ∀ {t x y l m : ℝ}, x ∈ Ioo l m → y ∈ Ioo l m →
      x + Real.smoothTransition t * (y - x) ∈ Ioo l m := fun {t} _ _ _ _ hx hy =>
    (convex_Ioo _ _).add_smul_sub_mem hx hy
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hval : ∀ {x : ℝ}, x ∈ Ioo (-ρ) ρ → arg (exp (x * I)) = x := fun {x} hx => by
    rw [arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm := strictMono_of_deriv_pos hb'
  rcases lt_abs.1 hx with hx | hx
  · refine ⟨2 * π, ?_⟩
    filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds hx)] with y hy hyρ
    have hy' : π - ρ < y - π := hy
    have h1 : y - 2 * π ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith [lt_of_abs_lt hyρ]⟩
    have h2 : π - ρ < b (y - π) := by
      rcases le_or_gt (y - π) c with h | h
      · rwa [hbc _ (abs_le.2 ⟨by linarith, h⟩)]
      · exact hc.trans (lt_of_eq_of_lt (hbc c (abs_of_nonneg (by linarith)).le).symm (hm h))
    refine ⟨lt_abs.2 (Or.inl hy'), ?_, h1, fun t => ?_⟩
    · rw [← hval h1]
      congr 1
      push_cast
      rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
    · have h3 := hmix (t := t) (x := y - π) (y := b (y - π)) (l := π - ρ) (m := π + ρ)
        ⟨hy', lt_of_abs_lt hyρ⟩ ⟨h2, lt_of_abs_lt (hbρ _)⟩
      exact ⟨by rw [squeezeAngle]; linarith [h3.1], by rw [squeezeAngle]; linarith [h3.2]⟩
  · refine ⟨0, ?_⟩
    filter_upwards [(continuous_id.sub continuous_const).neg.continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds hx)] with y hy hyρ
    have hy' : π - ρ < -(y - π) := hy
    have h1 : y - 0 ∈ Ioo (-ρ) ρ := ⟨by linarith [neg_lt_of_abs_lt hyρ], by linarith⟩
    have h2 : b (y - π) < -(π - ρ) := by
      rcases le_or_gt (-c) (y - π) with h | h
      · rw [hbc _ (abs_le.2 ⟨h, by linarith⟩)]
        linarith
      · exact lt_trans (lt_of_lt_of_eq (hm h)
          (hbc (-c) (by rw [abs_neg]; exact (abs_of_nonneg (by linarith)).le))) (neg_lt_neg hc)
    refine ⟨lt_abs.2 (Or.inr hy'), by rw [sub_zero] at h1 ⊢; exact hval h1, h1, fun t => ?_⟩
    have h3 := hmix (t := t) (x := y - π) (y := b (y - π)) (l := -(π + ρ)) (m := -(π - ρ))
      ⟨neg_lt_of_abs_lt hyρ, by linarith⟩ ⟨neg_lt_of_abs_lt (hbρ _), h2⟩
    exact ⟨by rw [squeezeAngle]; linarith [h3.1], by rw [squeezeAngle]; linarith [h3.2]⟩

/-- **A cut manifold is pressed together.** -/
theorem IsCollar.exists_isSqueeze [Nonempty S] [IsManifold (𝓡 3) ∞ N] (hJ : IsCollar E J ρ)
    (hρ : ρ ≤ π) (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ)
    (hE : ∀ w, E (p w) = exp (τ w * I)) (hτρ : ∀ w, |τ w - π| < π + ρ) (hb : ContDiff ℝ ∞ b)
    (hb' : ∀ u, 0 < deriv b u) {c : ℝ} (hc : π - ρ < c) (hbc : ∀ u, |u| ≤ c → b u = u)
    (hbρ : ∀ u, |b u| < π + ρ) : ∃ ψ, IsSqueeze E J ρ p τ b ψ := by
  obtain ⟨q, hqJ, hq⟩ := hJ.exists_projection hρ
  let ψ : ℝ × W → N := fun z => if |τ z.2 - π| ≤ c then p z.2 else
    J (q (p z.2), arg (E (p z.2)) + (squeezeAngle b z.1 (τ z.2) - τ z.2))
  have hfix : ∀ t {x}, b (x - π) = x - π → squeezeAngle b t x = x := fun t x h => by
    rw [squeezeAngle, h, sub_self, mul_zero, add_zero]
  -- the form of the isotopy near the ends
  have hend : ∀ w, π - ρ < |τ w - π| → ∃ k : ℝ, ∀ᶠ v in 𝓝 w, arg (E (p v)) = τ v - k ∧
      |arg (E (p v))| < ρ ∧ ∀ t, squeezeAngle b t (τ v) - k ∈ Ioo (-ρ) ρ ∧
        ψ (t, v) = J (q (p v), squeezeAngle b t (τ v) - k) := fun w hw => by
    obtain ⟨k, hk⟩ := exists_collarAngle hρ hb' hc hbc hbρ hw
    refine ⟨k, (hτ.continuous.continuousAt.eventually hk).mono fun v hv => ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := hv (hτρ v)
    rw [← hE] at h1
    have h4 : |arg (E (p v))| < ρ := by rw [h1]; exact abs_lt.2 h2
    refine ⟨h1, h4, fun t => ⟨h3 t, ?_⟩⟩
    by_cases h : |τ v - π| ≤ c
    · rw [hfix t (hbc _ h), ← h1, (hq _ h4).1]
      exact if_pos h
    · refine (if_neg h).trans ?_
      show J (q (p v), arg (E (p v)) + (squeezeAngle b t (τ v) - τ v)) = _
      rw [h1, sub_add_sub_cancel']
  have hβ : ContDiff ℝ ∞ fun y : ℝ × ℝ => squeezeAngle b y.1 y.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hb.comp (contDiff_snd.sub contDiff_const)).sub (contDiff_snd.sub contDiff_const)))
  have hqp : ∀ w, |arg (E (p w))| < ρ → ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun v => q (p v)) w := fun w h =>
    (hq _ h).2.comp w (hp.contMDiff w)
  have hmid : ∀ w, |τ w - π| < c → ∀ᶠ v in 𝓝 w, ∀ t, ψ (t, v) = p v := fun w h => by
    filter_upwards [(hτ.continuous.sub continuous_const).abs.continuousAt.eventually_mem
      (isOpen_Iio.mem_nhds h)] with v hv t
    exact if_pos (le_of_lt hv)
  have hfix' : ∀ t w, squeezeAngle b t (τ w) = τ w → ψ (t, w) = p w := fun t w h => by
    by_cases h' : |τ w - π| ≤ c
    · exact if_pos h'
    · obtain ⟨k, hk⟩ := hend w (hc.trans (lt_of_not_ge h'))
      obtain ⟨h1, h2, h3⟩ := hk.self_of_nhds
      rw [(h3 t).2, h, ← h1, (hq _ h2).1]
  refine ⟨ψ, fun z => ?_, fun w => ?_, fun t w => ?_, fun t w => ?_, fun t w h => ?_,
    fun t w s x hx h => ?_, fun {t w w'} h hτw => ?_⟩
  · rcases lt_or_ge |τ z.2 - π| c with h | h
    · refine (hp.contMDiff.comp contMDiff_snd z).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hmid z.2 h)] with y hy using hy y.1
    · obtain ⟨k, hk⟩ := hend z.2 (hc.trans_le h)
      refine (hJ.contMDiff.contMDiffAt.comp z ((ContMDiffAt.comp (g := fun v => q (p v)) z
        (hqp _ hk.self_of_nhds.2.1) contMDiffAt_snd).prodMk
        ((hβ.sub (contDiff_const (c := k))).contMDiff.contMDiffAt.comp z
          (contMDiffAt_fst.prodMk_space (hτ.comp contMDiff_snd z))))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually hk] with y hy using (hy.2.2 y.1).2
  · exact hfix' 0 w (by
      rw [squeezeAngle, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero])
  · have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) p w) :=
      ((hp w).mfderivToContinuousLinearEquiv (by simp)).injective
    rcases lt_or_ge |τ w - π| c with h | h
    · have h1 : (fun v => ψ (t, v)) =ᶠ[𝓝 w] p := (hmid w h).mono fun v hv => hv t
      rwa [h1.mfderiv_eq]
    · obtain ⟨k, hk⟩ := hend w (hc.trans_le h)
      obtain ⟨-, h0, h3⟩ := hk.self_of_nhds
      have hQ := (hqp w h0).mdifferentiableAt (by simp)
      have hd : HasDerivAt (fun x => squeezeAngle b t x - k)
          (1 + Real.smoothTransition t * (deriv b (τ w - π) - 1)) (τ w) :=
        ((hasDerivAt_id _).add ((((hb.differentiable (by simp) _).hasDerivAt.comp_sub_const (τ w)
          π).sub ((hasDerivAt_id _).sub_const π)).const_mul _)).sub_const k
      have h1 : (fun v => ψ (t, v)) =ᶠ[𝓝 w] fun v => J (q (p v), squeezeAngle b t (τ v) - k) :=
        hk.mono fun v hv => (hv.2.2 t).2
      have h2 : p =ᶠ[𝓝 w] fun v => J (q (p v), τ v - k) := hk.mono fun v hv => by
        show p v = J (q (p v), τ v - k)
        rw [← hv.1, (hq _ hv.2.1).1]
      have hJd : ∀ x, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J x := fun x =>
        hJ.contMDiff.mdifferentiableAt (by simp)
      have hpos : 0 < 1 + Real.smoothTransition t * (deriv b (τ w - π) - 1) := by
        rcases (Real.smoothTransition.le_one t).lt_or_eq with h | h
        · nlinarith [mul_nonneg (Real.smoothTransition.nonneg t) (hb' (τ w - π)).le]
        · rw [h]
          linarith [hb' (τ w - π)]
      rw [h1.mfderiv_eq]
      rw [h2.mfderiv_eq] at hinj
      have hτ' := hτ.mdifferentiableAt (x := w) (by simp)
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h4 := (injective_iff_map_eq_zero _).1 ((hJ.isLocalDiffeomorphAt _ _
        (h3 t).1).mfderivToContinuousLinearEquiv (by simp)).injective _
        ((mfderiv_collar hQ hτ' hd (hJd _) v).symm.trans hv)
      refine (injective_iff_map_eq_zero _).1 hinj v ?_
      refine (mfderiv_collar hQ hτ' ((hasDerivAt_id (τ w)).sub_const k) (hJd _) v).trans ?_
      have h5 : mvfderiv (𝓡 3) τ w v = 0 :=
        (mul_eq_zero.1 (congrArg Prod.snd h4)).resolve_left hpos.ne'
      have h6 : mfderiv (𝓡 3) (𝓡 2) (fun v => q (p v)) w v = 0 := congrArg Prod.fst h4
      rw [h5, mul_zero, h6]
      exact map_zero (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (q (p w), τ w - k))
  · by_cases h' : |τ w - π| ≤ c
    · rw [hfix t (hbc _ h'), hfix' t w (hfix t (hbc _ h')), hE]
    · obtain ⟨k, hk⟩ := hend w (hc.trans (lt_of_not_ge h'))
      obtain ⟨h1, h2, h3⟩ := hk.self_of_nhds
      have h4 : exp ((τ w - k : ℝ) * I) = exp (τ w * I) := by
        rw [← hE, ← (hq _ h2).1, h1, hJ.apply_eq _ _ (h1 ▸ abs_lt.1 h2)]
      rw [(h3 t).2, hJ.apply_eq _ _ (h3 t).1, ← sub_add_sub_cancel _ (τ w) k, ofReal_add, add_mul,
        exp_add, h4, ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
  · exact hfix' t w (hfix t h)
  · by_cases h' : |τ w - π| ≤ c
    · rw [hfix' t w (hfix t (hbc _ h')), hfix t (hbc _ h'), sub_self, add_zero]
      exact ⟨hx, h⟩
    · obtain ⟨k, hk⟩ := hend w (hc.trans (lt_of_not_ge h'))
      obtain ⟨h1, h2, h3⟩ := hk.self_of_nhds
      rw [h, hJ.arg_apply hρ s hx] at h1
      rw [h1, sub_add_sub_cancel']
      refine ⟨(h3 t).1, ?_⟩
      rw [(h3 t).2, h, hqJ s x hx]
  · by_cases h' : |τ w - π| ≤ c
    · rwa [hfix' t w (hfix t (hbc _ h')), hfix' t w' (hfix t (hbc _ (hτw ▸ h')))] at h
    · obtain ⟨k, hk⟩ := hend w (hc.trans (lt_of_not_ge h'))
      obtain ⟨k', hk'⟩ := hend w' (hc.trans (lt_of_not_ge (hτw ▸ h')))
      obtain ⟨h1, h2, h3⟩ := hk.self_of_nhds
      obtain ⟨h1', h2', h3'⟩ := hk'.self_of_nhds
      rw [(h3 t).2, (h3' t).2] at h
      have h4 := congrArg Prod.fst (hJ.injOn ⟨mem_univ _, (h3 t).1⟩ ⟨mem_univ _, (h3' t).1⟩ h)
      rw [← (hq _ h2).1, ← (hq _ h2').1, hE, hE, hτw]
      exact congrArg (fun s => J (s, _)) h4

end FurtherProofs.PropertyP
