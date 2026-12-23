/-
One sheet more in a collar.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Splitting
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DualCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Sheets

/-!
# One sheet more

Each fibre of `F` in a collar of the fibre over `1` has a collar itself.  Let a map `G` turn often
in the first collar.  At any place there is such a fibre, around which `G` has one sheet more than a
map that agrees with `G` elsewhere.

## Main results

* `FurtherProofs.PropertyP.IsCollar.rotate`: the collars of the other fibres.
* `FurtherProofs.PropertyP.IsCollar.exists_hasMoreSheet`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {b F : N → ℂ} {c : S × ℝ → N}
  {ρ : ℝ} {g : S → ℂ}

/-- **A collar of another fibre** in a collar of the fibre over `1`. -/
theorem IsCollar.rotate (hc : IsCollar F c ρ) (hρ : ρ ≤ Real.pi) {t₀ r : ℝ} (hr : 0 < r)
    (h : -ρ ≤ t₀ - r ∧ t₀ + r ≤ ρ) :
    IsCollar (fun x => exp (-t₀ * I) * F x) (fun p => c (p.1, t₀ + p.2)) r := by
  have h1 : ∀ {t}, t ∈ Ioo (-r) r → t₀ + t ∈ Ioo (-ρ) ρ := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : S × ℝ => (p.1, t₀ + p.2) :=
    ((Diffeomorph.refl (𝓡 2) S ∞).prodCongr
      (Diffeomorph.mk (Equiv.addLeft t₀) (contDiff_const.add contDiff_id).contMDiff
        (contDiff_const.add contDiff_id).contMDiff)).isLocalDiffeomorph
  refine ⟨hr, hc.contMDiff.comp hd.contMDiff, fun p hp p' hp' hpp => ?_, fun s t ht => ?_,
    fun s t ht => ?_, fun x hx => ?_⟩
  · have := hc.injOn (show (p.1, t₀ + p.2) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp.2⟩)
      (show (p'.1, t₀ + p'.2) ∈ univ ×ˢ Ioo (-ρ) ρ from ⟨mem_univ _, h1 hp'.2⟩) hpp
    exact Prod.ext (Prod.ext_iff.1 this).1 (add_left_cancel (Prod.ext_iff.1 this).2)
  · exact (hd (s, t)).comp _ _ (hc.isLocalDiffeomorphAt s _ (h1 ht))
  · rw [hc.apply_eq s _ (h1 ht), ← exp_add]
    push_cast
    ring_nf
  · set z : ℂ := exp (-t₀ * I) * F x with hz
    have h2 : F x ≠ 0 := fun h => by
      obtain ⟨s, hs⟩ := hc.exists_eq x (by rw [h, arg_zero, abs_zero]; exact hc.pos)
      rw [h, arg_zero] at hs
      have h3 := hc.apply_eq s 0 ⟨neg_lt_zero.2 hc.pos, hc.pos⟩
      rw [hs, h] at h3
      exact exp_ne_zero _ h3.symm
    have h3 := h1 (abs_lt.1 hx)
    have h4 : F x = ‖z‖ * exp ((t₀ + arg z : ℝ) * I) := by
      rw [ofReal_add, add_mul, exp_add, mul_left_comm, norm_mul_exp_arg_mul_I, hz, ← mul_assoc,
        ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]
    have h5 : arg (F x) = t₀ + arg z := by
      rw [h4, arg_real_mul _ (norm_pos_iff.2 (mul_ne_zero (exp_ne_zero _) h2)), arg_exp_mul_I,
        toIocMod_eq_self]
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    obtain ⟨s, hs⟩ := hc.exists_eq x (h5 ▸ abs_lt.2 h3)
    exact ⟨s, h5 ▸ hs⟩

/-- **One sheet more.**  If `G` turns often in a collar, it has one sheet more than some other map
around some fibre at any place of the collar. -/
theorem IsCollar.exists_hasMoreSheet (hb : Continuous b) (hb1 : ∀ x, ‖b x‖ = 1)
    (hc : IsCollar F c ρ) (hρ : ρ < Real.pi) (hg : IsCrossing g fun s => b (c (s, 0))) {τ η : ℝ}
    (hη : 0 < η) (hτ : -ρ < τ - η ∧ τ + η < ρ) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ {κ : ℂ} {G : N → ℂ}, ‖κ‖ = 1 →
      (∀ s, ∀ t ∈ Ioo (τ - η) (τ + η), G (c (s, t)) = g s * (κ * exp (n * t * I))) →
      ∃ (t₀ r : ℝ) (B : N → ℂ) (μ ν : ℝ → ℝ), |t₀ - τ| + r < η ∧
        HasMoreSheet b (fun x => exp (-t₀ * I) * F x) B G (fun p => c (p.1, t₀ + p.2)) r g μ ν := by
  have hπ := Real.pi_pos
  obtain ⟨l, hl, hl0, hl1, hlπ, C, hC⟩ := exists_step (half_pos hη) 1
  simp only [Nat.cast_one, mul_one] at hl1 hlπ
  obtain ⟨K, hK⟩ := exists_nat_gt (max C (10 * Real.pi / η))
  refine ⟨K, fun n hn κ G hκ hG => ?_⟩
  have hnK : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hnC : C < n := ((le_max_left _ _).trans_lt hK).trans_le hnK
  have hnη : 10 * Real.pi < n * η :=
    (div_lt_iff₀ hη).1 (((le_max_right _ _).trans_lt hK).trans_le hnK)
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (lt_trans (by positivity) hnη) hη.le
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, κ = exp (θ * I) := ⟨arg κ, by
    have := norm_mul_exp_arg_mul_I κ
    rwa [hκ, ofReal_one, one_mul, eq_comm] at this⟩
  -- a fibre where the second factor is one
  obtain ⟨t₀, m, ht₀, hm⟩ : ∃ (t₀ : ℝ) (m : ℤ), |t₀ - τ| < η / 2 ∧
      θ + n * t₀ = m * (2 * Real.pi) := by
    let y : ℝ := (n * τ + θ) / (2 * Real.pi)
    refine ⟨(round y * (2 * Real.pi) - θ) / n, round y, ?_, by field_simp; ring⟩
    have h1 : (round y * (2 * Real.pi) - θ) / n - τ = -((y - round y) * (2 * Real.pi) / n) := by
      simp only [y]
      field_simp
      ring
    rw [h1, abs_neg, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hn0, div_lt_iff₀ hn0]
    nlinarith [abs_sub_round y]
  have hτ₀ := abs_lt.1 ht₀
  let A : N → ℂ := fun x => exp (-t₀ * I) * F x
  have hA : IsCollar A (fun p => c (p.1, t₀ + p.2)) (η / 2) :=
    hc.rotate hρ.le (half_pos hη) ⟨by linarith, by linarith⟩
  have hηπ : η / 2 < Real.pi := by linarith
  have hν : ContDiff ℝ ∞ fun t : ℝ => n * t := contDiff_const.mul contDiff_id
  have hdν : ∀ t, HasDerivAt (fun t : ℝ => n * t) n t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (n : ℝ)
  have hG' : ∀ s, ∀ t ∈ Ioo (-(η / 2)) (η / 2), G (c (s, t₀ + t)) = g s * exp ((n * t : ℝ) * I) :=
    fun s t ht => by
    rw [hG s _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ← exp_add,
      ← one_mul (exp ((n * t : ℝ) * I)), ← exp_eq_one_iff.2 ⟨m, rfl⟩, ← exp_add]
    have : (θ + n * t₀ : ℂ) = m * (2 * Real.pi) := by exact_mod_cast hm
    congr 2
    push_cast
    linear_combination I * this
  refine ⟨t₀, η / 2, fun x => G x * exp (-l (arg (A x)) * I), fun t => n * t - l t,
    fun t => n * t, by linarith, ⟨hA, hηπ, ?_, hν.sub hl, hν, fun t => ?_, fun t => ?_, ?_, ?_,
      fun {t} ht => ?_, fun {t} ht => ?_, ?_, ?_, fun s t ht => ?_, hG', fun x hx => ?_⟩⟩
  · obtain ⟨γ, h1, h2, h3, h4⟩ := hg.exists_curve
    have h5 := h1.continuous
    exact { hg with exists_curve := ⟨γ, h1, h2, h3, HasDegree.of_homotopy
      (C := fun u t => c (γ t, u)) (hb.comp (hc.contMDiff.continuous.comp (by fun_prop)))
      (fun _ _ => hb1 _) (fun u t => by simp only [h1.periodic t]) (u := 0) h4 (t₀ + 0)⟩ }
  · rw [((hdν t).fun_sub (hl.differentiable (by simp) t).hasDerivAt).deriv]
    linarith [hC t]
  · rw [(hdν t).deriv]
    exact hn0
  · rw [mul_zero, hlπ, zero_sub, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
  · rw [hlπ]
    ring
  · rw [hl0 t ht, sub_zero]
  · rw [hl1 t ht, sub_add_cancel]
  · rw [hl0 _ (by linarith), hlπ]
    linarith
  · rw [hl1 (η / 2) (by linarith), hlπ]
    linarith
  · simp only
    rw [hA.arg_apply hηπ.le s ht, hG' s t ht, mul_assoc, ← exp_add]
    push_cast
    ring_nf
  · suffices exp (-l (arg (A x)) * I) = 1 by rw [this, mul_one]
    rcases le_abs.1 hx with h | h
    · rw [hl1 _ h, exp_eq_one_iff]
      exact ⟨-1, by push_cast; ring⟩
    · rw [hl0 _ (by linarith), ofReal_zero, neg_zero, zero_mul, exp_zero]

end FurtherProofs.PropertyP
