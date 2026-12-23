import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly.Transport
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Path
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Generic
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum

/-!
# Values along a generic loop of balls

If values exist at valid levels, do not depend on them, and correspond across each of the finitely
many times of a generic path without valid levels, then every orientation-preserving
diffeomorphism of space which keeps the unit ball is equivalent to the identity as a marking.

## Main results

* `HandleCalculus.Gamma4.markingEquiv_refl_of_valuation`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Valid levels exist where no two tangencies share a height. -/
theorem exists_isValid_of_no_pair {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hfin : {x | ∃ τ, IsTangency (φ '' unitBall) x τ}.Finite)
    (hno : ∀ x τ y υ, IsTangency (φ '' unitBall) x τ → IsTangency (φ '' unitBall) y υ →
      x.2 = y.2 → x = y) : ∃ A : Finset ℝ, IsValid A (φ '' unitBall) :=
  exists_isValid_of_finite hfin fun x τ y υ hx hy hxy => by
    obtain rfl := hno x τ y υ hx hy hxy
    exact hx.mul_pos hy

/-- A property known near one end of an interval and passed on near every point to all nearby
points, whenever it holds at a nearby point of a dense set, holds near the other end. -/
theorem forall_near_of_chain {P : ℝ → Prop} {S : Set ℝ} (hS : S.Finite)
    (hstep : ∀ a ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |s - a| < ε → |t - a| < ε → s ∉ S → P s → P t)
    (h0 : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < ε → P t) : P 1 := by
  -- every interval around a point contains a point off the finite set
  have hgood : ∀ a ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ s ∈ Icc (0 : ℝ) 1, |s - a| < ε ∧ s ∉ S := by
    intro a ha ε hε
    have hlt : max 0 (a - ε) < min 1 (a + ε) :=
      max_lt (lt_min one_pos (by linarith [ha.1])) (lt_min (by linarith [ha.2]) (by linarith))
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := ((Ioo_infinite hlt).sdiff hS).nonempty
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    exact ⟨s, ⟨h1.1.le, h2.1.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩, hs⟩
  set Q : Icc (0 : ℝ) 1 → Prop := fun a =>
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - a| < ε → P t
  have hQ : IsLocallyConstant Q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    obtain ⟨ε, hε, hε'⟩ := hstep a a.2
    filter_upwards [Metric.ball_mem_nhds a (half_pos hε)] with b hb
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hb
    have hba : |(a : ℝ) - b| < ε / 2 := by rwa [abs_sub_comm]
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨δ, hδ, hδ'⟩
    · obtain ⟨s, hsI, hs, hsS⟩ := hgood b b.2 (min δ (ε / 2)) (lt_min hδ (half_pos hε))
      rw [lt_min_iff] at hs
      have hsa : |s - a| < ε :=
        (abs_sub_le s b a).trans_lt (by linarith)
      exact ⟨ε, hε, fun t ht hta => hε' s t hsI ht hsa hta hsS (hδ' s hsI hs.1)⟩
    · obtain ⟨s, hsI, hs, hsS⟩ := hgood a a.2 (min δ ε) (lt_min hδ hε)
      rw [lt_min_iff] at hs
      exact ⟨ε / 2, half_pos hε, fun t ht htb => hε' s t hsI ht hs.2
        ((abs_sub_le t b a).trans_lt (by linarith)) hsS (hδ' s hsI hs.1)⟩
  have h := hQ.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨ε, hε, hP⟩ := h0
  obtain ⟨δ, hδ, hδ'⟩ := h.mp ⟨ε, hε, fun t ht htε => hP t ht (by
    have := (abs_lt.1 htε).2
    simpa using this)⟩
  exact hδ' 1 (right_mem_Icc.2 zero_le_one) (by simpa using hδ)

/-- **From the valuation to the criterion.** -/
theorem markingEquiv_refl_of_valuation
    (hex : ∀ A B, IsBall B → IsValid A B → ∃ φ, IsValueOn A B φ)
    (huniq : ∀ A A' B φ φ', IsBall B → IsValid A B → IsValid A' B → IsValueOn A B φ →
      IsValueOn A' B φ' → MarkingEquiv φ φ')
    (hexch : ∀ Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath Φ → (∀ t, IsPositive (Φ t)) →
      ∀ t₀ : ℝ, {x | ∃ τ, IsTangency (Φ t₀ '' unitBall) x τ}.Finite →
      (∀ x τ y υ z ρ, IsTangency (Φ t₀ '' unitBall) x τ → IsTangency (Φ t₀ '' unitBall) y υ →
        IsTangency (Φ t₀ '' unitBall) z ρ → x.2 = y.2 → x.2 = z.2 → x = y ∨ x = z ∨ y = z) →
      (∀ x τ y υ, IsTangency (Φ t₀ '' unitBall) x τ → IsTangency (Φ t₀ '' unitBall) y υ →
        x.2 = y.2 → x ≠ y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun (Φ t₀)) x w = 0 →
          (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun (Φ t₀))) x w (v, 0) = 0) → w = 0) →
      (∀ᶠ t in 𝓝[≠] t₀, ∀ x τ y υ, IsTangency (Φ t '' unitBall) x τ →
        IsTangency (Φ t '' unitBall) y υ → x.2 = y.2 → x = y) →
      (∀ A, ¬ IsValid A (Φ t₀ '' unitBall)) →
      ∃ ε > 0, ∀ t t' : ℝ, |t - t₀| < ε → |t' - t₀| < ε → ∀ (B B' : Finset ℝ)
        (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValid B (Φ t '' unitBall) →
        IsValid B' (Φ t' '' unitBall) → IsValueOn B (Φ t '' unitBall) φ →
        IsValueOn B' (Φ t' '' unitBall) φ' →
        MarkingEquiv (φ.trans ((Φ t).symm.trans (Φ t'))) φ')
    (k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (hk : IsPositive k) (hkD : k '' unitBall = unitBall) :
    MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) := by
  -- a path from the identity to `k` which rests at both ends
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hk.exists_path
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσ0 : ∀ t ≤ (1 / 4 : ℝ), σ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨Θ, hΘ, -, hP, hgen⟩ := exists_generic_path (hΦ.reparam hσ)
  set Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Φ (σ t)).trans Θ
  have hΨ : IsDiffeoPath Ψ := (hΦ.reparam hσ).trans_const Θ
  have hpos : ∀ t, IsPositive (Ψ t) := fun t =>
    (IsPositive.of_path hΦ (IsPositive.refl.of_eventuallyEq (x := (0 : ℂ × ℝ))
      (Eventually.of_forall hΦ0) : IsPositive (Φ 0)) _).trans hΘ
  set S := {t ∈ Icc (0 : ℝ) 1 | ∃ x τ y υ, IsTangency (Ψ t '' unitBall) x τ ∧
    IsTangency (Ψ t '' unitBall) y υ ∧ x.2 = y.2 ∧ x ≠ y}
  have hno : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → ∀ x τ y υ, IsTangency (Ψ t '' unitBall) x τ →
      IsTangency (Ψ t '' unitBall) y υ → x.2 = y.2 → x = y := fun t ht htS x τ y υ hx hy hxy =>
    by_contra fun hne => htS ⟨ht, x, τ, y, υ, hx, hy, hxy, hne⟩
  have hvalid : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → ∃ A : Finset ℝ, IsValid A (Ψ t '' unitBall) :=
    fun t ht htS => exists_isValid_of_no_pair (hgen t ht).1 (hno t ht htS)
  -- the ends are one ball without pairs
  have hend : Ψ 1 '' unitBall = Ψ 0 '' unitBall := by
    show (Φ (σ 1)).trans Θ '' unitBall = (Φ (σ 0)).trans Θ '' unitBall
    rw [image_trans, image_trans, hσ1, hσ0 0 (by norm_num), image_congr fun p _ => hΦ1 p, hkD,
      image_congr fun p _ => hΦ0 p, image_id']
  obtain ⟨A₀, hA₀⟩ : ∃ A : Finset ℝ, IsValid A (Ψ 0 '' unitBall) := by
    obtain ⟨s, ⟨hs1, hs2⟩, hsS⟩ :=
      ((Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).sdiff hP).nonempty
    obtain ⟨A, hA⟩ := hvalid s ⟨hs1.le, by linarith⟩ hsS
    refine ⟨A, ?_⟩
    show IsValid A ((Φ (σ 0)).trans Θ '' unitBall)
    rw [hσ0 0 (by norm_num), ← hσ0 s hs2.le]
    exact hA
  obtain ⟨φ₀, hφ₀⟩ := hex A₀ _ ⟨Ψ 0, hpos 0, rfl⟩ hA₀
  set m₀ := φ₀.trans (Ψ 0).symm
  let Pp : ℝ → Prop := fun t => ∀ A φ, IsValid A (Ψ t '' unitBall) →
    IsValueOn A (Ψ t '' unitBall) φ → MarkingEquiv (φ.trans (Ψ t).symm) m₀
  have hlocal : ∀ a ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ t t' : ℝ, |t - a| < ε → |t' - a| < ε →
      ∀ (B B' : Finset ℝ) (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)), IsValid B (Ψ t '' unitBall) →
      IsValid B' (Ψ t' '' unitBall) → IsValueOn B (Ψ t '' unitBall) φ →
      IsValueOn B' (Ψ t' '' unitBall) φ' →
      MarkingEquiv (φ.trans (Ψ t).symm) (φ'.trans (Ψ t').symm) := by
    intro a ha
    have hconv : ∀ (t t' : ℝ) (φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)),
        MarkingEquiv (φ.trans ((Ψ t).symm.trans (Ψ t'))) φ' →
        MarkingEquiv (φ.trans (Ψ t).symm) (φ'.trans (Ψ t').symm) := fun t t' φ φ' h =>
      (MarkingEquiv.of_eqOn fun p _ => ((Ψ t').symm_apply_apply _).symm).trans (h.comp_left _)
    by_cases hA : ∃ A, IsValid A (Ψ a '' unitBall)
    · obtain ⟨A, hA⟩ := hA
      obtain ⟨ε, hε, h⟩ := eventually_markingEquiv_of_isValid hΨ hpos hex huniq hA
      exact ⟨ε, hε, fun t t' ht ht' B B' φ φ' hB hB' hφ hφ' =>
        hconv t t' φ φ' (h t t' ht ht' B B' φ φ' hB hB' hφ hφ')⟩
    have ha' : a ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ha.1.lt_of_ne fun e => hA ⟨A₀, e ▸ hA₀⟩, ha.2.lt_of_ne fun e => hA ⟨A₀, ?_⟩⟩
      rw [e, hend]
      exact hA₀
    have hev : ∀ᶠ t in 𝓝[≠] a, ∀ x τ y υ, IsTangency (Ψ t '' unitBall) x τ →
        IsTangency (Ψ t '' unitBall) y υ → x.2 = y.2 → x = y := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ha'.1 ha'.2),
        nhdsWithin_le_nhds ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          (show a ∈ (S \ {a})ᶜ from fun h => h.2 rfl)),
        self_mem_nhdsWithin] with t ht htS hta
      exact hno t (Ioo_subset_Icc_self ht) fun h => htS ⟨h, hta⟩
    obtain ⟨ε, hε, h⟩ := hexch Ψ hΨ hpos a (hgen a ha).1 (hgen a ha).2.1 (hgen a ha).2.2 hev
      (not_exists.1 hA)
    exact ⟨ε, hε, fun t t' ht ht' B B' φ φ' hB hB' hφ hφ' =>
      hconv t t' φ φ' (h t t' ht ht' B B' φ φ' hB hB' hφ hφ')⟩
  have h1 : Pp 1 := by
    refine forall_near_of_chain hP (fun a ha => ?_) ?_
    · obtain ⟨ε, hε, h⟩ := hlocal a ha
      refine ⟨ε, hε, fun s t hs _ hsa hta hsS hPs A φ hA hφ => ?_⟩
      obtain ⟨A', hA'⟩ := hvalid s hs hsS
      obtain ⟨φ', hφ'⟩ := hex A' _ ⟨Ψ s, hpos s, rfl⟩ hA'
      exact (h t s hta hsa A A' φ φ' hA hA' hφ hφ').trans (hPs A' φ' hA' hφ')
    · obtain ⟨ε, hε, h⟩ := hlocal 0 (left_mem_Icc.2 zero_le_one)
      refine ⟨ε, hε, fun t ht htε A φ hA hφ => h t 0 ?_ (by simpa using hε) A A₀ φ φ₀ hA hA₀ hφ hφ₀⟩
      rwa [sub_zero, abs_of_nonneg ht.1]
  have hA₁ : IsValid A₀ (Ψ 1 '' unitBall) := hend ▸ hA₀
  have hm : MarkingEquiv (m₀.trans k.symm) m₀ :=
    (MarkingEquiv.of_eqOn fun p _ => by
      show k.symm ((Ψ 0).symm (φ₀ p)) = (Φ (σ 1)).symm (Θ.symm (φ₀ p))
      rw [hσ1, show (Ψ 0).symm (φ₀ p) = (Φ (σ 0)).symm (Θ.symm (φ₀ p)) from rfl,
        hσ0 0 (by norm_num), show (Φ 0).symm (Θ.symm (φ₀ p)) = Θ.symm (φ₀ p) from
          ((Φ 0).symm_apply_eq).2 (hΦ0 _).symm]
      refine (((Φ 1).symm_apply_eq).2 ?_).symm
      show Θ.symm (φ₀ p) = Φ 1 (k.symm (Θ.symm (φ₀ p)))
      rw [hΦ1, k.apply_symm_apply]).trans (h1 A₀ φ₀ hA₁ (hend ▸ hφ₀))
  have hm₀ : m₀ '' unitBall = unitBall := by
    obtain ⟨-, -, -, -, -, himg, -⟩ := hφ₀
    rw [image_trans, himg, symm_image_image]
  have hm₀' : m₀.symm '' unitBall = unitBall := by
    conv_lhs => rw [← hm₀]
    exact symm_image_image m₀ _
  have h3 : MarkingEquiv (m₀.symm.trans (m₀.trans k.symm)) (m₀.symm.trans m₀) :=
    hm.comp_right hm₀'
  have h2 : MarkingEquiv k.symm (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) := by
    refine (MarkingEquiv.of_eqOn fun p _ => ?_).trans (h3.trans (.of_eqOn fun p _ => ?_))
    · show k.symm p = k.symm (m₀ (m₀.symm p))
      rw [m₀.apply_symm_apply]
    · exact m₀.apply_symm_apply p
  exact ((MarkingEquiv.of_eqOn fun p _ => rfl).trans
    ((h2.comp_left k).symm.trans (.of_eqOn fun p _ => k.apply_symm_apply p)))

end HandleCalculus.Gamma4

end
