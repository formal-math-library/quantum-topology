/-
A framed cover over the discs round the critical values.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Body
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.PowerEnds
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders

/-!
# Over a critical value

Over a punctured disc round a critical value a framed cover consists of one disc on which the
function is a square and of discs on which it is bijective.

## Main results

* `GromovWitten.FramedCover.exists_isPowerEnds`.
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

/-- The order of a power. -/
theorem order_eq_of_zpow {g : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) {k : ℤ}
    (hg : ∀ᶠ u in 𝓝[≠] 0, g u = c * u ^ k) : RiemannSurface.order g 0 = (k : WithTop ℤ) := by
  have h : MeromorphicAt (fun u : ℂ => c * u ^ k) 0 := by fun_prop
  change meromorphicOrderAt g 0 = _
  rw [meromorphicOrderAt_congr hg, meromorphicOrderAt_eq_int_iff h]
  exact ⟨fun _ => c, analyticAt_const, hc, by simp [mul_comm]⟩

namespace FramedCover

variable (C : FramedCover b w)

/-- **The covering near a critical value.** -/
theorem exists_isPowerEnds (hb : Injective b) (j : Fin r) {ρ : ℝ} (hρ : 0 < ρ)
    (hρb : ∀ l, b l ∈ ball (b j) ρ → l = j) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (A : Fin m → ℂ → C.body),
      IsPowerEnds C.proj (fun v => b j + ρ * v) k A ∧ ∑ a with k a ≠ 1, k a = 2 := by
  classical
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hF : ∀ x, (C.toFun x - b j) / ρ ∈ ball (0 : ℂ) 1 ↔ C.toFun x ∈ ball (b j) ρ := fun x => by
    simp [dist_eq_norm, abs_of_pos hρ, div_lt_one hρ]
  have : Nonempty C.carrier := C.connectedSpace.toNonempty
  obtain ⟨m, k, A, hk, hFA, hAd, hAi, hAdisj, hAU⟩ := exists_discs
    (S := (range C.pole)ᶜ) (F := fun x => (C.toFun x - b j) / ρ)
    (finite_range C.pole).isClosed.isOpen_compl
    (fun x hx => ((show DifferentiableAt ℂ (fun z => (z - b j) / ρ) _ by
      fun_prop).mdifferentiableAt.comp x (C.mdifferentiableAt hx)).mdifferentiableWithinAt)
    (fun x hx hxr => by
      have hnb : C.toFun x ∉ range b := by
        rintro ⟨l, hl⟩
        obtain rfl := hρb l (hl ▸ (hF x).1 (mem_ball_zero_iff.2 hxr.2))
        exact ne_zero_of_mem_ring le_rfl hxr (by rw [hl, sub_self, zero_div])
      refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (C.isLocalDiffeomorphAt hx hnb)
        (isLocalDiffeomorphAt_of_deriv_ne_zero (h := fun z => (z - b j) / ρ)
          (Eventually.of_forall fun z => by fun_prop) ?_)
      simp [hρC])
    (fun x hx hx0 hev => by
      have := (tendsto_chartAt_symm_punctured x).neBot
      obtain ⟨y, hy, hy'⟩ := ((C.eventually_ne hx).and (hev.filter_mono nhdsWithin_le_nhds)).exists
      exact hy (sub_left_injective ((div_left_inj' hρC).1 hy')))
    (fun K hK hKc => by
      convert C.isCompact_preimage (hKc.image (f := fun v => b j + ρ * v) (by fun_prop)) using 2
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · exact fun h => ⟨_, h, by field_simp; ring⟩
      · rintro ⟨v, hv, hvx⟩
        rwa [← hvx, add_sub_cancel_left, mul_div_cancel_left₀ _ hρC])
  have hAF : ∀ a, ∀ u ∈ ball (0 : ℂ) 1,
      A a u ∉ range C.pole ∧ C.toFun (A a u) = b j + ρ * u ^ k a := fun a u hu =>
    ⟨(hAU.subset (mem_iUnion.2 ⟨a, u, hu, rfl⟩)).1, by
      have := hFA a u hu
      rw [div_eq_iff hρC] at this
      linear_combination this⟩
  have hball : ∀ {u : ℂ}, u ∈ ring 0 1 → u ∈ ball (0 : ℂ) 1 := fun hu => mem_ball_zero_iff.2 hu.2
  have hbody : ∀ a, ∀ u ∈ ring 0 1, A a u ∈ C.body := fun a u hu => by
    refine ⟨(hAF a u (hball hu)).1, ?_⟩
    rintro ⟨l, hl⟩
    have hu' := (pow_mem_ring_iff (hk a)).2 hu
    rw [← hFA a u (hball hu)] at hu'
    obtain rfl := hρb l (hl ▸ (hF _).1 (hball hu'))
    exact ne_zero_of_mem_ring le_rfl hu' (by rw [hl, sub_self, zero_div])
  set A' : Fin m → ℂ → C.body := fun a u =>
    if h : A a u ∈ C.body then ⟨A a u, h⟩ else Classical.arbitrary _
  have hA' : ∀ a, ∀ u ∈ ring 0 1, (A' a u : C.carrier) = A a u := fun a u hu => by
    simp only [A', dif_pos (hbody a u hu)]
  refine ⟨m, k, A', ⟨hk, fun a u hu => ?_, fun a => ?_, fun a u hu v hv h => ?_, fun a a' haa => ?_,
    fun y hy => ?_⟩, ?_⟩
  · exact (congrArg C.toFun (hA' a u hu)).trans (hAF a u (hball hu)).2
  · refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr (f := A a) (fun u hu => ?_)
      (hA' a))
    exact (hAd a u (hball hu)).contMDiffAt.continuousAt.continuousWithinAt
  · exact hAi a (hball hu) (hball hv) (by rw [← hA' a u hu, ← hA' a v hv, h])
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    exact disjoint_left.1 (hAdisj haa) ⟨u, hball hu, rfl⟩
      ⟨v, hball hv, by rw [← hA' a u hu, ← hA' a' v hv, h]⟩
  · obtain ⟨v, hv, hvy⟩ := hy
    have hvy : b j + ρ * v = C.toFun y := hvy
    have hv' : (C.toFun y - b j) / ρ = v := by
      rw [div_eq_iff hρC]
      linear_combination -hvy
    obtain ⟨a, u, hu, hay⟩ := mem_iUnion.1 (hAU.symm.subset ⟨y.2.1, by
      rw [mem_preimage, hv']
      exact hball hv⟩)
    have hu' : u ∈ ring 0 1 := (pow_mem_ring_iff (hk a)).1 (by
      rw [← hFA a u hu, hay, hv']
      exact hv)
    exact ⟨a, u, hu', Subtype.ext ((hA' a u hu').trans hay)⟩
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hA0 : ∀ a, C.toFun (A a 0) = b j := fun a => by
      rw [(hAF a 0 h0).2, zero_pow (hk a).ne', mul_zero, add_zero]
    have hord : ∀ a, RiemannSurface.order (fun y => C.toFun y - C.toFun (A a 0)) (A a 0) =
        ((k a : ℤ) : WithTop ℤ) := fun a => by
      refine (order_comp_isLocalDiffeomorphAt (hAd a 0 h0) _).symm.trans (order_eq_of_zpow hρC ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0)] with u hu
      rw [comp_apply, hA0, (hAF a u hu).2, add_sub_cancel_left, zpow_natCast]
    obtain ⟨a₀, u, hu, ha₀⟩ := mem_iUnion.1 (hAU.symm.subset (show C.crit j ∈ _ from
      ⟨fun ⟨i, hi⟩ => C.isSimpleCover.mark_ne i j hi, by simp [C.apply_crit]⟩))
    have hk2 : ∀ a, k a = if a = a₀ then 2 else 1 := fun a => by
      have h := hord a
      split_ifs with haa
      · subst haa
        have hu0 : u = 0 := eq_zero_of_pow_eq_zero (n := k a) (by
          rw [← hFA a u hu, ha₀, C.apply_crit, sub_self, zero_div])
        rw [← hu0, ha₀, C.isSimpleCover.order_crit, WithTop.coe_inj] at h
        omega
      · rw [C.isSimpleCover.order_eq_one _ (fun i hi => (hAF a 0 h0).1 ⟨i, hi⟩) fun l hl => ?_,
          WithTop.coe_inj] at h
        · omega
        · have hlj := hA0 a
          rw [← hl, C.apply_crit] at hlj
          obtain rfl := hb hlj
          exact disjoint_left.1 (hAdisj haa) ⟨0, h0, hl.symm⟩ ⟨u, hu, ha₀⟩
    rw [Finset.sum_eq_single a₀] <;> simp +contextual [hk2]

end FramedCover

end GromovWitten
