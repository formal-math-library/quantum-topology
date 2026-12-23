/-
Holomorphic functions of the half plane with simple poles on the boundary have few zeros there.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.Analysis.Complex.RealLineReflection
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Real functions of the half plane with simple poles

A holomorphic function of the half plane that is real on the boundary, with at most simple poles at
`k` boundary points and bounded near infinity, is a constant and a combination of simple fractions.
So it has at most `k` zeros on the boundary, if it is not zero.

## Main results

* `KnotContact.eq_zero_of_isLittleO_pow`: entire functions of slow growth with many zeros.
* `KnotContact.eq_zero_of_simple_poles`: the functions of the half plane.
-/

open Asymptotics Bornology Filter Set Topology
open scoped ComplexConjugate

namespace KnotContact

/-- An entire function with more zeros than its growth allows is zero. -/
theorem eq_zero_of_isLittleO_pow {G : ℂ → ℂ} (hG : Differentiable ℂ G) (S : Finset ℂ)
    (h0 : ∀ z ∈ S, G z = 0) (h : G =o[cobounded ℂ] fun z => z ^ S.card) : G = 0 := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    simp only [Finset.card_empty, pow_zero] at h
    rw [isLittleO_one_iff, Metric.cobounded_eq_cocompact] at h
    exact funext fun z => hG.apply_eq_of_tendsto_cocompact z h
  | insert a S ha ih =>
    have hm (z : ℂ) : G z = (z - a) * dslope G a z := by
      have := sub_smul_dslope G a z
      rw [h0 a (by simp), sub_zero] at this
      exact this.symm
    have h1 : dslope G a = 0 := by
      refine ih (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
        hG.differentiableOn)) (fun z hz => ?_) ?_
      · exact (mul_eq_zero.1 ((hm z).symm.trans (h0 z (by simp [hz])))).resolve_left
          (sub_ne_zero.2 fun h => ha (h ▸ hz))
      · rw [Finset.card_insert_of_notMem ha] at h
        have h2 : (fun z : ℂ => z) =O[cobounded ℂ] fun z => z - a :=
          (isLittleO_const_id_cobounded (E'' := ℂ) a).right_isBigO_sub
        have h3 : (fun z : ℂ => (z - a)⁻¹) =O[cobounded ℂ] fun z => z⁻¹ := h2.inv_rev
          ((eventually_ne_cobounded (0 : ℂ)).mono fun z hz h => absurd h hz)
        refine (h3.mul_isLittleO h).congr' ?_ ?_
        · filter_upwards [eventually_ne_cobounded a] with z hz
          rw [hm, inv_mul_cancel_left₀ (sub_ne_zero.2 hz)]
        · filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
          rw [pow_succ', inv_mul_cancel_left₀ hz]
    exact funext fun z => by rw [hm, h1, Pi.zero_apply, mul_zero]

/-- A function of the half plane with `k` simple poles on the boundary and `k + 1` zeros there is
zero. -/
theorem eq_zero_of_simple_poles {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) {H : ℂ → ℂ}
    (hc : ContinuousOn H (puncturedHalf x)) (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ H z)
    (hr : ∀ t : ℝ, (∀ i, t ≠ x i) → (H t).im = 0)
    (hp : ∀ i, ∃ C r : ℝ, 0 < r ∧ ∀ z ∈ puncturedHalf x, ‖z - x i‖ < r → ‖H z‖ * ‖z - x i‖ ≤ C)
    (htop : ∃ C R : ℝ, ∀ z ∈ puncturedHalf x, R ≤ ‖z‖ → ‖H z‖ ≤ C) {t : Fin (k + 1) → ℝ}
    (ht : Function.Injective t) (htx : ∀ j i, t j ≠ x i) (h0 : ∀ j, H (t j) = 0) :
    ∀ z ∈ puncturedHalf x, H z = 0 := by
  set U : Set ℂ := {z | ∀ i, z ≠ x i} with hU
  have hfin (s : Finset (Fin k)) : IsOpen {z : ℂ | ∀ i ∈ s, z ≠ x i} := by
    rw [show {z : ℂ | ∀ i ∈ s, z ≠ x i} = ((fun i => (x i : ℂ)) '' s)ᶜ by ext z; simp [eq_comm]]
    exact (s.finite_toSet.image _).isClosed.isOpen_compl
  have hUo : IsOpen U := by simpa [hU] using hfin Finset.univ
  have hUs : ∀ z ∈ U, conj z ∈ U := fun z hz i h => hz i (by
    rw [← Complex.conj_conj z, h, Complex.conj_ofReal])
  have hUH : U ∩ {z | 0 ≤ z.im} = puncturedHalf x := inter_comm _ _
  obtain ⟨F, hF, hFH, hFc⟩ := RealLineReflection.exists_symmetric_extension hUo hUs
    (by rwa [hUH]) (fun z _ => hd z) fun z hz him => by
      have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [this]
      exact hr _ fun i h => hz i (this.trans (by rw [h]))
  rw [hUH] at hFH
  -- bounds for the extension
  have hboth {p : ℝ → ℂ → Prop} (h : ∀ z ∈ puncturedHalf x, p ‖H z‖ z)
      (hpc : ∀ c z, p c (conj z) → p c z) : ∀ z ∈ U, p ‖F z‖ z := fun z hz => by
    rcases le_total 0 z.im with h' | h'
    · have hz' : z ∈ puncturedHalf x := hUH ▸ ⟨hz, h'⟩
      exact hFH hz' ▸ h z hz'
    · have hz' : conj z ∈ puncturedHalf x := hUH ▸ ⟨hUs z hz, by simpa using h'⟩
      have := hFH hz' ▸ h (conj z) hz'
      rw [hFc z hz, RCLike.norm_conj] at this
      exact hpc _ _ this
  have hnc (z : ℂ) (y : ℝ) : ‖conj z - y‖ = ‖z - y‖ := by
    rw [← RCLike.norm_conj, map_sub, Complex.conj_conj, Complex.conj_ofReal]
  set Q : ℂ → ℂ := fun z => ∏ i, (z - x i) with hQ
  have hQd : Differentiable ℂ Q := by fun_prop
  have hG : Differentiable ℂ fun z => F z * Q z ^ 2 := fun z => by
    by_cases hz : z ∈ U
    · exact (hF.differentiableAt (hUo.mem_nhds hz)).mul ((hQd z).pow 2)
    obtain ⟨i, rfl⟩ : ∃ i, z = x i := by simpa [hU] using hz
    set s := {z : ℂ | ∀ j ∈ Finset.univ.erase i, z ≠ x j} with hs
    have hs' : s ∈ 𝓝 (x i : ℂ) := (hfin _).mem_nhds fun j hj h =>
      Finset.ne_of_mem_erase hj (hx (Complex.ofReal_injective h)).symm
    refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs').1
      ⟨fun w hw => ?_, ?_⟩).differentiableAt hs'
    · have hw' : w ∈ U := fun j => (eq_or_ne j i).elim (fun h => h ▸ hw.2)
        fun h => hw.1 j (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
      exact ((hF.differentiableAt (hUo.mem_nhds hw')).mul ((hQd w).pow 2)).differentiableWithinAt
    · obtain ⟨C, r, hr, hC⟩ := hp i
      set q : ℂ → ℂ := fun z => ∏ j ∈ Finset.univ.erase i, (z - x j)
      have hq (z : ℂ) : Q z = (z - x i) * q z :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have hC' : ∀ z ∈ U, ‖z - x i‖ < r → ‖F z‖ * ‖z - x i‖ ≤ C :=
        hboth (p := fun c z => ‖z - x i‖ < r → c * ‖z - x i‖ ≤ C) hC fun c z h => by rwa [hnc] at h
      have h1 : Tendsto (fun z : ℂ => |C| * (‖z - x i‖ * ‖q z‖ ^ 2)) (𝓝 (x i)) (𝓝 0) := by
        have : Continuous fun z : ℂ => |C| * (‖z - x i‖ * ‖q z‖ ^ 2) := by fun_prop
        simpa using this.tendsto (x i)
      have h2 : F (x i) * Q (x i) ^ 2 = 0 := by simp [hq]
      rw [ContinuousAt, h2]
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hs', Metric.ball_mem_nhds (x i : ℂ) hr] with z hz hzr
      rcases eq_or_ne z (x i) with rfl | hzi
      · rw [h2]
        simp
      · rw [norm_mul, norm_pow, hq, norm_mul, mul_pow, pow_two ‖z - x i‖]
        calc _ = ‖F z‖ * ‖z - x i‖ * (‖z - x i‖ * ‖q z‖ ^ 2) := by ring
          _ ≤ _ := by
            gcongr
            refine (hC' z (fun j => ?_) (mem_ball_iff_norm.1 hzr)).trans (le_abs_self C)
            exact (eq_or_ne j i).elim (fun h => h ▸ hzi)
              fun h => hz j (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)
  have hG0 : (fun z => F z * Q z ^ 2) = 0 := by
    classical
    let f : Fin k ⊕ Fin (k + 1) ↪ ℂ := ⟨fun j => (j.elim x t : ℝ), Complex.ofReal_injective.comp
      (hx.sumElim ht fun i j h => htx j i h.symm)⟩
    refine eq_zero_of_isLittleO_pow hG (Finset.univ.map f) (fun z hz => ?_) ?_
    · obtain ⟨j | j, -, rfl⟩ := Finset.mem_map.1 hz
      · have : Q (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        simp [f, this]
      · have : F (t j) = 0 := (hFH ⟨by simp, fun i h => htx j i (Complex.ofReal_injective h)⟩).trans
          (h0 j)
        simp [f, this]
    · obtain ⟨C, R, hC⟩ := htop
      have hC' : ∀ z ∈ U, R ≤ ‖z‖ → ‖F z‖ ≤ C :=
        hboth (p := fun c z => R ≤ ‖z‖ → c ≤ C) hC fun c z h => by rwa [RCLike.norm_conj] at h
      have h1 : F =O[cobounded ℂ] fun _ => (1 : ℂ) := by
        refine IsBigO.of_bound C ?_
        filter_upwards [eventually_all.2 fun i => eventually_ne_cobounded (x i : ℂ),
          tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hz hR
        simpa using hC' z hz hR
      have h2 : Q =O[cobounded ℂ] fun z => z ^ k := by
        have := IsBigO.finsetProd (s := Finset.univ) (l := cobounded ℂ)
          (f := fun i z => z - (x i : ℂ)) (g := fun (_ : Fin k) (z : ℂ) => z) fun i _ =>
            (isBigO_refl _ _).sub (isLittleO_const_id_cobounded (E'' := ℂ) (x i : ℂ)).isBigO
        simpa using this
      refine (h1.mul (h2.pow 2)).trans_isLittleO ?_
      have := isLittleO_pow_pow_cobounded_of_lt (R := ℂ) (p := k * 2) (q := k + (k + 1)) (by omega)
      simpa [← pow_mul] using this
  intro z hz
  have h1 : Q z ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hz.2 i)
  rw [← hFH hz]
  exact (mul_eq_zero.1 (congrFun hG0 z)).resolve_right (pow_ne_zero 2 h1)

end KnotContact
