/-
Limits of maps of the sphere with poles at `0` and `∞`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.LaurentMap

/-!
# Limits of polynomials

Polynomials of the same degree converge as maps of the sphere when their coefficients do so.  A sum
`p z + r (1 / z)` converges off `0` even when the degree of `r` falls in the limit.

## Main results

* `GromovWitten.tendsto_map_eval`, `GromovWitten.tendsto_laurentMap`.
-/

open Function Set OnePoint Filter Topology
open Canon.Models.RiemannSphereOnePoint Polynomial

noncomputable section

namespace GromovWitten

variable {α β : Type*} {l : Filter α} {m : Filter β} {p r : α → ℂ[X]} {p₀ r₀ : ℂ[X]} {d e : ℕ}

/-- Polynomials of bounded degree converge when their coefficients do so. -/
theorem tendsto_eval (hp : ∀ᶠ a in l, (p a).natDegree ≤ d) (hp₀ : p₀.natDegree ≤ d)
    (h : ∀ k, Tendsto (fun a => (p a).coeff k) l (𝓝 (p₀.coeff k))) {f : β → α} {g : β → ℂ} {z : ℂ}
    (hf : Tendsto f m l) (hg : Tendsto g m (𝓝 z)) :
    Tendsto (fun x => (p (f x)).eval (g x)) m (𝓝 (p₀.eval z)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp₀)]
  refine (tendsto_finsetSum _ fun k _ => ((h k).comp hf).mul (hg.pow k)).congr' ?_
  filter_upwards [hf.eventually hp] with x hx
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le hx) _).symm

/-- The points near `∞` are the inverses of those near `0`. -/
theorem nhds_infty : 𝓝 (∞ : OnePoint ℂ) = map (fun w : ℂ => sphereInv (w : OnePoint ℂ)) (𝓝 0) := by
  have h := (sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).map_nhds_eq
    (0 : ℂ)
  have h0 : sphereInvHomeomorph ((0 : ℂ) : OnePoint ℂ) = ∞ := sphereInv_zero
  rw [comp_apply, h0] at h
  exact h.symm

/-- The maps `p z + r (1 / z)` converge off `0` when the coefficients converge and the degree of `p`
does not change. -/
theorem tendsto_laurentMap (hd : 0 < d) (hp : ∀ᶠ a in l, (p a).natDegree = d)
    (hp₀ : p₀.natDegree = d) (hpc : ∀ k, Tendsto (fun a => (p a).coeff k) l (𝓝 (p₀.coeff k)))
    (hr : ∀ᶠ a in l, (r a).natDegree ≤ e) (hr₀ : r₀.natDegree ≤ e)
    (hrc : ∀ k, Tendsto (fun a => (r a).coeff k) l (𝓝 (r₀.coeff k))) {x : OnePoint ℂ}
    (hx : x ≠ ((0 : ℂ) : OnePoint ℂ)) :
    Tendsto (fun y : α × OnePoint ℂ => laurentMap (p y.1) (r y.1) y.2) (l ×ˢ 𝓝 x)
      (𝓝 (laurentMap p₀ r₀ x)) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [laurentMap_infty, nhds_infty, prod_map_right, tendsto_map'_iff, ← nhds_infty]
    have h1 : ∀ k, Tendsto (fun a => (p a).reverse.coeff k) l (𝓝 (p₀.reverse.coeff k)) := by
      intro k
      rw [coeff_reverse, hp₀]
      refine (hpc _).congr' ?_
      filter_upwards [hp] with a ha
      rw [coeff_reverse, ha]
    have h2 : Tendsto (fun y : α × ℂ => (p y.1).reverse.eval y.2 + y.2 ^ d * (r y.1).eval y.2)
        (l ×ˢ 𝓝 0) (𝓝 (p₀.reverse.eval 0 + 0 ^ d * r₀.eval 0)) :=
      (tendsto_eval (hp.mono fun a ha => (reverse_natDegree_le _).trans ha.le)
        ((reverse_natDegree_le _).trans hp₀.le) h1 tendsto_fst tendsto_snd).add
          ((tendsto_snd.pow d).mul (tendsto_eval hr hr₀ hrc tendsto_fst tendsto_snd))
    have h3 : p₀.reverse.eval 0 + 0 ^ d * r₀.eval 0 ≠ 0 := by
      rw [zero_pow hd.ne', zero_mul, add_zero]
      exact eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt (hd.trans_eq hp₀.symm))
    have h4 : Tendsto (fun y : α × ℂ => sphereInv ((y.2 ^ d *
        ((p y.1).reverse.eval y.2 + y.2 ^ d * (r y.1).eval y.2)⁻¹ : ℂ) : OnePoint ℂ)) (l ×ˢ 𝓝 0)
        (𝓝 ∞) := by
      have h5 := (tendsto_snd.pow d).mul (h2.inv₀ h3)
      rw [zero_pow hd.ne', zero_mul] at h5
      have h6 := ((continuous_sphereInv.comp OnePoint.continuous_coe).tendsto 0).comp h5
      rwa [comp_apply, sphereInv_zero] at h6
    refine h4.congr' ?_
    filter_upwards [h2.eventually_ne h3, tendsto_fst.eventually hp] with y hy hpy
    rw [← hpy] at hy ⊢
    exact (laurentMap_sphereInv_coe (hpy ▸ hd) hy).symm
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (by rw [h])
    rw [OnePoint.nhds_coe_eq, laurentMap_coe hz, prod_map_right, tendsto_map'_iff]
    have h1 := (tendsto_eval (hp.mono fun a ha => ha.le) hp₀.le hpc (tendsto_fst (g := 𝓝 z))
      tendsto_snd).add (tendsto_eval hr hr₀ hrc (tendsto_fst (g := 𝓝 z)) (tendsto_snd.inv₀ hz))
    refine ((OnePoint.continuous_coe.tendsto _).comp h1).congr' ?_
    filter_upwards [tendsto_snd.eventually_ne hz] with y hy
    exact (laurentMap_coe hy).symm

/-- Polynomials of the same degree converge on the sphere when their coefficients do so. -/
theorem tendsto_map_eval (hd : 0 < d) (hp : ∀ᶠ a in l, (p a).natDegree = d)
    (hp₀ : p₀.natDegree = d) (hpc : ∀ k, Tendsto (fun a => (p a).coeff k) l (𝓝 (p₀.coeff k)))
    (x : OnePoint ℂ) :
    Tendsto (fun y : α × OnePoint ℂ => OnePoint.map (fun z => (p y.1).eval z) y.2) (l ×ˢ 𝓝 x)
      (𝓝 (OnePoint.map (fun z => p₀.eval z) x)) := by
  induction x using OnePoint.rec with
  | infty =>
    have h := tendsto_laurentMap hd hp hp₀ hpc (r := fun _ => 0) (r₀ := 0) (e := 0) (by simp)
      (by simp) (fun k => tendsto_const_nhds) (OnePoint.infty_ne_coe 0)
    rw [laurentMap_infty] at h
    refine h.congr' ?_
    filter_upwards [tendsto_snd.eventually_ne (OnePoint.infty_ne_coe (0 : ℂ))] with y hy
    rw [laurentMap, if_neg hy]
    simp
  | coe z =>
    rw [OnePoint.nhds_coe_eq, prod_map_right, tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto _).comp
      (tendsto_eval (hp.mono fun a ha => ha.le) hp₀.le hpc tendsto_fst tendsto_snd)

end GromovWitten
