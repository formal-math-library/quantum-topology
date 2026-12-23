/-
Homotopies of loops on a circle times a line from patterns of orders.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Basic
import Canon.Lemmas.Homfly.FramedSkein.Union

/-!
# Homotopy of monotone links of the torus from the order pattern

Two loops with one monodromy and one winding are homotopic by a segment when at every angle any
two strands have either the same order of heights in both loops, or angles that lie in both loops
in the same gap between the multiples of `2π`.

## Main results

* `Homfly.TorusLoop.Homotopic.of_pattern`, `Homfly.TorusLoop.Homotopic.of_pattern_Ico`.
* `Homfly.TorusLoop.Homotopic.comp_add`: a loop is homotopic to its rotations.
* `Homfly.TorusLoop.loopClass_relabel`: relabelling the strands does not change the class.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {y h y' h' : Fin n → ℝ → ℝ}

/-- The two numbers lie in one open interval between neighbouring multiples of `2π`. -/
def SameGap (x x' : ℝ) : Prop :=
  ∃ l : ℤ, x ∈ Ioo (2 * Real.pi * l) (2 * Real.pi * (l + 1)) ∧
    x' ∈ Ioo (2 * Real.pi * l) (2 * Real.pi * (l + 1))

/-- The opposite numbers lie in one gap. -/
theorem SameGap.neg {x x' : ℝ} (H : SameGap x x') : SameGap (-x) (-x') := by
  obtain ⟨l, h1, h2⟩ := H
  exact ⟨-l - 1, ⟨by push_cast; linarith [h1.2], by push_cast; linarith [h1.1]⟩,
    ⟨by push_cast; linarith [h2.2], by push_cast; linarith [h2.1]⟩⟩

/-- Two positive numbers less than `2π` lie in one gap. -/
theorem sameGap_of_mem {x x' : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi))
    (hx' : x' ∈ Ioo 0 (2 * Real.pi)) : SameGap x x' :=
  ⟨0, by simpa using hx, by simpa using hx'⟩

/-- Moving both numbers by one multiple of `2π` keeps them in one gap. -/
theorem sameGap_add_int (x x' : ℝ) (j : ℤ) :
    SameGap (x + 2 * Real.pi * j) (x' + 2 * Real.pi * j) ↔ SameGap x x' := by
  constructor <;> rintro ⟨l, h1, h2⟩
  · exact ⟨l - j, ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩,
      ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩⟩
  · exact ⟨l + j, ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩,
      ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩⟩

/-- Between numbers of one gap there is no multiple of `2π`. -/
theorem SameGap.ne_int {x x' : ℝ} (H : SameGap x x') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (j : ℤ) :
    (1 - u) * x + u * x' ≠ (j : ℝ) * (2 * Real.pi) := by
  obtain ⟨l, h1, h2⟩ := H
  obtain ⟨e1, e2⟩ := convex_Ioo (2 * Real.pi * l) (2 * Real.pi * (l + 1)) h1 h2
    (sub_nonneg.2 hu.2) hu.1 (by ring)
  simp only [smul_eq_mul] at e1 e2
  intro he
  rw [he] at e1 e2
  have a1 : (l : ℝ) < j := by nlinarith [Real.pi_pos]
  have a2 : (j : ℝ) < ((l + 1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
  have b1 : l < j := by exact_mod_cast a1
  have b2 : j < l + 1 := by exact_mod_cast a2
  omega

/-- The windings of the strand `a` over a turn. -/
theorem exists_winding (H : IsLoop π y h) (a : Fin n) (θ : ℝ) :
    ∃ m : ℤ, y a (θ + 2 * Real.pi) = y (π a) θ + 2 * Real.pi * m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (H.shift_y a θ)
  exact ⟨m, by rw [hm]; ring⟩

/-- **The order pattern criterion.** -/
theorem Homotopic.of_pattern (H : IsLoop π y h) (hy' : ∀ a, ContDiff ℝ ∞ (y' a))
    (hh' : ∀ a, ContDiff ℝ ∞ (h' a))
    (hwind : ∀ a θ, y' a (θ + 2 * Real.pi) - y a (θ + 2 * Real.pi) = y' (π a) θ - y (π a) θ)
    (hsh : ∀ a θ, h' a (θ + 2 * Real.pi) = h' (π a) θ)
    (hp : ∀ θ a b, a ≠ b → 0 < (h a θ - h b θ) * (h' a θ - h' b θ) ∨
      SameGap (y a θ - y b θ) (y' a θ - y' b θ)) :
    Homotopic π y h y' h' := by
  refine ⟨fun u a θ => (1 - u) * y a θ + u * y' a θ, fun u a θ => (1 - u) * h a θ + u * h' a θ,
    fun a => ?_, fun a => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).mul ((H.contDiff_y a).comp contDiff_snd)).add
      (contDiff_fst.mul ((hy' a).comp contDiff_snd))
  · exact ((contDiff_const.sub contDiff_fst).mul ((H.contDiff_h a).comp contDiff_snd)).add
      (contDiff_fst.mul ((hh' a).comp contDiff_snd))
  · refine ⟨fun a => (contDiff_const.mul (H.contDiff_y a)).add (contDiff_const.mul (hy' a)),
      fun a => (contDiff_const.mul (H.contDiff_h a)).add (contDiff_const.mul (hh' a)),
      fun θ a b he hz => ?_, fun a θ => ?_, fun a θ => ?_⟩
    · by_contra hab
      rcases hp θ a b hab with hpz | hpy
      · exact convex_combination_ne_zero hpz hu.1 hu.2 (by linear_combination hz)
      · obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 he
        exact hpy.ne_int hu j (by linear_combination hj)
    · obtain ⟨m, hm⟩ := exists_winding H a θ
      refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
      linear_combination hm + u * hwind a θ
    · simp only [H.shift_h, hsh]
  all_goals funext a θ; simp

/-- The order pattern criterion needs to be checked only over one turn. -/
theorem Homotopic.of_pattern_Ico (H : IsLoop π y h) (σ : ℝ) (hy' : ∀ a, ContDiff ℝ ∞ (y' a))
    (hh' : ∀ a, ContDiff ℝ ∞ (h' a))
    (hwind : ∀ a θ, y' a (θ + 2 * Real.pi) - y a (θ + 2 * Real.pi) = y' (π a) θ - y (π a) θ)
    (hsh : ∀ a θ, h' a (θ + 2 * Real.pi) = h' (π a) θ)
    (hp : ∀ θ ∈ Ico σ (σ + 2 * Real.pi), ∀ a b, a ≠ b →
      0 < (h a θ - h b θ) * (h' a θ - h' b θ) ∨ SameGap (y a θ - y b θ) (y' a θ - y' b θ)) :
    Homotopic π y h y' h' := by
  refine Homotopic.of_pattern H hy' hh' hwind hsh fun θ a b hab => ?_
  obtain ⟨θ', rfl⟩ : ∃ θ', θ' + σ = θ := ⟨θ - σ, sub_add_cancel θ σ⟩
  refine forall_of_forall_Ico (π := π)
    (P := fun a b θ => 0 < (h a (θ + σ) - h b (θ + σ)) * (h' a (θ + σ) - h' b (θ + σ)) ∨
      SameGap (y a (θ + σ) - y b (θ + σ)) (y' a (θ + σ) - y' b (θ + σ))) ?_
    (fun θ hθ => hp _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) θ' a b hab
  intro a b θ₀
  simp only [add_right_comm θ₀ (2 * Real.pi) σ]
  generalize θ₀ + σ = θ
  obtain ⟨m, hm⟩ := exists_winding H a θ
  obtain ⟨m', hm'⟩ := exists_winding H b θ
  rw [H.shift_h, H.shift_h, hsh, hsh,
    show y a (θ + 2 * Real.pi) - y b (θ + 2 * Real.pi) =
      y (π a) θ - y (π b) θ + 2 * Real.pi * ((m - m' : ℤ) : ℝ) by
        push_cast; linear_combination hm - hm',
    show y' a (θ + 2 * Real.pi) - y' b (θ + 2 * Real.pi) =
      y' (π a) θ - y' (π b) θ + 2 * Real.pi * ((m - m' : ℤ) : ℝ) by
        push_cast; linear_combination hm - hm' + hwind a θ - hwind b θ,
    sameGap_add_int]

/-- A loop is homotopic to itself with the angle of the first circle moved by a periodic
amount. -/
theorem Homotopic.comp_add (H : IsLoop π y h) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    Homotopic π y h (fun a θ => y a (θ + g θ)) fun a θ => h a (θ + g θ) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 * g p.2 :=
    contDiff_snd.add (contDiff_fst.mul (hg.comp contDiff_snd))
  refine ⟨fun u a θ => y a (θ + u * g θ), fun u a θ => h a (θ + u * g θ),
    fun a => (H.contDiff_y a).comp hc, fun a => (H.contDiff_h a).comp hc, fun u _ => ?_,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a => (H.contDiff_y a).comp (contDiff_id.add (contDiff_const.mul hg)),
      fun a => (H.contDiff_h a).comp (contDiff_id.add (contDiff_const.mul hg)),
      fun θ a b => H.inj _ a b, fun a θ => ?_, fun a θ => ?_⟩
    · simp only [hper θ, add_right_comm θ (2 * Real.pi)]; exact H.shift_y a _
    · simp only [hper θ, add_right_comm θ (2 * Real.pi)]; exact H.shift_h a _
  all_goals funext a θ; simp

/-- A loop is homotopic to itself moved along the second circle. -/
theorem Homotopic.add_const (H : IsLoop π y h) (c : ℝ) :
    Homotopic π y h (fun a θ => y a θ + c) h := by
  refine ⟨fun u a θ => y a θ + u * c, fun _ => h,
    fun a => ((H.contDiff_y a).comp contDiff_snd).add (contDiff_fst.mul contDiff_const),
    fun a => (H.contDiff_h a).comp contDiff_snd, fun u _ => ?_, ?_, rfl, ?_, rfl⟩
  · refine ⟨fun a => (H.contDiff_y a).add contDiff_const, H.contDiff_h,
      fun θ a b he => H.inj θ a b ?_, fun a θ => ?_, H.shift_h⟩
    · rwa [Circle.exp_add, Circle.exp_add, mul_left_inj] at he
    · rw [Circle.exp_add, Circle.exp_add, H.shift_y]
  all_goals funext a θ; simp

/-- Relabelling the strands does not change the class of a loop. -/
theorem loopClass_relabel (H : IsLoop π y h) {n' : ℕ} (e : Fin n' ≃ Fin n)
    {π' : Equiv.Perm (Fin n')} {y' h' : Fin n' → ℝ → ℝ} (H' : IsLoop π' y' h')
    (hy : ∀ a θ, Circle.exp (y' a θ) = Circle.exp (y (e a) θ))
    (hh : ∀ a θ, h' a θ = h (e a) θ) : loopClass H' = loopClass H := by
  obtain ⟨ε, hε⟩ := exists_width H
  have hε' : IsWidth y' h' ε := ⟨hε.1, hε.2.1, fun θ a b τ hz hτ he => e.injective
    (hε.2.2 θ (e a) (e b) τ (by rw [← hh, ← hh, hz]) hτ
      (by rw [Circle.exp_add, ← hy, ← hy, ← Circle.exp_add, he]))⟩
  have hconj : ∀ b, e (π' b) = π (e b) := fun b => H.inj 0 _ _
    (by rw [← hy, ← H'.shift_y, hy, H.shift_y]) (by rw [← hh, ← H'.shift_h, hh, H.shift_h])
  have hiter : ∀ (k : ℕ) b, e ((⇑π')^[k] b) = (⇑π)^[k] (e b) := fun k b => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  have hper : ∀ b, Function.minimalPeriod π' b = Function.minimalPeriod π (e b) := fun b => by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
    show (⇑π')^[k] b = b ↔ (⇑π)^[k] (e b) = e b
    rw [← hiter, e.injective.eq_iff]
  have hpow : ∀ (q : ℤ) b, e ((π' ^ q) b) = (π ^ q) (e b) := fun q b => by
    have hp : π' = e.symm.permCongrHom π := Equiv.ext fun b => by
      simp [← hconj]
    rw [hp, ← map_zpow]
    simp
  have hsc : ∀ a b, π'.SameCycle a b ↔ π.SameCycle (e a) (e b) := fun a b =>
    exists_congr fun q => by rw [← hpow, e.injective.eq_iff]
  have hf : IsBase π fun c => e (cycleMin π' c) := fun k => by
    obtain ⟨c, hc, huniq⟩ := existsUnique_sameCycle_cycleMin π' (e.symm k)
    refine ⟨c, ?_, fun c' hc' => huniq c' ?_⟩
    · have := (hsc _ _).1 hc
      rwa [Equiv.apply_symm_apply] at this
    · show π'.SameCycle (cycleMin π' c') (e.symm k)
      rw [hsc, Equiv.apply_symm_apply]
      exact hc'
  rw [← mk_eq_loopClass H' hε' (existsUnique_sameCycle_cycleMin π'), ← mk_eq_loopClass H hε hf]
  exact OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun c => by
    funext p
    simp [band, angle, hper, Circle.exp_add, hy, hh]

end Homfly.TorusLoop
