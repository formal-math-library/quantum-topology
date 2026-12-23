/-
The self-crossings of an arc.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ClosedArc
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SelfWords
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.SelfTurning

/-!
# The self-crossings of an arc

An arc of a disc that starts inwards at a boundary point and stops outwards at one on its left is
closed up outside the disc.  The self-crossings of the closed curve are those of the arc.  So their
signed sum is given by the word of the arc among rays on the left of both ends, and by the turning
of its velocity.

## Main result

* `FurtherTheory.GoldmanTuraev.ClosedUp.exists_sum_self_crossings`.
-/

open Set
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable (K : Type*) [Field K]

/-- Sums over the pairs of pieces in their order. -/
theorem sum_fin_pairs {M : Type*} [AddCommGroup M] [Module K M] (m : ℕ) (u : ℕ → ℕ → K)
    (v : ℕ → ℕ → M) :
    (∑ P : Fin m, ∑ Q : Fin m, if P = Q then 0 else
      u P Q • (if P < Q then v P Q else 0)) =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, u i j • v i j := by
  rw [Finset.sum_comm, Finset.sum_range]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hfilter : (Finset.range m).filter (· < Q.val) = Finset.range Q := by
    ext i
    have := Q.isLt
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hfilter, Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun P _ => ?_
  rcases lt_trichotomy P Q with h | h | h
  · rw [if_neg h.ne, if_pos h, if_pos (Fin.lt_def.1 h)]
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h.ne', if_neg h.not_gt, if_neg (by omega), smul_zero]

namespace ClosedUp

variable {n : ℕ} {R : Rays n} {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
  {X V : ℝ → EuclideanSpace ℝ (Fin 2)} (Y : ClosedUp c ρ X V)
  (hsp : ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ R.space ∩ Metric.closedBall c ρ)
  (hne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0)
  (hreg : ∀ t ∈ Icc (0 : ℝ) 1, X t ∉ R.slit → V t 0 ≠ 0)
  (hfoot : ∀ k, R.foot k ∈ Metric.closedBall c ρ ∧ R.foot k 0 < X 1 0)

include Y hsp hne hreg hfoot in
/-- **The self-crossings of an arc.** -/
theorem exists_sum_self_crossings [CharZero K] (Z : Finset (ℝ × ℝ))
    (hZ : ∀ z, z ∈ Z ↔ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 < z.2 ∧ X z.1 = X z.2)
    (hin : ∀ z ∈ Z, z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ X z.1 ∈ R.slit ∧
      planeDet (V z.1) (V z.2) ≠ 0)
    {ψ : ℝ → ℝ} {q : ℤ} (hψ : IsAngleOn ψ V (Icc 0 1)) (hq : ψ 1 - ψ 0 = (2 * q - 1) * π) :
    ∃ (w : List (Letter n)) (a : ArcCrossings R X w) (idx : ℝ → ℕ),
      (∀ z ∈ Z, (idx z.1 ≤ w.length ∧ z.1 ∈ Ioo (a.time (idx z.1)) (a.time (idx z.1 + 1))) ∧
        idx z.2 ≤ w.length ∧ z.2 ∈ Ioo (a.time (idx z.2)) (a.time (idx z.2 + 1))) ∧
      ∑ z ∈ Z, ((SignType.sign (planeDet (V z.1) (V z.2)) : ℤ) : K) •
          cutLoop K w (idx z.1) (idx z.2) =
        -selfIntersection K (FreeGroup.mk w) - (q : K) • cutLoop K w 0 0 := by
  classical
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, (Y.rayCurve hsp hne hreg hfoot).pos t = X t ∧
      (Y.rayCurve hsp hne hreg hfoot).vel t = V t := Y.eq_arc
  obtain ⟨χ, hχ, hχπ⟩ : ∃ χ, IsAngleOn χ (Y.rayCurve hsp hne hreg hfoot).vel (Icc 1 (2 * π)) ∧
      χ (2 * π) - χ 1 = -π := Y.exists_angle
  -- the double points are those of the arc
  have hdouble : ∀ s t,
      (Y.rayCurve hsp hne hreg hfoot).pos s = (Y.rayCurve hsp hne hreg hfoot).pos t →
      Circle.exp s ≠ Circle.exp t → ∃ s' ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        Circle.exp s' = Circle.exp s ∧ Circle.exp t' = Circle.exp t := by
    intro s t h hst
    obtain ⟨s', hs', es, ps, -⟩ := Y.exists_param s
    obtain ⟨t', ht', et, pt, -⟩ := Y.exists_param t
    have hp : Y.pos s' = Y.pos t' := ps.trans (h.trans pt.symm)
    have hdisc : ∀ {u v}, u ∈ Ico 0 (2 * π) → v ∈ Icc (0 : ℝ) 1 → Y.pos u = Y.pos v → u ≤ 1 :=
      fun {u v} hu hv h => by
        by_contra! h1
        refine Y.notMem_disc u ⟨h1, hu.2⟩ ?_
        rw [h, (Y.eq_arc v hv).1]
        exact (hsp v hv).2
    rcases le_or_gt s' 1 with h1 | h1
    · exact ⟨s', ⟨hs'.1, h1⟩, t', ⟨ht'.1, hdisc ht' ⟨hs'.1, h1⟩ hp.symm⟩, es, et⟩
    · rcases le_or_gt t' 1 with h2 | h2
      · exact absurd (hdisc hs' ⟨ht'.1, h2⟩ hp) h1.not_ge
      · refine absurd ?_ hst
        rw [← es, ← et, Y.injOn ⟨h1.le, hs'.2.le⟩ ⟨h2.le, ht'.2.le⟩ hp]
  obtain ⟨w, a, _, rfl, d, hd, hlast, hletter⟩ := Y.exists_crossings hsp hne hreg hfoot
  let idx : ℝ → ℕ := fun t =>
    if h : ∃ i ≤ w.length, t ∈ Ioo (a.time i) (a.time (i + 1)) then h.choose else 0
  have hidx : ∀ t ∈ Ioo (0 : ℝ) 1, X t ∈ R.slit →
      idx t ≤ w.length ∧ t ∈ Ioo (a.time (idx t)) (a.time (idx t + 1)) := fun t ht hs => by
    have h := a.exists_gap ht hs
    simp only [idx, dif_pos h]
    exact h.choose_spec
  have hidxZ : ∀ z ∈ Z, (idx z.1 ≤ w.length ∧ z.1 ∈ Ioo (a.time (idx z.1)) (a.time (idx z.1 + 1))) ∧
      idx z.2 ≤ w.length ∧ z.2 ∈ Ioo (a.time (idx z.2)) (a.time (idx z.2 + 1)) := fun z hz =>
    ⟨hidx _ (hin z hz).1.1 (hin z hz).2.1,
      hidx _ (hin z hz).1.2 (((hZ z).1 hz).2.2 ▸ (hin z hz).2.1)⟩
  refine ⟨w, a, idx, hidxZ, ?_⟩
  clear_value idx
  generalize Y.rayCurve hsp hne hreg hfoot = C at *
  have hexp : ∀ {s t}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → Circle.exp s = Circle.exp t →
      s = t := fun {s t} hs ht h => by
    have := Real.pi_gt_three
    have e1 := RayCurve.param_exp (a := 0) (t := s) ⟨hs.1, by linarith [hs.2]⟩
    rw [h, RayCurve.param_exp ⟨ht.1, by linarith [ht.2]⟩] at e1
    exact e1.symm
  have hpos : ∀ {s t}, Circle.exp s = Circle.exp t → C.pos s = C.pos t ∧ C.vel s = C.vel t := by
    intro s t h
    obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 h
    exact ⟨C.periodic.int_mul j t, C.periodic_vel.int_mul j t⟩
  have hpair : ∀ s t, C.pos s = C.pos t → Circle.exp s ≠ Circle.exp t → ∃ z ∈ Z,
      (Circle.exp z.1 = Circle.exp s ∧ Circle.exp z.2 = Circle.exp t) ∨
        (Circle.exp z.1 = Circle.exp t ∧ Circle.exp z.2 = Circle.exp s) := by
    intro s t h hst
    obtain ⟨s', hs', t', ht', es, et⟩ := hdouble s t h hst
    have hX : X s' = X t' := by
      rw [← (harc s' hs').1, ← (harc t' ht').1, (hpos es).1, (hpos et).1, h]
    rcases lt_trichotomy s' t' with h1 | h1 | h1
    · exact ⟨(s', t'), (hZ _).2 ⟨⟨hs', ht'⟩, h1, hX⟩, Or.inl ⟨es, et⟩⟩
    · exact absurd (by rw [← es, ← et, h1]) hst
    · exact ⟨(t', s'), (hZ _).2 ⟨⟨ht', hs'⟩, h1, hX.symm⟩, Or.inr ⟨et, es⟩⟩
  have hslit : ∀ z ∈ Z, C.pos z.1 ∈
      (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst).slit := fun z hz => by
    have h1 := ((hZ z).1 hz).1.1
    rw [(harc _ h1).1]
    exact mem_slit_addRay.2 ⟨(hin z hz).2.1, Y.lt_foot (hsp _ h1).2⟩
  have hsep : ∀ s t, C.pos s = C.pos t → C.pos s ∉
      (addRay R Y.foot fun k => (hfoot k).2.trans Y.lt_foot_fst).slit →
      Circle.exp s = Circle.exp t := fun s t h hn => by
    by_contra hst
    obtain ⟨z, hz, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hpair s t h hst
    · exact hn ((hpos h1).1 ▸ hslit z hz)
    · exact hn (h ▸ (hpos h1).1 ▸ hslit z hz)
  have hdet : ∀ s t, C.pos s = C.pos t → Circle.exp s ≠ Circle.exp t →
      planeDet (C.vel s) (C.vel t) ≠ 0 := fun s t h hst => by
    obtain ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair s t h hst
    · have h3 := (hZ z).1 hz
      rw [← (hpos h1).2, ← (hpos h2).2, (harc _ h3.1.1).2, (harc _ h3.1.2).2]
      exact (hin z hz).2.2
    · have h3 := (hZ z).1 hz
      rw [← (hpos h1).2, ← (hpos h2).2, (harc _ h3.1.1).2, (harc _ h3.1.2).2]
      intro h4
      refine (hin z hz).2.2 ?_
      simp only [planeDet] at h4 ⊢
      linarith
  let S : Finset (Circle × Circle) :=
    Z.image (fun z => (Circle.exp z.1, Circle.exp z.2)) ∪
      Z.image fun z => (Circle.exp z.2, Circle.exp z.1)
  have hS : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔
      C.pos s = C.pos t ∧ Circle.exp s ≠ Circle.exp t := fun s t => by
    have key : ∀ z ∈ Z, C.pos z.1 = C.pos z.2 ∧ Circle.exp z.1 ≠ Circle.exp z.2 := fun z hz => by
      have h3 := (hZ z).1 hz
      exact ⟨by rw [(harc _ h3.1.1).1, (harc _ h3.1.2).1, h3.2.2],
        fun h => h3.2.1.ne (hexp h3.1.1 h3.1.2 h)⟩
    simp only [S, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩)
      · rw [← h1, ← h2, ← (hpos h1).1, ← (hpos h2).1]
        exact key z hz
      · rw [← h1, ← h2, ← (hpos h1).1, ← (hpos h2).1]
        exact ⟨(key z hz).1.symm, (key z hz).2.symm⟩
    · rintro ⟨h, hst⟩
      obtain ⟨z, hz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hpair s t h hst
      exacts [Or.inl ⟨z, hz, h1, h2⟩, Or.inr ⟨z, hz, h2, h1⟩]
  -- the parameters and gaps in the period of the crossings
  have htop := Y.top_mem
  have hlastt : d.time w.length = Y.top := by
    have := d.time_add (-1)
    rw [show (-1 : ℤ) + (w.length + 1 : ℕ) = w.length by push_cast; ring, hd] at this
    linarith
  have hparam : ∀ t ∈ Icc (0 : ℝ) 1, RayCurve.param (d.time (-1)) (Circle.exp t) = t :=
    fun t ht => RayCurve.param_exp ⟨by linarith [ht.1, htop.2], by linarith [ht.2, htop.1]⟩
  have hgap : ∀ {P : Fin (w.length + 1)} {t : ℝ}, t ∈ Ioo (d.time ((P : ℕ) - 1)) (d.time (P : ℕ)) →
      d.gapOf (Circle.exp t) = P := fun {P t} ht => by
    have h := RayCurve.param_exp (d.gap_subset_period ht)
    have h' := d.param_mem_gapOf (z := Circle.exp t) (by rw [h]; exact d.mem_slit_of_mem_gap ht)
    rw [h] at h'
    exact d.gap_unique h' ht
  have hidx' : ∀ t, idx t ≤ w.length ∧ t ∈ Ioo (a.time (idx t)) (a.time (idx t + 1)) →
      (d.gapOf (Circle.exp t) : ℕ) = idx t :=
    fun t ⟨h1, h2, h3⟩ => by
      rw [hgap (P := ⟨idx t, by omega⟩) ⟨?_, ?_⟩]
      · simp only
        rcases h : idx t with - | i
        · rw [h, a.time_zero] at h2
          simp only [Nat.cast_zero, zero_sub, hd]
          linarith [htop.2]
        · rw [Nat.cast_succ, add_sub_cancel_right, (hletter i (by omega)).1, ← h]
          exact h2
      · simp only
        rcases h1.eq_or_lt with h | h
        · rw [h, a.time_last] at h3
          rw [h, hlastt]
          linarith [htop.1]
        · rw [(hletter _ h).1]
          exact h3
  let L : Circle × Circle → ℝ × ℝ := fun z =>
    (RayCurve.param (d.time (-1)) z.1, RayCurve.param (d.time (-1)) z.2)
  let f : Circle × Circle → (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) := fun z =>
    ((SignType.sign (planeDet (C.vel (L z).1) (C.vel (L z).2)) : ℤ) : K) •
      if (L z).1 < (L z).2 then cutLoop K w (d.gapOf z.1) (d.gapOf z.2) else 0
  have hsum : ∑ z ∈ Z, ((SignType.sign (planeDet (V z.1) (V z.2)) : ℤ) : K) •
      cutLoop K w (idx z.1) (idx z.2) = ∑ z ∈ S, f z := by
    have hL : ∀ z ∈ Z, L (Circle.exp z.1, Circle.exp z.2) = z ∧
        L (Circle.exp z.2, Circle.exp z.1) = z.swap := fun z hz => by
      have h3 := (hZ z).1 hz
      exact ⟨Prod.ext (hparam _ h3.1.1) (hparam _ h3.1.2),
        Prod.ext (hparam _ h3.1.2) (hparam _ h3.1.1)⟩
    rw [← Finset.sum_subset (s₁ := Z.image fun z => (Circle.exp z.1, Circle.exp z.2))
      Finset.subset_union_left fun z hz hz' => ?_, Finset.sum_image fun z hz z' hz' h => ?_]
    · refine Finset.sum_congr rfl fun z hz => ?_
      have h3 := (hZ z).1 hz
      simp only [f, (hL z hz).1]
      rw [if_pos h3.2.1, hidx' _ (hidxZ z hz).1, hidx' _ (hidxZ z hz).2, (harc _ h3.1.1).2,
        (harc _ h3.1.2).2]
    · rw [← (hL z hz).1, h, (hL z' hz').1]
    · obtain ⟨z, hz₁, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 hz).resolve_left hz')
      simp only [f, (hL z hz₁).2, Prod.fst_swap, Prod.snd_swap]
      rw [if_neg ((hZ z).1 hz₁).2.1.not_gt, smul_zero]
  -- the angle
  obtain ⟨φ, r, hφ, hturn, -⟩ := exists_global_angle C.continuous_vel C.vel_ne_zero C.periodic_vel
  have hr : r = q - 1 := by
    have h1 := IsAngleOn.sub_eq_sub zero_le_one (fun t _ => C.vel_ne_zero t)
      ⟨hφ.1.mono (subset_univ _), fun t _ => hφ.2 t (mem_univ t)⟩
      (θ' := ψ) ⟨hψ.1, fun t ht => by rw [(harc t ht).2]; exact hψ.2 t ht⟩
    have h2 := IsAngleOn.sub_eq_sub (by linarith [Real.pi_gt_three] : 1 ≤ 2 * π)
      (fun t _ => C.vel_ne_zero t)
      ⟨hφ.1.mono (subset_univ _), fun t _ => hφ.2 t (mem_univ t)⟩ hχ
    have h3 := hturn 0
    rw [zero_add] at h3
    refine Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
    push_cast
    linarith
  have hf : ∀ (P Q : Fin (w.length + 1)) (s t : ℝ),
      s ∈ Ioo (d.time ((P : ℕ) - 1)) (d.time (P : ℕ)) →
      t ∈ Ioo (d.time ((Q : ℕ) - 1)) (d.time (Q : ℕ)) → C.pos s = C.pos t → s ≠ t →
      f (Circle.exp s, Circle.exp t) =
        ((SignType.sign (planeDet (C.vel s) (C.vel t)) : ℤ) : K) •
          if P = Q then (if s < t then cutLoop K w 0 0 else 0)
          else if P < Q then cutLoop K w P Q else 0 := fun P Q s t hs ht he hst => by
    simp only [f, L, RayCurve.param_exp (d.gap_subset_period hs),
      RayCurve.param_exp (d.gap_subset_period ht), hgap hs, hgap ht]
    congr 1
    by_cases hPQ : P = Q
    · subst hPQ
      rw [if_pos rfl, cutLoop_self, cutLoop_self]
    · rw [if_neg hPQ]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have := d.strictMono.lt_iff_lt.1 (hs.1.trans (h.trans ht.2))
        exact lt_of_le_of_ne (Fin.le_def.2 (by omega)) hPQ
      · exact hs.2.trans_le ((d.strictMono.monotone (by have := Fin.lt_def.1 h; omega)).trans
          ht.1.le)
  obtain ⟨N, hN, hN'⟩ := sum_self_crossings_turning (K := K) d hsep hdet S hS f
    (fun P Q => if P < Q then cutLoop K w P Q else 0) (cutLoop K w 0 0) 0 hf hφ hturn
  have hl : d.letter (-1) = (Fin.last n, true) := by
    rw [← hlast, ← d.letter_add (-1)]
    congr 1
    push_cast
    ring
  have hwords := sum_endLinking_eq_neg_selfIntersection (K := K) w
    (a := fun i => d.startEnd i) (b := fun i => d.lastEnd i) (h := fun i => d.height i)
    (o := d.startEnd 0) (o' := d.lastEnd w.length)
    (by simp [RayCurve.Crossings.lastEnd, hlast, Gap.entry])
    (by simp [RayCurve.Crossings.lastEnd, RayCurve.Crossings.startEnd, hlast, hl, Gap.entry,
      Gap.exit])
    rfl (fun i hi => by
      simp only [RayCurve.Crossings.startEnd, Nat.cast_succ, add_sub_cancel_right,
        (hletter i hi).2]
      rfl) rfl (fun i hi => by
      simp only [RayCurve.Crossings.lastEnd, (hletter i hi).2]
      rfl)
  have hexpo : (∑ P : Fin (w.length + 1), if (d.letter (P : ℕ)).2 then (1 : ℤ) else -1) =
      exponentSum w + 1 := by
    rw [Fin.sum_univ_castSucc, exponentSum, ← Fin.sum_univ_fun_getElem]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [Fin.val_castSucc, (hletter i i.isLt).2]
    · rw [Fin.val_last, hlast]
      rfl
  rw [hsum, hN, sum_fin_pairs K (w.length + 1) (fun i j => (endLinking (d.startEnd i)
    (d.lastEnd i) (d.startEnd j) (d.lastEnd j) : K) / 2) (fun i j => cutLoop K w i j), ← hwords,
    sub_zero]
  rw [hexpo, hr, Fin.sum_univ_eq_sum_range (fun P : ℕ => endSign (d.lastEnd P) (d.startEnd P))]
    at hN'
  have hN'' : (N : K) = ((∑ i ∈ Finset.range (w.length + 1),
      endSign (d.lastEnd i) (d.startEnd i) : ℤ) - exponentSum w + 1 : K) / 2 - q := by
    have h2 := congrArg (Int.cast : ℤ → K) hN'
    push_cast at h2 ⊢
    linear_combination h2 / 2
  rw [hN'']
  module

end ClosedUp

end FurtherTheory.GoldmanTuraev

end
