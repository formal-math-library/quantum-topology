/-
The self-crossings of a closed curve collected by the gaps of its word.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.CurveCrossings
import Canon.Lemmas.GoldmanTuraev.Geometry.SelfGap

/-!
# Self-crossings by gaps

The ordered self-crossings of a closed curve between two different gaps count the linkings of the
gaps.  Those within one gap come in pairs of opposite signs, and when the velocity has a periodic
angle their number is read from the ends of the gaps and the exponent sum.

## Main results

* `GoldmanTuraev.RayCurve.sum_self_crossings`: a curve crossing the rays.
* `GoldmanTuraev.RayCurve.sum_self_crossings_of_slit`: a curve off the rays.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev.RayCurve

open Gap

variable {n : ℕ} {R : Rays n} {X : RayCurve R} {k : ℕ}

/-- Exchanging two vectors changes the sign of their determinant. -/
theorem sign_planeDet_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    (SignType.sign (planeDet v u) : ℤ) = -(SignType.sign (planeDet u v) : ℤ) := by
  rw [show planeDet v u = -planeDet u v by simp only [planeDet]; ring, Left.sign_neg]
  cases SignType.sign (planeDet u v) <;> simp

/-- The difference of the values at the ends of the gaps of a periodic function cancels. -/
theorem sum_sub_eq_zero_of_periodic {f : ℤ → ℝ} (hf : Function.Periodic f (k : ℤ)) :
    ∑ P : Fin k, (f (P : ℕ) - f ((P : ℕ) - 1)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun P : ℕ => f P - f ((P : ℤ) - 1))]
  have h := Finset.sum_range_sub (fun P : ℕ => f ((P : ℤ) - 1)) k
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero] at h
  rw [h, ← hf (0 - 1), show (0 : ℤ) - 1 + k = k - 1 by ring, sub_self]

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- **Self-crossings by gaps.** -/
theorem sum_self_crossings (c : X.Crossings k)
    (hsep : ∀ s t, X.pos s = X.pos t → X.pos s ∉ R.slit → Circle.exp s = Circle.exp t)
    (hdet : ∀ s t, X.pos s = X.pos t → Circle.exp s ≠ Circle.exp t →
      planeDet (X.vel s) (X.vel t) ≠ 0)
    (S : Finset (Circle × Circle))
    (hS : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔
      X.pos s = X.pos t ∧ Circle.exp s ≠ Circle.exp t)
    (f : Circle × Circle → M) (Ψ : Fin k → Fin k → M) (A B : M)
    (hf : ∀ (P Q : Fin k) (s t : ℝ),
      s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) →
      t ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ)) → X.pos s = X.pos t → s ≠ t →
      f (Circle.exp s, Circle.exp t) =
        ((SignType.sign (planeDet (X.vel s) (X.vel t)) : ℤ) : K) •
          if P = Q then (if s < t then A else B) else Ψ P Q) :
    ∃ N : ℤ, ∑ z ∈ S, f z = (∑ P : Fin k, ∑ Q : Fin k, if P = Q then 0 else
        ((endLinking (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) (c.startEnd (Q : ℕ))
          (c.lastEnd (Q : ℕ)) : K) / 2) • Ψ P Q) + (N : K) • (A - B) ∧
      ∀ φ : ℝ → ℝ, IsAngleOn φ X.vel univ → Function.Periodic φ (2 * π) →
        2 * N = (∑ P : Fin k, endSign (c.lastEnd (P : ℕ)) (c.startEnd (P : ℕ))) -
          ∑ P : Fin k, if (c.letter (P : ℕ)).2 then 1 else -1 := by
  classical
  let L : Circle × Circle → ℝ × ℝ := fun z => (param (c.time (-1)) z.1, param (c.time (-1)) z.2)
  have hL : ∀ z ∈ S, X.pos (L z).1 = X.pos (L z).2 ∧ Circle.exp (L z).1 ≠ Circle.exp (L z).2 :=
    fun z hz => (hS _ _).1 (by simpa [L, exp_param] using hz)
  have hin : ∀ z ∈ S, X.pos (L z).1 ∈ R.slit := fun z hz => by
    by_contra h
    exact (hL z hz).2 (hsep _ _ (hL z hz).1 h)
  have hL₁ : ∀ z ∈ S, (L z).1 ∈ Ioo (c.time ((c.gapOf z.1 : ℕ) - 1)) (c.time (c.gapOf z.1 : ℕ)) :=
    fun z hz => c.param_mem_gapOf (hin z hz)
  have hL₂ : ∀ z ∈ S, (L z).2 ∈ Ioo (c.time ((c.gapOf z.2 : ℕ) - 1)) (c.time (c.gapOf z.2 : ℕ)) :=
    fun z hz => c.param_mem_gapOf ((hL z hz).1 ▸ hin z hz)
  have hback : ∀ (P Q : Fin k) (s t : ℝ), s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) →
      t ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ)) → X.pos s = X.pos t → s ≠ t →
      ∃ z ∈ S, c.gapOf z.1 = P ∧ c.gapOf z.2 = Q ∧ L z = (s, t) := by
    intro P Q s t hs ht he hne
    have e1 := param_exp (c.gap_subset_period hs)
    have e2 := param_exp (c.gap_subset_period ht)
    have hmem := (hS s t).2 ⟨he, fun h => hne (by rw [← e1, h, e2])⟩
    have e : L (Circle.exp s, Circle.exp t) = (s, t) := by simp [L, e1, e2]
    have g1 := hL₁ _ hmem
    have g2 := hL₂ _ hmem
    rw [e] at g1 g2
    exact ⟨_, hmem, c.gap_unique g1 hs, c.gap_unique g2 ht, e⟩
  let F : Fin k → Fin k → Finset (Circle × Circle) := fun P Q =>
    S.filter fun z => (c.gapOf z.1, c.gapOf z.2) = (P, Q)
  have hF : ∀ {P Q z}, z ∈ F P Q → z ∈ S ∧ c.gapOf z.1 = P ∧ c.gapOf z.2 = Q := fun {P Q z} hz => by
    simpa [F] using hz
  have hFmk : ∀ {P Q z}, z ∈ S → c.gapOf z.1 = P → c.gapOf z.2 = Q → z ∈ F P Q :=
    fun {P Q z} h1 h2 h3 => Finset.mem_filter.2 ⟨h1, Prod.ext h2 h3⟩
  have hinj : ∀ T : Finset (Circle × Circle), InjOn L T := fun T a _ b _ h =>
    Prod.ext (param_injective _ (congrArg Prod.fst h)) (param_injective _ (congrArg Prod.snd h))
  let σ : Circle × Circle → ℤ := fun z =>
    (SignType.sign (planeDet (X.vel (L z).1) (X.vel (L z).2)) : ℤ)
  have hfv : ∀ {P Q z}, z ∈ F P Q →
      f z = (σ z : K) • if P = Q then (if (L z).1 < (L z).2 then A else B) else Ψ P Q := by
    intro P Q z hz
    obtain ⟨hzS, rfl, rfl⟩ := hF hz
    rw [← hf _ _ _ _ (hL₁ z hzS) (hL₂ z hzS) (hL z hzS).1 fun h => (hL z hzS).2 (by rw [h])]
    simp [L, exp_param]
  let T : Fin k → Finset (Circle × Circle) := fun P => (F P P).filter fun z => (L z).1 < (L z).2
  refine ⟨∑ P, ∑ z ∈ T P, σ z, ?_, fun φ hφ hper => ?_⟩
  · rw [← Finset.sum_fiberwise S (fun z => (c.gapOf z.1, c.gapOf z.2)) f, Fintype.sum_prod_type,
      Int.cast_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P), ← Finset.add_sum_erase
      (s := (Finset.univ : Finset (Fin k))) (a := P) (f := fun Q => if P = Q then 0 else
        ((endLinking (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) (c.startEnd (Q : ℕ))
          (c.lastEnd (Q : ℕ)) : K) / 2) • Ψ P Q) (Finset.mem_univ P), if_pos rfl, zero_add,
      add_comm]
    congr 1
    · -- different gaps
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hPQ : P ≠ Q := (Finset.ne_of_mem_erase hQ).symm
      have hne : (P : ℕ) ≠ Q := fun e => hPQ (Fin.ext e)
      rw [if_neg hPQ]
      show ∑ z ∈ F P Q, f z = _
      rw [Finset.sum_congr rfl fun z hz => (hfv hz).trans (by rw [if_neg hPQ]), ← Finset.sum_smul]
      congr 1
      obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℤ, (δ = 0 ∨ δ = k) ∧ ((P : ℕ) : ℤ) < (Q : ℕ) + δ ∧
          ((Q : ℕ) : ℤ) + δ < (P : ℕ) + k := by
        rcases hne.lt_or_gt with h | h
        exacts [⟨0, Or.inl rfl, by omega, by omega⟩, ⟨k, Or.inr rfl, by omega, by omega⟩]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, δ = m * k := by
        rcases hδ with h | h
        exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
      have htime : ∀ i, c.time (i + δ) = c.time i + m * (2 * π) := fun i => by
        rw [hm, c.time_add_mul]
      have hletter : ∀ i, c.letter (i + δ) = c.letter i := fun i => by
        rcases hδ with h | h <;> simp [h, c.letter_add]
      have hheight : ∀ i, c.height (i + δ) = c.height i := fun i => by
        rcases hδ with h | h <;> simp [h, c.height_add]
      let L' : Circle × Circle → ℝ × ℝ := fun z => ((L z).1, (L z).2 + m * (2 * π))
      have hper' : ∀ t : ℝ, X.pos (t + m * (2 * π)) = X.pos t := X.periodic.int_mul m
      have hvel' : ∀ t : ℝ, X.vel (t + m * (2 * π)) = X.vel t := X.periodic_vel.int_mul m
      have hQd : ((Q : ℕ) : ℤ) + δ - 1 = ((Q : ℕ) : ℤ) - 1 + δ := by ring
      have hb0 : c.time ((P : ℕ) : ℤ) ≤ c.time ((Q : ℕ) + δ - 1) :=
        c.strictMono.monotone (by omega)
      have hb1 : c.time ((Q : ℕ) + δ) ≤ c.time ((P : ℕ) - 1) + 2 * π := by
        rw [← c.time_add]; exact c.strictMono.monotone (by omega)
      have hray : ∀ s t, X.pos s ∉ R.slit → X.pos s = X.pos t → t - s ∈ Ioo 0 (2 * π) → False := by
        intro s t hs he ht
        obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hsep s t he hs).symm
        have h3 : (0 : ℤ) < j := by
          have : (0 : ℝ) < (j : ℝ) * (2 * π) := by linarith [ht.1]
          exact_mod_cast (pos_iff_pos_of_mul_pos this).2 Real.two_pi_pos
        have h4 : j < 1 := by
          have h5 : (j : ℝ) * (2 * π) < ((1 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith [ht.2]
          exact_mod_cast lt_of_mul_lt_mul_right h5 Real.two_pi_pos.le
        omega
      have key := two_mul_sum_sign_eq_endLinking (Y := X) (c.time_sub_one_lt (P : ℕ))
        (c.time_sub_one_lt ((Q : ℕ) + δ)) (c.crossesAt ((P : ℕ) - 1)) (c.crossesAt (P : ℕ))
        (c.crossesAt ((Q : ℕ) + δ - 1)) (c.crossesAt ((Q : ℕ) + δ))
        (fun _ h => c.mem_slit_of_mem_gap h) (fun _ h => c.mem_slit_of_mem_gap h)
        (continuous_chord X.continuous_vel) (c := chordFactor)
        (fun v hv hgood => X.chord_eventually_eq (v := v) ?_) ?_ ((F P Q).image L') (fun v => ?_)
        fun v hv => ?_
      · have hinj' : InjOn L' (F P Q) := fun a ha b hb h => hinj _ ha hb
          (Prod.ext (congrArg Prod.fst h :) (by simpa [L'] using congrArg Prod.snd h))
        rw [Finset.sum_image hinj'] at key
        simp only [L', hvel'] at key
        rw [Crossings.startEnd, Crossings.lastEnd, Crossings.startEnd, Crossings.lastEnd,
          Crossings.height, Crossings.height, ← hheight ((Q : ℕ) - 1), ← hheight ((Q : ℕ)),
          ← hletter ((Q : ℕ) - 1), ← hletter ((Q : ℕ)), ← hQd, Crossings.height, Crossings.height,
          ← key, ← Int.cast_sum]
        push_cast
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        simp [σ]
      · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hv
        refine ⟨lt_of_le_of_ne (by linarith) fun e => ?_, lt_of_le_of_ne (by linarith) fun e => ?_⟩
        · have e' : v.1 = v.2 := by linarith
          have e'' : v.1 = c.time (P : ℕ) := le_antisymm a2 (by linarith)
          exact c.notMem_slit (P : ℕ) (e'' ▸ hgood (congrArg X.pos e'))
        · have e' : v.2 = v.1 + 2 * π := by linarith
          have e'' : v.1 = c.time ((P : ℕ) - 1) := le_antisymm (by linarith) a1
          exact c.notMem_slit ((P : ℕ) - 1) (e'' ▸ hgood (by rw [e', X.periodic]))
      · -- common ends
        intro a ha b hb he
        have hP1 := c.time_sub_one_lt (P : ℕ)
        have hQ1 := c.time_sub_one_lt ((Q : ℕ) + δ)
        rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
        · exact (hray _ _ (c.notMem_slit _) he ⟨by linarith, by linarith⟩).elim
        · obtain rfl := List.mem_singleton.1 hb
          have e : ((Q : ℕ) : ℤ) + δ = (P : ℕ) - 1 + k := by
            by_contra h
            refine hray _ _ (c.notMem_slit _) he ⟨by linarith, ?_⟩
            have := c.strictMono (show ((Q : ℕ) : ℤ) + δ < (P : ℕ) - 1 + k by omega)
            rw [c.time_add] at this
            simp only
            linarith
          simp only [e, c.time_add, c.letter_add, chord_add_period X.hasDerivAt X.continuous_vel
            X.periodic, X.periodic_vel _]
          have h := c.vel_sign ((P : ℕ) - 1)
          cases hb' : (c.letter (((P : ℕ) : ℤ) - 1)).2 <;>
            simp [hb', Gap.exit, Gap.entry] at h ⊢ <;> linarith
        · obtain rfl := List.mem_singleton.1 ha
          have e : ((Q : ℕ) : ℤ) + δ - 1 = (P : ℕ) := by
            by_contra h
            refine hray _ _ (c.notMem_slit _) he ⟨?_, by linarith⟩
            have := c.strictMono (show ((P : ℕ) : ℤ) < (Q : ℕ) + δ - 1 by omega)
            simp only
            linarith
          simp only [e, chord_self X.hasDerivAt X.continuous_vel X.periodic]
          have h := c.vel_sign (P : ℕ)
          cases hb' : (c.letter ((P : ℕ) : ℤ)).2 <;>
            simp [hb', Gap.exit, Gap.entry] at h ⊢ <;> linarith
        · obtain rfl := List.mem_singleton.1 ha
          obtain rfl := List.mem_singleton.1 hb
          exact (hray _ _ (c.notMem_slit _) he ⟨by linarith, by linarith⟩).elim
      · constructor
        · intro hv
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨hzS, rfl, rfl⟩ := hF hz
          refine ⟨⟨hL₁ z hzS, ?_⟩, by simpa [L', hper'] using (hL z hzS).1⟩
          rw [hQd, htime, htime]
          exact ⟨by simpa [L'] using (hL₂ z hzS).1, by simpa [L'] using (hL₂ z hzS).2⟩
        · rintro ⟨⟨g1, g2⟩, he⟩
          rw [hQd, htime, htime] at g2
          have g2' : v.2 - m * (2 * π) ∈ Ioo (c.time ((Q : ℕ) - 1)) (c.time (Q : ℕ)) :=
            ⟨by linarith [g2.1], by linarith [g2.2]⟩
          have hq : X.pos (v.2 - m * (2 * π)) = X.pos v.2 := by rw [← hper', sub_add_cancel]
          obtain ⟨z, hz, ez1, ez2, ez⟩ := hback P Q v.1 (v.2 - m * (2 * π)) g1 g2'
            (he.trans hq.symm) fun e => hPQ (c.gap_unique g1 (e ▸ g2'))
          exact Finset.mem_image.2 ⟨z, hFmk hz ez1 ez2, by simp [L', ez]⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        simpa [L', hvel'] using hdet _ _ (hL z (hF hz).1).1 (hL z (hF hz).1).2
    · -- one gap
      show ∑ z ∈ F P P, f z = _
      rw [← Finset.sum_filter_add_sum_filter_not (F P P) (fun z => (L z).1 < (L z).2),
        smul_sub, Int.cast_sum, Finset.sum_smul, Finset.sum_smul, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
        rw [hfv h1, if_pos rfl, if_pos h2]
      · have hswap : ∀ z ∈ S, z.swap ∈ S := fun z hz => by
          have h := (hS (L z).2 (L z).1).2 ⟨(hL z hz).1.symm, Ne.symm (hL z hz).2⟩
          simpa [L, exp_param, Prod.swap] using h
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' Prod.swap Prod.swap (fun z hz => ?_) (fun z hz => ?_)
          (fun z _ => Prod.swap_swap z) (fun z _ => Prod.swap_swap z) fun z hz => ?_
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
          obtain ⟨hzS, e1, e2⟩ := hF h1
          refine Finset.mem_filter.2 ⟨hFmk (hswap z hzS) e2 e1, ?_⟩
          exact lt_of_le_of_ne (not_lt.1 h2) fun e => (hL z hzS).2 (congrArg Circle.exp e.symm)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
          obtain ⟨hzS, e1, e2⟩ := hF h1
          exact Finset.mem_filter.2 ⟨hFmk (hswap z hzS) e2 e1, not_lt.2 h2.le⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
          rw [hfv h1, if_pos rfl, if_neg h2, ← neg_smul, ← Int.cast_neg]
          congr 2
          simp only [σ]
          exact sign_planeDet_swap (X.vel (L z).2) (X.vel (L z).1)
  · -- the number of crossings within the gaps
    have hk := c.pos_length
    have key : ∀ P : Fin k, 2 * π * -((∑ z ∈ T P, σ z : ℤ) : ℝ) =
        (φ (c.time (P : ℕ)) - φ (c.time ((P : ℕ) - 1))) -
          (sideAngle true (X.vel (c.time (P : ℕ))) -
            sideAngle true (X.vel (c.time ((P : ℕ) - 1)))) +
          π * (((if (c.letter (P : ℕ)).2 then 1 else -1) +
            endSign (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) : ℤ) : ℝ) := by
      intro P
      rw [← Finset.sum_image (f := fun v : ℝ × ℝ =>
        (SignType.sign (planeDet (X.vel v.1) (X.vel v.2)) : ℤ)) (hinj (T P))]
      refine X.two_pi_mul_neg_sum_self (c.time_sub_one_lt _) ?_ (c.crossesAt _) (c.crossesAt _)
        (c.vel_sign _) (c.vel_sign _) (fun _ h => c.mem_slit_of_mem_gap h) (fun hlt he => ?_) _
        (fun v => ?_) (fun v hv => ?_) ⟨hφ.1.mono (subset_univ _), fun t _ => hφ.2 t (mem_univ t)⟩
      · rw [← c.time_add]
        exact c.strictMono.monotone (by omega)
      · obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (hsep _ _ he (c.notMem_slit _)).symm
        rw [← c.time_add_mul] at hj
        have h := c.strictMono.injective hj
        have h' : c.time ((P : ℕ) : ℤ) < c.time (((P : ℕ) : ℤ) - 1 + k) := by rwa [c.time_add]
        have := c.strictMono.lt_iff_lt.1 h'
        rcases le_or_gt j 0 with hj0 | hj0
        · have : j * (k : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hj0 (by omega)
          omega
        · have : (k : ℤ) ≤ j * k := le_mul_of_one_le_left (by omega) (by omega)
          omega
      · constructor
        · intro hv
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
          obtain ⟨hzS, e1, e2⟩ := hF h1
          exact ⟨⟨e1 ▸ hL₁ z hzS, e2 ▸ hL₂ z hzS, h2⟩, (hL z hzS).1⟩
        · rintro ⟨⟨g1, g2, g3⟩, he⟩
          obtain ⟨z, hz, ez1, ez2, ez⟩ := hback P P v.1 v.2 g1 g2 he g3.ne
          exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hFmk hz ez1 ez2, by rwa [ez]⟩, ez⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        have hzS := (hF (Finset.mem_filter.1 hz).1).1
        exact hdet _ _ (hL z hzS).1 (hL z hzS).2
    have hφk : Function.Periodic (fun i => φ (c.time i)) (k : ℤ) := fun i => by
      simp only [c.time_add, hper _]
    have hθk : Function.Periodic (fun i => sideAngle true (X.vel (c.time i))) (k : ℤ) := fun i => by
      simp only [c.time_add, X.periodic_vel _]
    have h := Finset.sum_congr rfl fun P (_ : P ∈ Finset.univ) => key P
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sub_eq_zero_of_periodic hφk,
      sum_sub_eq_zero_of_periodic hθk] at h
    simp only [← Finset.mul_sum, Finset.sum_neg_distrib, ← Int.cast_sum, Finset.sum_add_distrib,
      sub_self, zero_add] at h
    rw [Finset.sum_congr rfl fun (P : Fin k) _ =>
        endSign_swap (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)),
      Finset.sum_neg_distrib]
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.pi_ne_zero ?_)
    push_cast at h ⊢
    linear_combination -h

/-- The self-crossings of a curve off the rays with one value cancel in pairs. -/
theorem sum_self_crossings_of_slit (S : Finset (Circle × Circle))
    (hswap : ∀ z ∈ S, z.swap ∈ S) (σ : Circle × Circle → ℤ)
    (hσ : ∀ z ∈ S, σ z.swap = -σ z) (A : M) :
    ∑ z ∈ S, (σ z : K) • A = 0 := by
  have h : ∑ z ∈ S, (σ z : K) • A = ∑ z ∈ S, -((σ z : K) • A) :=
    Finset.sum_nbij' Prod.swap Prod.swap hswap hswap (fun z _ => Prod.swap_swap z)
      (fun z _ => Prod.swap_swap z) fun z hz => by
        rw [hσ z hz, Int.cast_neg, neg_smul, neg_neg]
  rw [Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero, ← two_smul K] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

end GoldmanTuraev.RayCurve

end
