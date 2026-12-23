/-
The crossings of closed curves collected by the gaps of their words.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.GapCrossings
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Module

/-!
# Crossings by gaps

A function of the crossings of two closed curves which is, on the crossings of two gaps, the sign
times a value of the pair of gaps has as sum the linkings of the gaps times these values.  When
one of the curves misses the rays the signs cancel.

## Main results

* `GoldmanTuraev.RayCurve.sum_crossings`: two curves crossing the rays.
* `GoldmanTuraev.RayCurve.sum_sign_eq_zero_of_slit`: one curve off the rays, a piece of another.
* `GoldmanTuraev.RayCurve.sum_crossings_of_slit`: one curve off the rays.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev.RayCurve

open Gap

variable {n : ℕ} {R : Rays n} {X Y : RayCurve R} {k l : ℕ}

/-- The parameter in the period from `a` of a point of the circle. -/
def param (a : ℝ) (z : Circle) : ℝ := toIcoMod Real.two_pi_pos a (Complex.arg z)

theorem exp_param (a : ℝ) (z : Circle) : Circle.exp (param a z) = z := by
  rw [param, toIcoMod, Circle.periodic_exp.sub_zsmul_eq, Circle.exp_arg]

theorem param_mem (a : ℝ) (z : Circle) : param a z ∈ Ico a (a + 2 * π) :=
  toIcoMod_mem_Ico _ _ _

theorem param_exp {a t : ℝ} (ht : t ∈ Ico a (a + 2 * π)) : param a (Circle.exp t) = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  rw [param, hm, show (m : ℝ) * (2 * π) = m • (2 * π) by simp, toIcoMod_add_zsmul,
    toIcoMod_eq_self]
  exact ht

theorem param_injective (a : ℝ) : Function.Injective (param a) := fun x y h => by
  rw [← exp_param a x, h, exp_param]

namespace Crossings

variable (c : X.Crossings k)

theorem time_sub_one_add (i : ℤ) : c.time (i - 1) + 2 * π = c.time (i + k - 1) := by
  rw [← c.time_add]; ring_nf

theorem last_eq : c.time (-1) + 2 * π = c.time ((k : ℤ) - 1) := by
  simpa using c.time_sub_one_add 0

theorem gap_subset_period {P : Fin k} {s : ℝ}
    (hs : s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ))) :
    s ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π) := by
  rw [c.last_eq]
  have := P.2
  exact ⟨le_trans (c.strictMono.monotone (by omega)) hs.1.le,
    hs.2.trans_le (c.strictMono.monotone (by omega))⟩

theorem exists_gap {s : ℝ} (hs : s ∈ Ico (c.time (-1)) (c.time (-1) + 2 * π))
    (hslit : X.pos s ∈ R.slit) :
    ∃ P : Fin k, s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) := by
  classical
  rw [c.last_eq] at hs
  have hk := c.pos_length
  have hex : ∃ j : ℕ, s < c.time j :=
    ⟨k - 1, by rw [Nat.cast_sub hk, Nat.cast_one]; exact hs.2⟩
  have hlt : Nat.find hex < k := lt_of_le_of_lt (Nat.find_le (n := k - 1) (by
    rw [Nat.cast_sub hk, Nat.cast_one]; exact hs.2)) (by omega)
  refine ⟨⟨Nat.find hex, hlt⟩, lt_of_le_of_ne ?_ fun e => c.notMem_slit _ (e ▸ hslit),
    Nat.find_spec hex⟩
  show c.time ((Nat.find hex : ℤ) - 1) ≤ s
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simpa using hs.1
  · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    rw [not_lt, Nat.cast_sub h, Nat.cast_one] at this
    exact this

theorem gap_unique {P P' : Fin k} {s : ℝ} (h : s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)))
    (h' : s ∈ Ioo (c.time ((P' : ℕ) - 1)) (c.time (P' : ℕ))) : P = P' := by
  have h1 := c.strictMono.lt_iff_lt.1 (h.1.trans h'.2)
  have h2 := c.strictMono.lt_iff_lt.1 (h'.1.trans h.2)
  exact Fin.ext (by omega)

open scoped Classical in
/-- The gap of a point of the circle that is not a crossing. -/
def gapOf (z : Circle) : Fin k :=
  if h : X.pos (param (c.time (-1)) z) ∈ R.slit then (c.exists_gap (param_mem _ _) h).choose
  else ⟨0, c.pos_length⟩

theorem param_mem_gapOf {z : Circle} (h : X.pos (param (c.time (-1)) z) ∈ R.slit) :
    param (c.time (-1)) z ∈ Ioo (c.time ((c.gapOf z : ℕ) - 1)) (c.time (c.gapOf z : ℕ)) := by
  rw [gapOf, dif_pos h]
  exact (c.exists_gap (param_mem _ _) h).choose_spec

end Crossings

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- **Crossings of two curves by gaps.** -/
theorem sum_crossings (c : X.Crossings k) (d : Y.Crossings l)
    (hsep : ∀ s t, X.pos s = Y.pos t → X.pos s ∈ R.slit)
    (hdet : ∀ s t, X.pos s = Y.pos t → planeDet (X.vel s) (Y.vel t) ≠ 0)
    (S : Finset (Circle × Circle))
    (hS : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔ X.pos s = Y.pos t)
    (f : Circle × Circle → M) (Ψ : Fin k → Fin l → M)
    (hf : ∀ (P : Fin k) (Q : Fin l) (s t : ℝ),
      s ∈ Ioo (c.time ((P : ℕ) - 1)) (c.time (P : ℕ)) →
      t ∈ Ioo (d.time ((Q : ℕ) - 1)) (d.time (Q : ℕ)) → X.pos s = Y.pos t →
      f (Circle.exp s, Circle.exp t) =
        ((SignType.sign (planeDet (X.vel s) (Y.vel t)) : ℤ) : K) • Ψ P Q) :
    ∑ z ∈ S, f z = ∑ P : Fin k, ∑ Q : Fin l,
      ((endLinking (c.startEnd (P : ℕ)) (c.lastEnd (P : ℕ)) (d.startEnd (Q : ℕ))
        (d.lastEnd (Q : ℕ)) : K) / 2) • Ψ P Q := by
  classical
  let L : Circle × Circle → ℝ × ℝ := fun z => (param (c.time (-1)) z.1, param (d.time (-1)) z.2)
  have hL : ∀ z ∈ S, X.pos (L z).1 = Y.pos (L z).2 := fun z hz =>
    (hS _ _).1 (by simpa [L, exp_param] using hz)
  have hL₁ : ∀ z ∈ S, (L z).1 ∈ Ioo (c.time ((c.gapOf z.1 : ℕ) - 1)) (c.time (c.gapOf z.1 : ℕ)) :=
    fun z hz => c.param_mem_gapOf (hsep _ _ (hL z hz))
  have hL₂ : ∀ z ∈ S, (L z).2 ∈ Ioo (d.time ((d.gapOf z.2 : ℕ) - 1)) (d.time (d.gapOf z.2 : ℕ)) :=
    fun z hz => d.param_mem_gapOf (hL z hz ▸ hsep _ _ (hL z hz))
  rw [← Finset.sum_fiberwise S (fun z => (c.gapOf z.1, d.gapOf z.2)) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  let F := S.filter fun z => (c.gapOf z.1, d.gapOf z.2) = (P, Q)
  have hF : ∀ z ∈ F, z ∈ S ∧ c.gapOf z.1 = P ∧ d.gapOf z.2 = Q := fun z hz => by
    simpa [F] using hz
  have hinj : InjOn L F := fun a _ b _ h =>
    Prod.ext (param_injective _ (congrArg Prod.fst h)) (param_injective _ (congrArg Prod.snd h))
  have key := two_mul_sum_sign_eq_endLinking (c.time_sub_one_lt _) (d.time_sub_one_lt _)
    (c.crossesAt ((P : ℕ) - 1)) (c.crossesAt (P : ℕ)) (d.crossesAt ((Q : ℕ) - 1))
    (d.crossesAt (Q : ℕ)) (fun _ h => c.mem_slit_of_mem_gap h) (fun _ h => d.mem_slit_of_mem_gap h)
    (G := fun v => Y.pos v.2 - X.pos v.1)
    ((Y.continuous_pos.comp continuous_snd).sub (X.continuous_pos.comp continuous_fst))
    (c := fun _ => 1) (fun v _ _ => ⟨one_pos, continuousAt_const, by simp⟩)
    (fun a ha b _ he => absurd (hsep _ _ he) (by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact c.notMem_slit _
      · obtain rfl := List.mem_singleton.1 ha
        exact c.notMem_slit _))
    (F.image L) (fun v => ?_) (fun v hv => ?_)
  · rw [Finset.sum_image hinj] at key
    have e : ∀ z ∈ F, f z =
        ((SignType.sign (planeDet (X.vel (L z).1) (Y.vel (L z).2)) : ℤ) : K) • Ψ P Q := by
      intro z hz
      obtain ⟨hzS, rfl, rfl⟩ := hF z hz
      rw [← hf _ _ _ _ (hL₁ z hzS) (hL₂ z hzS) (hL z hzS)]
      simp [L, exp_param]
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, Crossings.startEnd, Crossings.lastEnd,
      Crossings.startEnd, Crossings.lastEnd, Crossings.height, Crossings.height, Crossings.height,
      Crossings.height, ← key]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero]
  · constructor
    · intro hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hzS, rfl, rfl⟩ := hF z hz
      exact ⟨⟨hL₁ z hzS, hL₂ z hzS⟩, hL z hzS⟩
    · rintro ⟨⟨h1, h2⟩, he⟩
      obtain ⟨s, t⟩ := v
      have e1 := param_exp (c.gap_subset_period h1)
      have e2 := param_exp (d.gap_subset_period h2)
      have hmem := (hS s t).2 he
      have e : L (Circle.exp s, Circle.exp t) = (s, t) := by simp [L, e1, e2]
      refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hmem, ?_⟩, e⟩
      have g1 := hL₁ _ hmem
      have g2 := hL₂ _ hmem
      rw [e] at g1 g2
      exact Prod.ext (c.gap_unique g1 h1) (d.gap_unique g2 h2)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    exact hdet _ _ (hL z (hF z hz).1)

/-- The signs of the crossings of a closed curve off the rays with a piece of a curve cancel when
the piece is closed or has its ends on rays. -/
theorem sum_sign_eq_zero_of_slit {a q₀ q₁ : ℝ} (hq : q₀ < q₁) (hX : ∀ s, X.pos s ∈ R.slit)
    (hends : (∀ q ∈ ({q₀, q₁} : Set ℝ), Y.pos q ∉ R.slit) ∨ q₁ = q₀ + 2 * π) (Z : Finset (ℝ × ℝ))
    (hZ : ∀ v, v ∈ Z ↔ v ∈ Ioo a (a + 2 * π) ×ˢ Ioo q₀ q₁ ∧ X.pos v.1 = Y.pos v.2)
    (hbd : ∀ v ∈ Icc a (a + 2 * π) ×ˢ Icc q₀ q₁, X.pos v.1 = Y.pos v.2 → v ∈ Z)
    (hdet : ∀ v ∈ Z, planeDet (X.vel v.1) (Y.vel v.2) ≠ 0) :
    ∑ z ∈ Z, (SignType.sign (planeDet (X.vel z.1) (Y.vel z.2)) : ℤ) = 0 := by
  have hpi := Real.two_pi_pos
  have ha : a < a + 2 * π := by linarith
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun v => Y.pos v.2 - X.pos v.1
  have hG : Continuous G :=
    (Y.continuous_pos.comp continuous_snd).sub (X.continuous_pos.comp continuous_fst)
  have hG0 : ∀ v ∈ Icc a (a + 2 * π) ×ˢ Icc q₀ q₁, G v = 0 ↔ v ∈ Z := fun v hv =>
    ⟨fun h => hbd v hv (sub_eq_zero.1 h).symm, fun h => sub_eq_zero.2 ((hZ v).1 h).2.symm⟩
  have hnb : ∀ v ∈ Icc a (a + 2 * π) ×ˢ Icc q₀ q₁,
      v.1 = a ∨ v.1 = a + 2 * π ∨ v.2 = q₀ ∨ v.2 = q₁ → G v ≠ 0 := by
    intro v hv hb h
    obtain ⟨⟨h1, h2⟩, -⟩ := (hZ v).1 ((hG0 v hv).1 h)
    rcases hb with hb | hb | hb | hb
    exacts [h1.1.ne' hb, h1.2.ne hb, h2.1.ne' hb, h2.2.ne hb]
  obtain ⟨θl, hl⟩ := exists_isAngleOn hq.le (f := fun t => G (a, t))
    (hG.comp (by fun_prop)).continuousOn
    fun t ht => hnb _ ⟨left_mem_Icc.2 ha.le, ht⟩ (Or.inl rfl)
  have hper : ∀ t, G (a + 2 * π, t) = G (a, t) := fun t => by simp [G, X.periodic a]
  have hr : IsAngleOn θl (fun t => G (a + 2 * π, t)) (Icc q₀ q₁) := by simpa [hper] using hl
  -- the angle of a horizontal side returns when the other curve is on a ray there
  have hray : ∀ q ∈ Icc q₀ q₁, Y.pos q ∉ R.slit →
      ∃ θ, IsAngleOn θ (fun s => G (s, q)) (Icc a (a + 2 * π)) ∧ θ (a + 2 * π) = θ a := by
    intro q hq' hns
    obtain ⟨k, hk0, hk1⟩ : ∃ k, Y.pos q 0 = R.foot k 0 ∧ R.foot k 1 ≤ Y.pos q 1 := by
      simpa [Rays.slit] using hns
    have hk1' : R.foot k 1 < Y.pos q 1 := hk1.lt_of_ne fun h => Y.mem_space q ⟨k, by
      ext i
      fin_cases i
      exacts [hk0.symm, h]⟩
    obtain ⟨θ, hθ, e0, e1⟩ := exists_isAngleOn_sideAngle ha (f := fun s => -G (s, q))
      (hG.comp (continuous_id.prodMk continuous_const)).neg.continuousOn
      (fun s hs => by
        rw [neg_ne_zero]
        intro h
        exact hns (sub_eq_zero.1 h ▸ hX s))
      (fun s _ => by simpa [G] using not_isUp_sub (hX s) hk0 hk1') true true
      (fun h => absurd h (by simpa [G] using not_isUp_sub (hX a) hk0 hk1'))
      (fun h => absurd h (by simpa [G] using not_isUp_sub (hX _) hk0 hk1'))
    exact ⟨_, hθ.add_pi, by rw [e0, e1, hper]⟩
  have mq := left_mem_Icc.2 hq.le
  have mq' := right_mem_Icc.2 hq.le
  obtain ⟨θb, θt, hb, ht, hbt⟩ : ∃ θb θt, IsAngleOn θb (fun s => G (s, q₀)) (Icc a (a + 2 * π)) ∧
      IsAngleOn θt (fun s => G (s, q₁)) (Icc a (a + 2 * π)) ∧
      θb (a + 2 * π) - θb a = θt (a + 2 * π) - θt a := by
    rcases hends with h | h
    · obtain ⟨θb, hb, eb⟩ := hray q₀ mq (h q₀ (Or.inl rfl))
      obtain ⟨θt, ht, et⟩ := hray q₁ mq' (h q₁ (Or.inr rfl))
      exact ⟨θb, θt, hb, ht, by rw [eb, et]; ring⟩
    · obtain ⟨θb, hb⟩ := exists_isAngleOn ha.le (f := fun s => G (s, q₀))
        (hG.comp (by fun_prop)).continuousOn
        fun s hs => hnb _ ⟨hs, mq⟩ (Or.inr (Or.inr (Or.inl rfl)))
      exact ⟨θb, θb, hb, by simpa [G, h, Y.periodic q₀] using hb, rfl⟩
  have main := boundary_angle_eq_sum_sign ha.le hq.le hG.continuousOn Z
    (fun z hz => ((hZ z).1 hz).1) hG0 (fun z _ => hasFDerivAt_pos_sub X Y z)
    (fun z hz h0 => ?_) hb ht hl hr
  · rw [Finset.sum_congr rfl fun z _ => ?_, Finset.sum_neg_distrib] at main
    swap
    · exact ((congrArg (fun a : SignType => (a : ℤ)) (by
        simpa using sign_planeDet_smul_sub X Y z (c := (1 : ℝ)) one_ne_zero)).trans
          (SignType.coe_neg _))
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
    push_cast at main ⊢
    linear_combination main - hbt
  · refine hdet z hz (sign_eq_zero_iff.1 ?_)
    have h := sign_planeDet_smul_sub X Y z (c := (1 : ℝ)) one_ne_zero
    simp only [one_smul] at h
    rw [h0, sign_zero] at h
    revert h
    generalize SignType.sign (planeDet (X.vel z.1) (Y.vel z.2)) = b
    revert b
    decide

/-- An interval of parameters may be shifted to avoid finitely many points of the circle. -/
theorem exists_param_ne (S : Finset Circle) : ∃ a : ℝ, ∀ z ∈ S, param a z ≠ a := by
  obtain ⟨a, ha', ha⟩ := (Ioo_infinite (show (-π : ℝ) < π by
    linarith [Real.pi_pos])).exists_notMem_finite (S.image fun z => param (-π) z).finite_toSet
  refine ⟨a, fun z hz e => ha (Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, hz, ?_⟩))⟩
  rw [← exp_param a z, e, param_exp ⟨ha'.1.le, by linarith [ha'.2]⟩]

/-- The crossings of a curve off the rays with another one cancel. -/
theorem sum_crossings_of_slit (hX : ∀ s, X.pos s ∈ R.slit)
    (hdet : ∀ s t, X.pos s = Y.pos t → planeDet (X.vel s) (Y.vel t) ≠ 0)
    (S : Finset (Circle × Circle))
    (hS : ∀ s t, (Circle.exp s, Circle.exp t) ∈ S ↔ X.pos s = Y.pos t)
    {q₀ q₁ : ℝ} (hq : q₀ < q₁) (hq' : q₁ ≤ q₀ + 2 * π)
    (hends : (∀ q ∈ ({q₀, q₁} : Set ℝ), Y.pos q ∉ R.slit) ∨
      q₁ = q₀ + 2 * π ∧ ∀ z ∈ S, param q₀ z.2 ≠ q₀) :
    ∑ z ∈ S.filter (fun z => param q₀ z.2 ∈ Ioo q₀ q₁),
      (SignType.sign (planeDet (X.vel (Complex.arg z.1)) (Y.vel (param q₀ z.2))) : ℤ) = 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_param_ne (S.image Prod.fst)
  let L : Circle × Circle → ℝ × ℝ := fun z => (param a z.1, param q₀ z.2)
  have hL : ∀ z ∈ S, X.pos (L z).1 = Y.pos (L z).2 := fun z hz =>
    (hS _ _).1 (by simpa [L, exp_param] using hz)
  set F := S.filter fun z => param q₀ z.2 ∈ Ioo q₀ q₁
  have hF₁ : ∀ z ∈ S, (L z).1 ∈ Ioo a (a + 2 * π) := fun z hz =>
    ⟨(param_mem a z.1).1.lt_of_ne' (ha _ (Finset.mem_image_of_mem _ hz)), (param_mem a z.1).2⟩
  have hinj : InjOn L F := fun x _ y _ h =>
    Prod.ext (param_injective _ (congrArg Prod.fst h)) (param_injective _ (congrArg Prod.snd h))
  have hvel : ∀ z : Circle, X.vel (Complex.arg z) = X.vel (param a z) := fun z => by
    rw [param, toIcoMod, X.periodic_vel.sub_zsmul_eq]
  simp only [hvel]
  rw [← Finset.sum_image (f := fun v : ℝ × ℝ =>
    (SignType.sign (planeDet (X.vel v.1) (Y.vel v.2)) : ℤ)) hinj]
  refine sum_sign_eq_zero_of_slit (a := a) hq hX (hends.imp_right And.left) _ (fun v => ?_)
    (fun v hv he => ?_) fun v hv => ?_
  · constructor
    · intro hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨hzS, hz2⟩ := Finset.mem_filter.1 hz
      exact ⟨⟨hF₁ z hzS, hz2⟩, hL z hzS⟩
    · rintro ⟨⟨h1, h2⟩, he⟩
      obtain ⟨s, t⟩ := v
      have e1 := param_exp (a := a) (t := s) ⟨h1.1.le, h1.2⟩
      have e2 := param_exp (a := q₀) (t := t) ⟨h2.1.le, h2.2.trans_le hq'⟩
      exact Finset.mem_image.2 ⟨(Circle.exp s, Circle.exp t), Finset.mem_filter.2
        ⟨(hS s t).2 he, by rwa [e2]⟩, by simp [L, e1, e2]⟩
  · obtain ⟨s, t⟩ := v
    have hmem := (hS s t).2 he
    have hs : s ∈ Ioo a (a + 2 * π) := by
      have hne : ∀ x, Circle.exp x = Circle.exp s → x ≠ a := fun x hx e =>
        ha _ (Finset.mem_image_of_mem _ hmem) (by
          rw [← hx, e, param_exp ⟨le_rfl, by linarith [Real.two_pi_pos]⟩])
      refine ⟨hv.1.1.lt_of_ne' (hne s rfl), hv.1.2.lt_of_ne fun e => hne a ?_ rfl⟩
      obtain rfl : s = a + 2 * π := e
      exact (Circle.periodic_exp a).symm
    have ht : t ∈ Ioo q₀ q₁ := by
      rcases hends with h | ⟨h, hne'⟩
      · exact ⟨hv.2.1.lt_of_ne fun e => h q₀ (Or.inl rfl) (e ▸ he ▸ hX s),
          hv.2.2.lt_of_ne fun e => h q₁ (Or.inr rfl) (e ▸ he ▸ hX s)⟩
      · have hne : ∀ x, Circle.exp x = Circle.exp t → x ≠ q₀ := fun x hx e =>
          hne' _ hmem (by rw [← hx, e, param_exp ⟨le_rfl, by linarith⟩])
        refine ⟨hv.2.1.lt_of_ne' (hne t rfl), hv.2.2.lt_of_ne fun e => hne q₀ ?_ rfl⟩
        obtain rfl : t = q₁ := e
        rw [h, Circle.periodic_exp q₀]
    have e1 := param_exp (a := a) (t := s) ⟨hs.1.le, hs.2⟩
    have e2 := param_exp (a := q₀) (t := t) ⟨ht.1.le, ht.2.trans_le hq'⟩
    exact Finset.mem_image.2 ⟨(Circle.exp s, Circle.exp t), Finset.mem_filter.2
      ⟨hmem, by rwa [e2]⟩, by simp [L, e1, e2]⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
    exact hdet _ _ (hL z (Finset.mem_filter.1 hz).1)

end GoldmanTuraev.RayCurve

end
