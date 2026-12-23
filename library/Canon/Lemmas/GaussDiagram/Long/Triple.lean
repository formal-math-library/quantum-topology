/-
The third move at a triple point of the shadow.
-/
import Canon.Lemmas.GaussDiagram.Long.StableFamily
import Canon.Lemmas.Reidemeister.Smooth.LocalTriple

/-!
# The third move at a triple point

At a nondegenerate triple point of the shadow the crossings persist, and on each of the three
branches the two ends change places.  The three crossing points form a small triangle, so on the
branches the differences `D₁`, `D₂`, `D₃` of the parameters and the directions `d₁`, `d₂`, `d₃`
satisfy `D₁ d₁ + D₃ d₃ = D₂ d₂`; this gives the rule of the orders in a third move.

## Main definitions

* `LongLine.IsTripleEvent`: a time with one nondegenerate triple point, branches listed from the
  top to the bottom.

## Main results

* `LongLine.order_rule`: the rule of the orders from the triangle relation.
* `LongLine.IsTripleEvent.sameCode`.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (planeDet)

noncomputable section

namespace LongLine

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b e t₁ t₂ t₃ : ℝ}

/-- At the time `e` the shadow has a nondegenerate triple point, with branches at `t₁`, `t₂`,
`t₃` from the top to the bottom, and is regular otherwise. -/
structure IsTripleEvent (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (a b e t₁ t₂ t₃ : ℝ) : Prop
    extends IsProperTime F a b e where
  /-- The top branch crosses the middle one. -/
  isCrossing₁₂ : crossAt F a b e t₁ t₂
  /-- The middle branch crosses the bottom one. -/
  isCrossing₂₃ : crossAt F a b e t₂ t₃
  /-- The triple point is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
    (shadow F x.1 x.2.1 - shadow F x.1 x.2.2.1, shadow F x.1 x.2.2.1 - shadow F x.1 x.2.2.2))
      (e, t₁, t₂, t₃))
  /-- The shadow is immersed. -/
  deriv_ne_zero : ∀ t ∈ Icc a b, deriv (shadow F e) t ≠ 0
  /-- Double points are transversal. -/
  transversal : ∀ s t, crossAt F a b e s t →
    planeDet (deriv (shadow F e) s) (deriv (shadow F e) t) ≠ 0
  /-- Only the three branches pass through the triple point. -/
  eq_of_image : ∀ s ∈ Icc a b, shadow F e s = shadow F e t₁ → s = t₁ ∨ s = t₂ ∨ s = t₃
  /-- There is no other triple point. -/
  image_of_triple : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ r ∈ Icc a b, shadow F e s = shadow F e t →
    shadow F e t = shadow F e r → s ≠ t → t ≠ r → s ≠ r → shadow F e s = shadow F e t₁

/-- A nonzero number times the unit that records whether it is positive is positive. -/
theorem unit_mul_pos {A : ℝ} {ε : ℤˣ} (hA : A ≠ 0) (h : ε = 1 ↔ 0 < A) :
    0 < ((ε : ℤ) : ℝ) * A := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h.1 rfl
  · have : A < 0 := lt_of_le_of_ne (not_lt.1 fun hp => absurd (h.2 hp) (by decide)) hA
    simpa using this

/-- A unit whose product with a number is negative is `1` exactly if the number is negative. -/
theorem eq_one_iff_neg_of_unit_mul_neg {D : ℝ} {σ : ℤˣ} (h : ((σ : ℤ) : ℝ) * D < 0) :
    σ = 1 ↔ D < 0 := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact iff_of_true rfl (by simpa using h)
  · exact iff_of_false (by decide) (not_lt.2 (by simpa using h : 0 < D).le)

/-- Three points cutting out a small triangle: the directions and the differences of parameters
on the sides give the orders on two sides from the order on the third and the signs of the
corners. -/
theorem order_rule {D₁ D₂ D₃ A B C : ℝ} {εa εb εc o : ℤˣ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (h₃ : D₃ ≠ 0) (hAC : D₁ * A = D₃ * C) (hBC : D₁ * B = D₂ * C)
    (ha : εa = 1 ↔ 0 < A) (hb : εb = 1 ↔ 0 < B) (hc : εc = 1 ↔ 0 < C) (ho : o = 1 ↔ D₃ < 0) :
    (o * εa * εc = 1 ↔ D₁ < 0) ∧ (o * εa * εb = 1 ↔ D₂ < 0) := by
  have pA := unit_mul_pos hA ha
  have pB := unit_mul_pos hB hb
  have pC := unit_mul_pos hC hc
  have pD : ((o : ℤ) : ℝ) * D₃ < 0 := by
    have := unit_mul_pos (A := -D₃) (neg_ne_zero.2 h₃) (by simpa using ho)
    linarith
  have sq : ∀ ε : ℤˣ, ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have c1 : (((o * εa * εc : ℤˣ) : ℤ) : ℝ) * D₁ * (((εa : ℤ) : ℝ) * A) =
      ((o : ℤ) : ℝ) * D₃ * (((εc : ℤ) : ℝ) * C) := by
    push_cast
    linear_combination ((o : ℤ) : ℝ) * ((εc : ℤ) : ℝ) * D₁ * A * sq εa +
      ((o : ℤ) : ℝ) * ((εc : ℤ) : ℝ) * hAC
  have n1 : (((o * εa * εc : ℤˣ) : ℤ) : ℝ) * D₁ < 0 :=
    (neg_of_mul_neg_left (c1 ▸ mul_neg_of_neg_of_pos pD pC) pA.le)
  have c2 : (((o * εa * εb : ℤˣ) : ℤ) : ℝ) * D₂ * (((εc : ℤ) : ℝ) * C) =
      (((o * εa * εc : ℤˣ) : ℤ) : ℝ) * D₁ * (((εb : ℤ) : ℝ) * B) := by
    push_cast
    linear_combination -((o : ℤ) : ℝ) * ((εa : ℤ) : ℝ) * ((εb : ℤ) : ℝ) * ((εc : ℤ) : ℝ) * hBC
  have n2 : (((o * εa * εb : ℤˣ) : ℤ) : ℝ) * D₂ < 0 :=
    (neg_of_mul_neg_left (c2 ▸ mul_neg_of_neg_of_pos n1 pB) pC.le)
  exact ⟨eq_one_iff_neg_of_unit_mul_neg n1, eq_one_iff_neg_of_unit_mul_neg n2⟩

/-- A function tending to a nonzero number is eventually nonzero, of the same sign. -/
theorem eventually_pos_iff_of_tendsto {f : ℝ → ℝ} {L : ℝ} (h : Tendsto f (𝓝 e) (𝓝 L))
    (hL : L ≠ 0) : ∀ᶠ u in 𝓝 e, f u ≠ 0 ∧ (0 < f u ↔ 0 < L) := by
  rcases lt_or_gt_of_ne hL with h0 | h0
  · filter_upwards [h.eventually_lt_const h0] with u hu
    exact ⟨hu.ne, iff_of_false (not_lt.2 hu.le) (not_lt.2 h0.le)⟩
  · filter_upwards [h.eventually_const_lt h0] with u hu
    exact ⟨hu.ne', iff_of_true hu h0⟩

/-- The extended slope between two moving parameters with one limit tends to the velocity
there. -/
theorem tendsto_dslope_shadow (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) {A B : ℝ → ℝ} {s : ℝ}
    (hA : Tendsto A (𝓝 e) (𝓝 s)) (hB : Tendsto B (𝓝 e) (𝓝 s)) :
    Tendsto (fun u => dslope (shadow F u) (A u) (B u)) (𝓝 e) (𝓝 (deriv (shadow F e) s)) := by
  have hc := Reidemeister.continuous_dslope_of_contDiff
    ((contDiff_shadow hF).of_le (m := 1) (by simp))
  have h1 : Tendsto (fun u => (u, A u, B u)) (𝓝 e) (𝓝 (e, s, s)) :=
    tendsto_id.prodMk_nhds (hA.prodMk_nhds hB)
  have h2 := (hc.tendsto (e, s, s)).comp h1
  simpa [Function.comp_def, dslope_same] using h2

/-- The plane determinant of two converging vectors converges. -/
theorem tendsto_planeDet {f g : ℝ → EuclideanSpace ℝ (Fin 2)} {x y : EuclideanSpace ℝ (Fin 2)}
    (hf : Tendsto f (𝓝 e) (𝓝 x)) (hg : Tendsto g (𝓝 e) (𝓝 y)) :
    Tendsto (fun u => planeDet (f u) (g u)) (𝓝 e) (𝓝 (planeDet x y)) := by
  have h : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      planeDet p.1 p.2 := by
    unfold planeDet
    fun_prop
  exact (h.tendsto _).comp (hf.prodMk_nhds hg)

/-- The triangle relation. -/
theorem triangle_relation {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ}
    (hx : γ x₁ = γ x₂) (hy : γ y₁ = γ y₂) (hz : γ z₁ = γ z₂) :
    (x₁ - y₁) * planeDet (dslope γ y₁ x₁) (dslope γ z₁ x₂) =
        (y₂ - z₂) * planeDet (dslope γ z₁ x₂) (dslope γ z₂ y₂) ∧
      (x₁ - y₁) * planeDet (dslope γ y₁ x₁) (dslope γ z₂ y₂) =
        (x₂ - z₁) * planeDet (dslope γ z₁ x₂) (dslope γ z₂ y₂) := by
  have h : (x₁ - y₁) • dslope γ y₁ x₁ + (y₂ - z₂) • dslope γ z₂ y₂ =
      (x₂ - z₁) • dslope γ z₁ x₂ := by
    rw [sub_smul_dslope, sub_smul_dslope, sub_smul_dslope, hy, ← hx, hz]
    abel
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  simp only [planeDet]
  constructor
  · linear_combination dslope γ z₁ x₂ 1 * h0 - dslope γ z₁ x₂ 0 * h1
  · linear_combination dslope γ z₂ y₂ 1 * h0 - dslope γ z₂ y₂ 0 * h1

/-- **Passing a triple point is a third move.** -/
theorem IsTripleEvent.sameCode (h : IsTripleEvent F a b e t₁ t₂ t₃)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2) : SameCode F a b e := by
  classical
  have hsm : ContDiff ℝ ∞ (Function.uncurry (shadow F)) := contDiff_shadow hF
  have hc₁₂ := h.isCrossing₁₂
  have hc₂₃ := h.isCrossing₂₃
  have hc₁₃ : crossAt F a b e t₁ t₃ :=
    ⟨hc₁₂.1, hc₂₃.2.1, hc₁₂.2.2.1.trans hc₂₃.2.2.1, hc₂₃.2.2.2.trans hc₁₂.2.2.2⟩
  let X : Set (ℝ × ℝ) := {z | crossAt F a b e z.1 z.2}
  have hzeros : ∀ z ∈ Icc a b ×ˢ Icc a b, dslope (shadow F e) z.1 z.2 = 0 →
      z ∈ X ∪ Prod.swap '' X := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ h0
    have hst : s ≠ t := by
      rintro rfl
      rw [dslope_same] at h0
      exact h.deriv_ne_zero s hs h0
    rcases h.toIsProperTime.crossAt_or hs ht hst ((dslope_eq_zero_iff_of_ne hst).1 h0) with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨(t, s), hc, rfl⟩
  have hX : X.Finite := by
    refine (finite_of_forall_eventually_eq (isCompact_dslope_zeros hF a b e) ?_).subset
      fun z hz => ⟨⟨hz.1, hz.2.1⟩, hz.dslope_eq_zero⟩
    rintro z ⟨hz, h0⟩
    rcases hzeros z hz h0 with hc | ⟨z', hc, rfl⟩
    · filter_upwards [eventually_eq_of_transversal hF hc.ne hc.2.2.1 (h.transversal _ _ hc)]
        with z' hz' hmem using hz' hmem.2
    · have htr' : planeDet (deriv (shadow F e) z'.2) (deriv (shadow F e) z'.1) ≠ 0 := by
        have := h.transversal _ _ hc
        simp only [planeDet] at this ⊢
        contrapose! this
        linarith
      filter_upwards [eventually_eq_of_transversal hF (z := z'.swap) hc.ne.symm
        hc.2.2.1.symm htr'] with y hy hmem using hy hmem.2
  have := hX.to_subtype
  obtain ⟨w, -, hwt, hgood, δ, hδ, huniq⟩ := exists_continuation_family hF h.toIsProperTime hX
    (fun z hz => hz) (fun z hz => h.transversal _ _ hz)
  let kA : X := ⟨(t₁, t₂), hc₁₂⟩
  let kB : X := ⟨(t₁, t₃), hc₁₃⟩
  let kC : X := ⟨(t₂, t₃), hc₂₃⟩
  have hAB : kA ≠ kB := fun e' => hc₂₃.ne (congrArg (fun k : X => k.1.2) e')
  have hAC : kA ≠ kC := fun e' => hc₁₂.ne (congrArg (fun k : X => k.1.1) e')
  have hBC : kB ≠ kC := fun e' => hc₁₂.ne (congrArg (fun k : X => k.1.1) e')
  let τ : Equiv.Perm (X × Bool) := Equiv.swap (kA, false) (kB, false) *
    Equiv.swap (kA, true) (kC, false) * Equiv.swap (kB, true) (kC, true)
  have τ1 : τ (kA, false) = (kB, false) := by
    simp [τ, Equiv.swap_apply_def, hAB, hAC]
  have τ2 : τ (kB, false) = (kA, false) := by
    simp [τ, Equiv.swap_apply_def, hBC, hAB.symm]
  have τ3 : τ (kA, true) = (kC, false) := by
    simp [τ, Equiv.swap_apply_def, hAB, hAC, hAC.symm, hBC.symm]
  have τ4 : τ (kC, false) = (kA, true) := by
    simp [τ, Equiv.swap_apply_def, hAB, hBC.symm]
  have τ5 : τ (kB, true) = (kC, true) := by
    simp [τ, Equiv.swap_apply_def, hAC.symm, hBC.symm]
  have τ6 : τ (kC, true) = (kB, true) := by
    simp [τ, Equiv.swap_apply_def, hBC, hAB.symm]
  have τ0 : ∀ x, τ x ≠ x → x = (kA, false) ∨ x = (kB, false) ∨ x = (kA, true) ∨
      x = (kC, false) ∨ x = (kB, true) ∨ x = (kC, true) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hcon
    refine hx ?_
    simp only [τ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne n5 n6, Equiv.swap_apply_of_ne_of_ne n3 n4,
      Equiv.swap_apply_of_ne_of_ne n1 n2]
  -- the ends at the three parameters of the triple point
  have him : ∀ {p q}, crossAt F a b e p q → shadow F e p = shadow F e t₁ →
      (p = t₁ ∨ p = t₂ ∨ p = t₃) ∧ (q = t₁ ∨ q = t₂ ∨ q = t₃) := fun {p q} hpq he =>
    ⟨h.eq_of_image p hpq.1 he, h.eq_of_image q hpq.2.1 (hpq.2.2.1.symm.trans he)⟩
  have hh₁₂ := hc₁₂.2.2.2
  have hh₂₃ := hc₂₃.2.2.2
  have hh₁₃ := hc₁₃.2.2.2
  have hat : ∀ x : X × Bool, shadow F e (endPos X x) = shadow F e t₁ →
      (x = (kA, false) ∨ x = (kB, false)) ∧ endPos X x = t₁ ∨
      (x = (kA, true) ∨ x = (kC, false)) ∧ endPos X x = t₂ ∨
      (x = (kB, true) ∨ x = (kC, true)) ∧ endPos X x = t₃ := by
    rintro ⟨⟨⟨p, q⟩, hk⟩, β⟩ he
    have hpq : crossAt F a b e p q := hk
    have hep : shadow F e p = shadow F e t₁ := by
      cases β
      · exact he
      · exact hpq.2.2.1.trans he
    obtain ⟨hp, hq⟩ := him hpq hep
    have hh := hpq.2.2.2
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq.ne
      | (exfalso; linarith)
      | (cases β <;> simp [endPos, kA, kB, kC] at *)
  have hclass : ∀ x y : X × Bool, endPos X x = endPos X y → y = x ∨ y = τ x := by
    intro x y hxy
    by_contra hne
    push Not at hne
    by_cases himg : shadow F e (endPos X x) = shadow F e t₁
    · rcases hat x himg with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
        rcases hat y (hxy ▸ himg) with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ⟨hy, ey⟩
      all_goals first
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₁₂.ne
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₁₂.ne.symm
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₁₃.ne
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₁₃.ne.symm
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₂₃.ne
        | exact absurd ((ex.symm.trans hxy).trans ey) hc₂₃.ne.symm
        | (rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [τ1, τ2, τ3, τ4, τ5, τ6] at hne)
    · obtain ⟨⟨⟨p, q⟩, hk⟩, β⟩ := x
      obtain ⟨⟨⟨p', q'⟩, hk'⟩, β'⟩ := y
      have hpq : crossAt F a b e p q := hk
      have hpq' : crossAt F a b e p' q' := hk'
      have htriple := h.image_of_triple
      cases β <;> cases β' <;>
        simp only [endPos, Bool.false_eq_true, if_false, if_true] at hxy himg
      · subst hxy
        refine himg (htriple p hpq.1 q hpq.2.1 q' hpq'.2.1 hpq.2.2.1
          (hpq.2.2.1.symm.trans hpq'.2.2.1) hpq.ne (fun hh => ?_) hpq'.ne)
        subst hh
        exact hne.1 rfl
      · subst hxy
        refine himg (htriple p hpq.1 q hpq.2.1 p' hpq'.1 hpq.2.2.1
          (hpq.2.2.1.symm.trans hpq'.2.2.1.symm) hpq.ne (fun hh => ?_) hpq'.ne.symm)
        subst hh
        exact lt_asymm hpq.2.2.2 hpq'.2.2.2
      · subst hxy
        refine himg (htriple q hpq.2.1 p hpq.1 q' hpq'.2.1 hpq.2.2.1.symm
          (hpq.2.2.1.trans hpq'.2.2.1) hpq.ne.symm (fun hh => ?_) hpq'.ne)
        subst hh
        exact lt_asymm hpq.2.2.2 hpq'.2.2.2
      · subst hxy
        refine himg (htriple q hpq.2.1 p hpq.1 p' hpq'.1 hpq.2.2.1.symm
          (hpq.2.2.1.trans hpq'.2.2.1.symm) hpq.ne.symm (fun hh => ?_) hpq'.ne.symm)
        subst hh
        exact hne.1 rfl
  have hendτ : ∀ x, endPos X (τ x) = endPos X x := by
    intro x
    by_cases hx : τ x = x
    · rw [hx]
    · rcases τ0 x hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [τ1, τ2, τ3, τ4, τ5, τ6, endPos, kA, kB, kC]
  -- the exchange of the ends on the three branches
  obtain ⟨ρ, hρ, -, δl, hδl, x, y, z, σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, hpts, hflip⟩ :=
    Reidemeister.Smooth.exists_local_triple hsm hsm hsm hc₁₂.2.2.1 hc₂₃.2.2.1
      (h.transversal _ _ hc₁₂) (h.transversal _ _ hc₁₃) (h.transversal _ _ hc₂₃)
      h.injective_fderiv 1 one_pos
  let d₁ := fun u => dslope (shadow F u) (w u (kB, false)) (w u (kA, false))
  let d₂ := fun u => dslope (shadow F u) (w u (kC, false)) (w u (kA, true))
  let d₃ := fun u => dslope (shadow F u) (w u (kC, true)) (w u (kB, true))
  have hd₁ : Tendsto d₁ (𝓝 e) (𝓝 (deriv (shadow F e) t₁)) :=
    tendsto_dslope_shadow hF (hwt (kB, false)) (hwt (kA, false))
  have hd₂ : Tendsto d₂ (𝓝 e) (𝓝 (deriv (shadow F e) t₂)) :=
    tendsto_dslope_shadow hF (hwt (kC, false)) (hwt (kA, true))
  have hd₃ : Tendsto d₃ (𝓝 e) (𝓝 (deriv (shadow F e) t₃)) :=
    tendsto_dslope_shadow hF (hwt (kC, true)) (hwt (kB, true))
  have eA := eventually_pos_iff_of_tendsto (tendsto_planeDet hd₁ hd₂) (h.transversal _ _ hc₁₂)
  have eB := eventually_pos_iff_of_tendsto (tendsto_planeDet hd₁ hd₃) (h.transversal _ _ hc₁₃)
  have eC := eventually_pos_iff_of_tendsto (tendsto_planeDet hd₂ hd₃) (h.transversal _ _ hc₂₃)
  let Good : ℝ → Prop := fun u => Function.Injective (w u) ∧
    BasedGaussDiagram.Records (crossAt F a b u) (posAt F u) (w u) (crossSign F e) ∧
    (∀ x y, endPos X x < endPos X y → w u x < w u y) ∧
    (0 < σ₁ * (u - e) * (w u (kA, false) - w u (kB, false)) ∧
      0 < σ₂ * (u - e) * (w u (kA, true) - w u (kC, false)) ∧
      0 < σ₃ * (u - e) * (w u (kB, true) - w u (kC, true))) ∧
    (planeDet (d₁ u) (d₂ u) ≠ 0 ∧ planeDet (d₁ u) (d₃ u) ≠ 0 ∧ planeDet (d₂ u) (d₃ u) ≠ 0) ∧
    ((crossSign F e kA = 1 ↔ 0 < planeDet (d₁ u) (d₂ u)) ∧
      (crossSign F e kB = 1 ↔ 0 < planeDet (d₁ u) (d₃ u)) ∧
      (crossSign F e kC = 1 ↔ 0 < planeDet (d₂ u) (d₃ u)))
  have hGood : ∀ᶠ u in 𝓝[≠] e, Good u := by
    filter_upwards [hgood.filter_mono nhdsWithin_le_nhds, huniq.filter_mono nhdsWithin_le_nhds,
      (eventually_lt_imp hwt).filter_mono nhdsWithin_le_nhds,
      (eventually_forall_dist_lt hwt hρ).filter_mono nhdsWithin_le_nhds,
      (eventually_crossAt_near hF hzeros hδ).filter_mono nhdsWithin_le_nhds,
      eA.filter_mono nhdsWithin_le_nhds, eB.filter_mono nhdsWithin_le_nhds,
      eC.filter_mono nhdsWithin_le_nhds,
      Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.ball_mem_nhds e hδl : ∀ᶠ u in 𝓝 e, u ∈ Metric.ball e δl), self_mem_nhdsWithin]
      with u hg hu hlt hdist hnear hA hB hC hue hne
    rw [Real.dist_eq] at hue
    obtain ⟨-, -, -, hxu, -, -, -, hyu, -, -, -, hzu⟩ := hpts u hue
    obtain ⟨f1, f2, f3⟩ := hflip u hne hue
    have hI : ∀ (k : X × Bool) (t : ℝ), endPos X k = t → w u k ∈ Icc (t - ρ) (t + ρ) := by
      intro k t hk
      have h1 := abs_lt.1 (hdist k)
      rw [hk] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have ex := hxu _ (hI (kA, false) t₁ rfl) _ (hI (kA, true) t₂ rfl) (hg kA).1.2.2.1
    have ey := hyu _ (hI (kB, false) t₁ rfl) _ (hI (kB, true) t₃ rfl) (hg kB).1.2.2.1
    have ez := hzu _ (hI (kC, false) t₂ rfl) _ (hI (kC, true) t₃ rfl) (hg kC).1.2.2.1
    rw [← ex, ← ey] at f1
    rw [← ex, ← ez] at f2
    rw [← ey, ← ez] at f3
    simp only at f1 f2 f3
    have hsep : ∀ x', τ x' ≠ x' → w u x' ≠ w u (τ x') := by
      intro x' hx' heq
      rcases τ0 x' hx' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [τ1] at heq; rw [heq, sub_self, mul_zero] at f1; exact lt_irrefl _ f1
      · rw [τ2] at heq; rw [heq, sub_self, mul_zero] at f1; exact lt_irrefl _ f1
      · rw [τ3] at heq; rw [heq, sub_self, mul_zero] at f2; exact lt_irrefl _ f2
      · rw [τ4] at heq; rw [heq, sub_self, mul_zero] at f2; exact lt_irrefl _ f2
      · rw [τ5] at heq; rw [heq, sub_self, mul_zero] at f3; exact lt_irrefl _ f3
      · rw [τ6] at heq; rw [heq, sub_self, mul_zero] at f3; exact lt_irrefl _ f3
    have hinj : Function.Injective (w u) := by
      intro x' y' hxy
      rcases lt_trichotomy (endPos X x') (endPos X y') with hl | hl | hl
      · exact absurd hxy (hlt _ _ hl).ne
      · rcases hclass _ _ hl with rfl | rfl
        · rfl
        · by_contra hne'
          exact hsep x' (Ne.symm hne') hxy
      · exact absurd hxy (hlt _ _ hl).ne'
    refine ⟨hinj, ⟨hinj, fun k => (hg k).1, fun k => ?_, fun p q hpq => ?_⟩, hlt, ⟨f1, f2, f3⟩,
      ⟨hA.1, hB.1, hC.1⟩, ?_, ?_, ?_⟩
    · rw [crossSign_eq_one_iff, (hg k).2]
    · obtain ⟨z', hz' | ⟨z'', hz'', rfl⟩, hd1, hd2⟩ := hnear p q hpq
      · obtain ⟨e1, e2⟩ := (hu p q hpq ⟨z', hz'⟩).1 hd1 hd2
        exact ⟨⟨z', hz'⟩, e1.symm, e2.symm⟩
      · exact ((hu p q hpq ⟨z'', hz''⟩).2 hd1 hd2).elim
    · rw [crossSign_eq_one_iff, hA.2]; rfl
    · rw [crossSign_eq_one_iff, hB.2]; rfl
    · rw [crossSign_eq_one_iff, hC.2]; rfl
  obtain ⟨u, hu, hune⟩ := (hGood.and self_mem_nhdsWithin).exists
  obtain ⟨D, hcode⟩ := BasedGaussDiagram.exists_isCodeOf hu.1 (crossSign F e)
  refine ⟨D, ?_⟩
  filter_upwards [hGood, self_mem_nhdsWithin] with v hv hvne
  obtain ⟨D', hcode'⟩ := BasedGaussDiagram.exists_isCodeOf hv.1 (crossSign F e)
  refine ⟨D', hcode'.hasCode hv.2.1, ?_⟩
  obtain ⟨-, hrec, hlt, ⟨f1, f2, f3⟩, ⟨nA, nB, nC⟩, sA, sB, sC⟩ := hu
  obtain ⟨-, hrec', hlt', ⟨g1, g2, g3⟩, -, -, -, -⟩ := hv
  have hprod : ∀ x', τ x' ≠ x' →
      0 < (w u x' - w u (τ x')) * (w v x' - w v (τ x')) * ((u - e) * (v - e)) := by
    have sq : ∀ {σ P Q : ℝ}, σ = 1 ∨ σ = -1 → 0 < σ * (u - e) * P → 0 < σ * (v - e) * Q →
        0 < P * Q * ((u - e) * (v - e)) := by
      intro σ P Q hσ hP hQ
      have h' := mul_pos hP hQ
      rcases hσ with rfl | rfl <;> linear_combination h'
    intro x' hx'
    rcases τ0 x' hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [τ1]; exact sq hσ₁ f1 g1
    · rw [τ2]; linear_combination sq hσ₁ f1 g1
    · rw [τ3]; exact sq hσ₂ f2 g2
    · rw [τ4]; linear_combination sq hσ₂ f2 g2
    · rw [τ5]; exact sq hσ₃ f3 g3
    · rw [τ6]; linear_combination sq hσ₃ f3 g3
  have hwhich : ∀ x' y', w u x' < w u y' →
      endPos X x' < endPos X y' ∨ (y' = τ x' ∧ τ x' ≠ x' ∧ τ y' = x') := by
    intro x' y' hxy
    rcases lt_trichotomy (endPos X x') (endPos X y') with hl | hl | hl
    · exact Or.inl hl
    · rcases hclass _ _ hl with rfl | rfl
      · exact absurd hxy (lt_irrefl _)
      · have hx' : τ x' ≠ x' := fun hfix => by rw [hfix] at hxy; exact lt_irrefl _ hxy
        refine Or.inr ⟨rfl, hx', ?_⟩
        rcases τ0 x' hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [τ1, τ2, τ3, τ4, τ5, τ6]
    · exact absurd hxy (not_lt.2 (hlt _ _ hl).le)
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hune) (sub_ne_zero.2 hvne) :
    (u - e) * (v - e) ≠ 0) with hside | hside
  · -- opposite sides: a third move
    refine Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_))
    have hD₁ : w u (kA, false) - w u (kB, false) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at f1; exact lt_irrefl _ f1
    have hD₃ : w u (kB, true) - w u (kC, true) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at f3; exact lt_irrefl _ f3
    obtain ⟨o, ho⟩ : ∃ o : ℤˣ, o = 1 ↔ w u (kB, true) - w u (kC, true) < 0 := by
      by_cases h0 : w u (kB, true) - w u (kC, true) < 0
      · exact ⟨1, iff_of_true rfl h0⟩
      · exact ⟨-1, iff_of_false (by decide) h0⟩
    obtain ⟨tr1, tr2⟩ := triangle_relation (hrec.isCrossing kA).2.2.1 (hrec.isCrossing kB).2.2.1
      (hrec.isCrossing kC).2.2.1
    obtain ⟨rT, rM⟩ := order_rule nA nB nC hD₃ tr1 tr2 sA sB sC ho
    have hno : ∀ {x' y'} (z' : X × Bool), endPos X x' = endPos X y' → y' = τ x' →
        min (w u x') (w u y') < w u z' → w u z' < max (w u x') (w u y') → False := by
      intro x' y' z' hxy hy' h1 h2
      rcases lt_trichotomy (endPos X x') (endPos X z') with hl | hl | hl
      · have := hlt _ _ hl
        have := hlt _ _ (hxy ▸ hl)
        rcases lt_max_iff.1 h2 with hh | hh <;> linarith
      · rcases hclass _ _ hl with rfl | rfl
        · rcases min_lt_iff.1 h1 with hh | hh <;> rcases lt_max_iff.1 h2 with hh' | hh' <;> linarith
        · rw [← hy'] at h1 h2
          rcases min_lt_iff.1 h1 with hh | hh <;> rcases lt_max_iff.1 h2 with hh' | hh' <;> linarith
      · have := hlt _ _ hl
        have := hlt _ _ (hxy ▸ hl)
        rcases min_lt_iff.1 h1 with hh | hh <;> linarith
    refine BasedGaussDiagram.isOmega3_of_family hcode hcode' hAB hAC hBC (o := o)
      (rT.trans sub_neg) (rM.trans sub_neg) (ho.trans sub_neg) (fun z' => hno z' rfl τ1.symm)
      (fun z' => hno z' rfl τ3.symm) (fun z' => hno z' rfl τ5.symm) (τ := τ) rfl
      fun x' y' hxy => ?_
    rcases hwhich x' y' hxy with hl | ⟨rfl, hx', hττ⟩
    · exact hlt' _ _ (by rwa [hendτ, hendτ])
    · rw [hττ]
      have hp := hprod x' hx'
      by_contra hcon
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy.le)
        (sub_nonpos.2 (not_lt.1 hcon))]
  · -- the same side: the same diagram
    have hDD : D = D' := (hcode.of_lt_iff fun x' y' hxy => by
      rcases hwhich x' y' hxy with hl | ⟨rfl, hx', -⟩
      · exact hlt' _ _ hl
      · have hp := hprod x' hx'
        by_contra hcon
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxy.le)
          (sub_nonneg.2 (not_lt.1 hcon))]).unique hcode'
    rw [hDD]
    exact Relation.EqvGen.refl _

end LongLine

end
