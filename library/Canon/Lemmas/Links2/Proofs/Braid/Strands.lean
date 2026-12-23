import Canon.Braid.PlaneBraid
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.ArcRelink
import Canon.Tangle.StringLink

/-!
# Strands and arcs in a box

The strands and the arcs that may take the place of straight strands in a box are the smooth strands
of geometric braids and the smooth string links.

## Main results

* `Published2.Links.Braid.isStrands_iff_isStrandFamily`
* `Published2.Links.Braid.isArcs_iff_isStringLink`
-/

open scoped ContDiff
open Set

namespace Published2.Links.Braid

open _root_.Braid (IsStrandFamily)
open Canon.BraidWord (IsStrands IsArcs box strand)

variable {m : ℕ} {P : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The strands of geometric braids agree.** Let the curves `P p` be smooth, at the height of
their parameter, in the box between its bottom and its top, and straight below and above it. They
are strands in the sense of `Canon.BraidWord.IsStrands` exactly when their horizontal coordinates
are the strands of a geometric braid in the sense of `Braid.IsStrandFamily`. -/
theorem isStrands_iff_isStrandFamily :
    IsStrands P ↔ ((∀ p, ContDiff ℝ ∞ (P p)) ∧ (∀ p z, P p z 2 = z) ∧
      (∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = !₂[(p : ℝ) + 1, 0, z]) ∧
      ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z ∈ box m) ∧
      IsStrandFamily fun p (z : unitInterval) => (⟨P p z 0, P p z 1⟩ : ℂ) := by
  have hend : ∀ {z : unitInterval}, (z : ℝ) ∉ Ioo (0 : ℝ) 1 →
      (∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = !₂[(p : ℝ) + 1, 0, z]) →
      range (fun p => (⟨P p z 0, P p z 1⟩ : ℂ)) = _root_.Braid.braidEnds m := fun hz h => by
    refine congrArg range (funext fun p => ?_)
    rw [h p _ hz]
    apply Complex.ext <;> simp
  constructor
  · intro h
    have hs : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = !₂[(p : ℝ) + 1, 0, z] := fun p z hz => by
      rw [h.straight p z hz, Canon.BraidWord.strand_nil]
    refine ⟨⟨h.contDiff, h.height, hs, h.mem⟩, fun p => ?_, fun z p q hpq => ?_,
      hend (by simp) hs, hend (by simp) hs⟩
    · have hc := (h.contDiff p).continuous
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    · refine h.injective p q z z.2 ?_
      ext j
      fin_cases j
      · exact congrArg Complex.re hpq
      · exact congrArg Complex.im hpq
      · exact (h.height p z).trans (h.height q z).symm
  · rintro ⟨⟨hc, hh, hs, hm⟩, h⟩
    refine ⟨⟨hc, hh, fun p z hz => ?_, hm⟩, fun p q z hz hpq => h.injective ⟨z, hz⟩ ?_⟩
    · rw [hs p z hz, Canon.BraidWord.strand_nil]
    · simp [hpq]

/-- The velocity of an arc that is reversed and moved into the inside of a larger box. -/
private theorem deriv_moved {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f) (c t : ℝ) :
    deriv (fun t => ((f (2 - 3 * t) 0 + 1) / c, f (2 - 3 * t) 1 / 2, f (2 - 3 * t) 2 + 1)) t =
      (-3 * deriv f (2 - 3 * t) 0 / c, -3 * deriv f (2 - 3 * t) 1 / 2,
        -3 * deriv f (2 - 3 * t) 2) := by
  have h : HasDerivAt (fun t => f (2 - 3 * t)) ((-3 : ℝ) • deriv f (2 - 3 * t)) t := by
    simpa [Function.comp_def] using
      (hf (2 - 3 * t)).hasDerivAt.scomp t (((hasDerivAt_id' t).const_mul 3).const_sub 2)
  have hj : ∀ j : Fin 3, HasDerivAt (fun t => f (2 - 3 * t) j) (-3 * deriv f (2 - 3 * t) j) t :=
    fun j => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h
  exact ((((hj 0).add_const 1).div_const c).prodMk
    (((hj 1).div_const 2).prodMk ((hj 2).add_const 1))).deriv

/-- **Arcs in a box and string links agree.** Let the curves `P p` be smooth, in the box for the
parameters from `0` to `1`, and straight before and after. They are arcs in the sense of
`Canon.BraidWord.IsArcs` exactly when they form a string link in the sense of
`TangleB.IsStringLink`, once they are reversed and the box is moved into the inside of a box of
width one and height three. -/
theorem isArcs_iff_isStringLink :
    IsArcs P ↔ ((∀ p, ContDiff ℝ ∞ (P p)) ∧
      (∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = !₂[(p : ℝ) + 1, 0, z]) ∧
      ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z ∈ box m) ∧
      ∃ T : TangleB m 0, T.IsStringLink (fun p => ((p : ℝ) + 2) / (m + 3)) ∧ ∀ p t,
        T.arc p t = ((P p (2 - 3 * t) 0 + 1) / (m + 3), P p (2 - 3 * t) 1 / 2,
          P p (2 - 3 * t) 2 + 1) := by
  have hbox : ∀ {x}, x ∈ box m ↔ (x 0 ∈ Icc (0 : ℝ) (m + 1) ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧
      x 2 ∈ Icc (0 : ℝ) 1) := Iff.rfl
  have hm0 : (0 : ℝ) < m + 3 := by positivity
  constructor
  · intro h
    have hs : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = !₂[(p : ℝ) + 1, 0, z] := fun p z hz => by
      rw [h.straight p z hz, Canon.BraidWord.strand_nil]
    -- all points of the arcs are distinct, also outside the box
    have hheight : ∀ p t, t ∈ Icc (0 : ℝ) 1 ∨
        P p t 2 ∉ Icc (0 : ℝ) 1 ∧ P p t = !₂[(p : ℝ) + 1, 0, t] := fun p t => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · exact .inl ht
      · have h := hs p t fun h => ht (Ioo_subset_Icc_self h)
        exact .inr ⟨by simpa [h] using ht, h⟩
    have hinj : ∀ p q s t, P p s = P q t → p = q ∧ s = t := fun p q s t e => by
      rcases hheight p s with h₁ | ⟨h₁, h₁'⟩ <;> rcases hheight q t with h₂ | ⟨h₂, h₂'⟩
      · exact h.injective p q s h₁ t h₂ e
      · exact absurd (hbox.1 (h.mem p s h₁)).2.2 (e ▸ h₂)
      · exact absurd (hbox.1 (h.mem q t h₂)).2.2 (e ▸ h₁)
      · rw [h₁', h₂'] at e
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
        simp at h0 h2
        exact ⟨Fin.ext h0, h2⟩
    have h0 : ∀ p, ((P p (2 - 3 * 0) 0 + 1) / (m + 3), P p (2 - 3 * 0) 1 / 2,
        P p (2 - 3 * 0) 2 + 1) = (((p : ℝ) + 2) / (m + 3), (0 : ℝ), (3 : ℝ)) := fun p => by
      rw [hs p (2 - 3 * 0) (by norm_num)]
      norm_num [add_assoc, Matrix.cons_val_two]
    have h1 : ∀ p, ((P p (2 - 3 * 1) 0 + 1) / (m + 3), P p (2 - 3 * 1) 1 / 2,
        P p (2 - 3 * 1) 2 + 1) = (((p : ℝ) + 2) / (m + 3), (0 : ℝ), (0 : ℝ)) := fun p => by
      rw [hs p (2 - 3 * 1) (by norm_num)]
      norm_num [add_assoc, Matrix.cons_val_two]
    have hp : ∀ p : Fin m, (p : ℝ) + 1 ≤ m := fun p => by exact_mod_cast p.isLt
    have hend : ∀ p : Fin m, 0 < ((p : ℝ) + 2) / (m + 3) ∧ ((p : ℝ) + 2) / (m + 3) < 1 :=
      fun p => ⟨by positivity, by rw [div_lt_one hm0]; linarith [hp p]⟩
    refine ⟨⟨h.contDiff, hs, h.mem⟩, ⟨1, 3, one_pos, three_pos, _, Fin.elim0, fun p => ?_,
      fun j => j.elim0, fun j => j.elim0, fun p t _ => ?_, fun j => j.elim0,
      fun p q t _ t' _ e => ?_, fun j => j.elim0, fun _ j => j.elim0, fun p t ht => ?_,
      fun j => j.elim0, fun p => ?_, fun p => ?_⟩, ⟨rfl, fun p => ⟨?_, ?_⟩⟩, fun p t => rfl⟩
    · have hj : ∀ j, ContDiff ℝ ∞ fun t => P p (2 - 3 * t) j := fun j =>
        (contDiff_euclidean.1 (h.contDiff p) j).comp (by fun_prop)
      exact (((hj 0).add contDiff_const).div_const _).prodMk
        (((hj 1).div_const _).prodMk ((hj 2).add contDiff_const))
    · rw [deriv_moved ((h.contDiff p).differentiable (by simp))]
      intro e
      refine h.deriv_ne_zero p (2 - 3 * t) ?_
      ext j
      simp [Prod.ext_iff, hm0.ne'] at e
      fin_cases j
      exacts [e.1, e.2.1, e.2.2]
    · simp only [Prod.mk.injEq, div_left_inj' hm0.ne', add_left_inj,
        div_left_inj' (two_ne_zero' ℝ)] at e
      obtain ⟨rfl, e⟩ := hinj p q _ _ (by ext j; fin_cases j; exacts [e.1, e.2.1, e.2.2])
      exact ⟨rfl, by linarith⟩
    · have hb : P p (2 - 3 * t) 0 ∈ Icc (0 : ℝ) (m + 1) ∧ P p (2 - 3 * t) 1 ∈ Icc (-1 : ℝ) 1 ∧
          P p (2 - 3 * t) 2 ∈ Ioo (-1 : ℝ) 2 := by
        rcases hheight p (2 - 3 * t) with h' | ⟨-, h'⟩
        · obtain ⟨a, b, c⟩ := hbox.1 (h.mem p _ h')
          exact ⟨a, b, by linarith [c.1], by linarith [c.2]⟩
        · rw [h']
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;>
            linarith [hp p, ht.1, ht.2, (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ p)]
      obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, c₀, c₁⟩ := hb
      refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
      · rw [div_lt_one hm0]
        linarith
      all_goals
        dsimp only
        linarith
    · rw [h0]
      exact ⟨(hend p).1, (hend p).2, rfl, .inr rfl⟩
    · rw [h1]
      exact ⟨(hend p).1, (hend p).2, rfl, .inl rfl⟩
    · exact h0 p
    · exact h1 p
  · rintro ⟨⟨hc, hs, hm⟩, T, hT, hP⟩
    refine ⟨hc, fun p z hz => ?_, hm, fun p q s hs t ht hpq => ?_, fun p t h => ?_⟩
    · rw [hs p z hz, Canon.BraidWord.strand_nil]
    · have ha : ∀ r : ℝ, 2 - 3 * ((2 - r) / 3) = r := fun r => by ring
      obtain ⟨h₁, h₂⟩ := T.arc_injective p q ((2 - s) / 3) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ((2 - t) / 3) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simp only [hP, ha, hpq])
      exact ⟨h₁, by linarith⟩
    · by_cases ht : t ∈ Icc (0 : ℝ) 1
      · refine T.arc_deriv_ne_zero p ((2 - t) / 3) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
        rw [funext (hP p), deriv_moved ((hc p).differentiable (by simp)),
          show 2 - 3 * ((2 - t) / 3) = t by ring, h]
        simp
      · -- outside the box the third coordinate is the parameter
        have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          ((hc p).differentiable (by simp) t).hasDerivAt
        rw [h, map_zero] at h2
        refine zero_ne_one (h2.unique ((hasDerivAt_id t).congr_of_eventuallyEq ?_))
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with z hz
        simp [hs p z fun h => hz (Ioo_subset_Icc_self h)]

end Published2.Links.Braid
