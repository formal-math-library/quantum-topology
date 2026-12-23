/-
The total area of a circle pattern with infinity in one of its triangles.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.CentreTriangles

/-!
# The total area of a circle pattern

Let the triangles of a circle pattern be ordered so that their areas are positive, but for the one
round infinity, whose area is negative.  Since the other ones are disjoint and lie in that triangle,
the total area is not positive.

A relation between the areas of the parts of the pattern that holds for infinity in any part forces
its coefficients to be equal.

## Main results

* `Canon.CirclePattern.IsPattern.tsum_area_nonpos`: the total area.
* `Canon.CirclePattern.eq_of_sum_mul_eq_zero`: the coefficients.
-/

noncomputable section

open Hyperbolic UniversalPairing Filter

namespace Canon.CirclePattern

/-- **Equal coefficients.** A relation between numbers with non-positive sum, all but one of which
are positive, has equal coefficients if that of the exception is greatest in absolute value. -/
theorem eq_of_sum_mul_eq_zero {I : Type*} [Fintype I] {w A : I → ℝ} {i₀ : I}
    (hw : ∀ i, |w i| ≤ |w i₀|) (hA : ∀ i, i ≠ i₀ → 0 < A i) (hS : ∑ i, A i ≤ 0)
    (h0 : ∑ i, w i * A i = 0) (i : I) : w i = w i₀ := by
  have key : ∀ w : I → ℝ, (∀ i, |w i| ≤ |w i₀|) → ∑ i, w i * A i = 0 → 0 ≤ w i₀ →
      ∀ i, w i = w i₀ := fun w hw h0 hpos i => by
    have hle : ∀ i, w i ≤ w i₀ := fun i => (le_abs_self _).trans
      ((hw i).trans_eq (abs_of_nonneg hpos))
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (w i₀ - w i) * A i := fun i _ => by
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · exact mul_nonneg (sub_nonneg.2 (hle i)) (hA i hi).le
    have hsum : ∑ i, (w i₀ - w i) * A i = w i₀ * ∑ i, A i := by
      simp only [sub_mul, Finset.sum_sub_distrib, h0, sub_zero, Finset.mul_sum]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (hsum ▸ mul_nonpos_of_nonneg_of_nonpos hpos hS) (Finset.sum_nonneg hnn)) i
      (Finset.mem_univ i)
    rcases eq_or_ne i i₀ with rfl | hi
    · rfl
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hA i hi).ne')).symm
  rcases le_total 0 (w i₀) with h | h
  · exact key w hw h0 h i
  · exact neg_injective (key (fun i => -w i) (fun i => by simpa using hw i)
      (by simpa using h0) (by simpa using h) i)

variable {F : Type*} {f g : F → ℝ}

/-- A triangle that is not flat has different vertices. -/
theorem ne_of_area_ne_zero {a b c : F} (h : area f g (a, b, c) ≠ 0) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by simp only [area]; ring)

/-- The area of a triangle depends on the order of its vertices only by its sign. -/
theorem abs_area_eq {a b c x y z : F} (hxyz : area f g (x, y, z) ≠ 0)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    |area f g (x, y, z)| = |area f g (a, b, c)| := by
  obtain ⟨hxy, hxz, hyz⟩ := ne_of_area_ne_zero hxyz
  rw [abs_eq_abs]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl ‹_›
    | exact .inl rfl
    | (left; simp only [area]; ring1)
    | (right; simp only [area]; ring1)

variable {D : SimpleGraph F} {κ : F → Bool} {wall : F → Wall} {P : F → F → F → Prop}

/-- **The total area**: if infinity lies beyond the circle of one shaded vertex, the total area of
all triangles, ordered so that only its own area is negative, is not positive. -/
theorem IsPattern.tsum_area_nonpos (h : IsPattern D κ wall)
    (hf : ∀ u, f u = -(wall u).b.re / (wall u).a) (hg : ∀ u, g u = -(wall u).b.im / (wall u).a)
    (hrot : ∀ {a b c}, P a b c → P b c a)
    (hP : ∀ {a b c}, P a b c → ∃ v, κ v = true ∧ {x | D.Adj v x} = {a, b, c} ∧
      0 < (wall v).a * area f g (a, b, c))
    {v₀ : F} (hv₀ : κ v₀ = true) (hex : ∃ a b c, P a b c ∧ {x | D.Adj v₀ x} = {a, b, c})
    (h₀ : (wall v₀).a < 0) (hpos : ∀ u, u ≠ v₀ → 0 < (wall u).a) :
    ∑' t : Triangle P, area f g t.1 ≤ 0 := by
  classical
  by_cases hs : Summable fun t : Triangle P => area f g t.1
  swap
  · rw [tsum_eq_zero_of_not_summable hs]
  -- the neighbours of the shaded vertices
  have h3 : ∀ v, ∃ t : F × F × F, κ v = true → {x | D.Adj v x} = {t.1, t.2.1, t.2.2} := fun v => by
    by_cases hv : κ v = true
    · obtain ⟨x, y, z, -, -, -, hxyz⟩ := Set.ncard_eq_three.1 (h.ncard_neighbours hv)
      exact ⟨(x, y, z), fun _ => hxyz⟩
    · exact ⟨(v, v, v), fun hv' => absurd hv' hv⟩
  choose nb hnb using h3
  choose sh hsh using fun t : Triangle P => hP t.2
  have hne : ∀ t : Triangle P, area f g t.1 ≠ 0 := fun t e => by
    have := (hsh t).2.2
    rw [show (t.1.1, t.1.2.1, t.1.2.2) = t.1 from rfl, e, mul_zero] at this
    exact this.false
  have habs : ∀ (t : Triangle P) (v), κ v = true → {x | D.Adj v x} = {t.1.1, t.1.2.1, t.1.2.2} →
      |area f g t.1| = |area f g (nb v)| := fun t v hv hvt => by
    have hmem : ∀ x, x ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Set F) →
        x = (nb v).1 ∨ x = (nb v).2.1 ∨ x = (nb v).2.2 := fun x hx => by
      rwa [← hvt, hnb v hv] at hx
    exact abs_area_eq (hne t) (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))
  have hinj : ∀ t t' : Triangle P, sh t = sh t' → t.1.1 = t'.1.1 → t = t' := by
    rintro ⟨⟨x, y, z⟩, ht⟩ ⟨⟨x', y', z'⟩, ht'⟩ e e'
    have h1 := hsh ⟨(x, y, z), ht⟩
    have h2 := hsh ⟨(x', y', z'), ht'⟩
    rw [← e] at h2
    dsimp only at e' h1 h2
    subst e'
    have h5 := ne_of_area_ne_zero (hne ⟨(x, y', z'), ht'⟩)
    have h6 : y' ∈ ({x, y, z} : Set F) := by rw [← h1.2.1, h2.2.1]; simp
    have h7 : z' ∈ ({x, y, z} : Set F) := by rw [← h1.2.1, h2.2.1]; simp
    rcases h6 with rfl | rfl | rfl
    · exact absurd rfl h5.1
    · rcases h7 with rfl | rfl | rfl
      exacts [absurd rfl h5.2.1, absurd rfl h5.2.2, rfl]
    · rcases h7 with rfl | rfl | rfl
      · exact absurd rfl h5.2.1
      · have h8 := add_pos h1.2.2 h2.2.2
        rw [← mul_add] at h8
        refine absurd h8 (not_lt.2 (le_of_eq ?_))
        simp only [area]
        ring
      · exact absurd rfl h5.2.2
  obtain ⟨a, b, c, habc, hv⟩ := hex
  let t₀ : Triangle P := ⟨(a, b, c), habc⟩
  let t₁ : Triangle P := ⟨(b, c, a), hrot habc⟩
  let t₂ : Triangle P := ⟨(c, a, b), hrot (hrot habc)⟩
  have huniq : ∀ {v}, κ v = true → {x | D.Adj v x} = {a, b, c} → v = v₀ := fun {v} hκ hv' => by
    by_contra hc
    obtain ⟨x, hx, hx'⟩ := h.exists_not_adj hκ hv₀ hc
    exact hx' ((hv.symm ▸ hv' ▸ hx : x ∈ {x | D.Adj v₀ x}))
  have hT : ∀ t ∈ ({t₀, t₁, t₂} : Finset (Triangle P)), sh t = v₀ := fun t ht => by
    refine huniq (hsh t).1 ((hsh t).2.1.trans ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · ext x; simp [t₁]; tauto
    · ext x; simp [t₂]; tauto
  have hcard : ({t₀, t₁, t₂} : Finset (Triangle P)).card = 3 := by
    obtain ⟨hab, hac, hbc⟩ := ne_of_area_ne_zero (hne t₀)
    refine Finset.card_eq_three.2 ⟨t₀, t₁, t₂, fun e => hab ?_, fun e => hac ?_, fun e => hbc ?_,
      rfl⟩
    exacts [congrArg (fun t : Triangle P => t.1.1) e, congrArg (fun t : Triangle P => t.1.1) e,
      congrArg (fun t : Triangle P => t.1.1) e]
  refine le_of_tendsto hs.hasSum (eventually_atTop.2 ⟨{t₀, t₁, t₂}, fun J hJ => ?_⟩)
  have h1 : ∑ t ∈ J with sh t = v₀, area f g t.1 ≤ -(3 * |area f g (nb v₀)|) := by
    have hneg : ∀ t, sh t = v₀ → area f g t.1 = -|area f g (nb v₀)| := fun t ht => by
      have h2 := (hsh t).2.2
      rw [ht] at h2
      rw [← habs t v₀ hv₀ (ht ▸ (hsh t).2.1), abs_of_neg (neg_of_mul_pos_right h2 h₀.le), neg_neg]
    rw [Finset.sum_congr rfl fun t ht => hneg t (Finset.mem_filter.1 ht).2, Finset.sum_const,
      nsmul_eq_mul, mul_neg]
    refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have := Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨hJ ht, hT t ht⟩
    rw [hcard] at this
    exact_mod_cast this
  have h2 : ∑ t ∈ J with ¬ sh t = v₀, area f g t.1 ≤ 3 * |area f g (nb v₀)| := by
    have hfib : ∀ v, ((J.filter fun t => ¬ sh t = v₀).filter fun t => sh t = v).card ≤ 3 := by
      intro v
      by_cases hκ : κ v = true
      · have hfin : {x | D.Adj v x}.Finite := Set.finite_of_ncard_ne_zero (by
          rw [h.ncard_neighbours hκ]; decide)
        rw [← h.ncard_neighbours hκ, Set.ncard_eq_toFinset_card _ hfin]
        refine Finset.card_le_card_of_injOn (fun t => t.1.1) (fun t ht => ?_)
          fun t ht t' ht' e => ?_
        · refine hfin.mem_toFinset.2 ?_
          rw [← (Finset.mem_filter.1 ht).2, (hsh t).2.1]
          exact Set.mem_insert _ _
        · exact hinj t t' ((Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 ht').2.symm) e
      · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {t} _ ht => hκ ?_)).le.trans
          (Nat.zero_le _)
        rw [← ht]
        exact (hsh t).1
    calc ∑ t ∈ J with ¬ sh t = v₀, area f g t.1
        ≤ ∑ t ∈ J with ¬ sh t = v₀, |area f g (nb (sh t))| :=
          Finset.sum_le_sum fun t _ => (le_abs_self _).trans_eq (habs t _ (hsh t).1 (hsh t).2.1)
      _ = ∑ v ∈ (J.filter fun t => ¬ sh t = v₀).image sh,
            ((J.filter fun t => ¬ sh t = v₀).filter fun t => sh t = v).card •
              |area f g (nb v)| := Finset.sum_comp (fun v => |area f g (nb v)|) sh
      _ ≤ ∑ v ∈ (J.filter fun t => ¬ sh t = v₀).image sh, 3 • |area f g (nb v)| :=
          Finset.sum_le_sum fun v _ => nsmul_le_nsmul_left (abs_nonneg _) (hfib v)
      _ ≤ 3 * |area f g (nb v₀)| := by
          rw [← Finset.smul_sum, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left (h.sum_abs_area_le hf hg (hnb _) hv₀ h₀ hpos _ ?_)
            (by norm_num)
          simp only [Finset.mem_image, Finset.mem_filter]
          rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
          exact ⟨(hsh t).1, ht⟩
  rw [← Finset.sum_filter_add_sum_filter_not J fun t => sh t = v₀]
  linarith

end Canon.CirclePattern

end
