/-
The scalar of a framed diagram when the base point of a lower circle passes a crossing.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Families
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality

/-!
# The base point of a lower circle passes a crossing

When an upper circle is pushed over the base point of a lower circle, the first crossing of the
lower circle becomes its last one. The rotation and the twist of the upper circle change by one
after this crossing. The scalar stays the same.

## Main results

* `IsReadingElement.pass_lower`: the scalar after the push.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open scoped Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {g : ℕ}
  {S : Type*} {α β β' : Fin g → Circle → S} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
  {z : End (𝟙_ C)}

/-- **The scalar after an upper circle has been pushed over the base point of a lower circle.** The
first crossing of the lower circle `i₀`, at the angle `s₀`, becomes its last one, at `s₁`. -/
theorem IsReadingElement.pass_lower (hz : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    (hα : ∀ i i' z z', α i z = α i' z' → i = i' ∧ z = z')
    (hβ : ∀ j j' w w', β j w = β j' w' → j = j' ∧ w = w') {i₀ j₀ : Fin g} {s₀ s₁ u₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo 0 (2 * π)) (hs₁ : s₁ ∈ Ioo 0 (2 * π)) (hu₀ : u₀ ∈ Ioo 0 (2 * π))
    (h₀ : α i₀ (Circle.exp s₀) = β j₀ (Circle.exp u₀))
    (h₁ : α i₀ (Circle.exp s₁) = β' j₀ (Circle.exp u₀))
    (hne : ∀ i j z w, (j ≠ j₀ ∨ w ≠ Circle.exp u₀) → (α i z = β' j w ↔ α i z = β j w))
    (hfirst : ∀ s ∈ Ioo 0 s₀, ∀ j w, α i₀ (Circle.exp s) ≠ β j w)
    (hlast : ∀ s ∈ Ico s₁ (2 * π), ∀ j w, α i₀ (Circle.exp s) ≠ β j w) {ϑ ψ : ℝ → ℝ} {m N : ℤ}
    (hm : (m : ℝ) - 1 / 2 = θl i₀)
    (hN : 2 * (ϑl i₀ s₀ - ϑu j₀ u₀) ∈ Ioo (-2 * N - 1 : ℝ) (-2 * N))
    (hN' : 2 * (ϑl i₀ s₁ - ϑ u₀) ∈ Ioo (-2 * N - 1 + 2 * m : ℝ) (-2 * N + 2 * m))
    (ht : ψ u₀ - ψl i₀ s₁ = ψu j₀ u₀ - ψl i₀ s₀ + (m - 1))
    (hbefore : ∀ u ∈ Ioo 0 u₀, ∀ i z, α i z = β j₀ (Circle.exp u) →
      ϑ u = ϑu j₀ u ∧ ψ u = ψu j₀ u)
    (hafter : ∀ u ∈ Ioo u₀ (2 * π), ∀ i z, α i z = β j₀ (Circle.exp u) →
      ϑ u = ϑu j₀ u - 1 ∧ ψ u = ψu j₀ u - 1) :
    IsReadingElement P α β' θl ϑl ψl (Function.update θu j₀ (θu j₀ - 1)) (Function.update ϑu j₀ ϑ)
      (Function.update ψu j₀ ψ) z := by
  classical
  obtain ⟨c, lower, upper, n, t, hread, el, mu, hel, hmu, hval⟩ := hz
  have hnodup := hread.nodup
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := hread
  have hexp : InjOn Circle.exp (Ioo 0 (2 * π)) :=
    (Circle.exp_injOn_Ico (by linarith)).mono Ioo_subset_Ico_self
  -- the crossing
  obtain ⟨x₀, hx₀⟩ := hall i₀ j₀ _ _ h₀
  obtain ⟨hi, hs⟩ := hα _ _ _ _ hx₀
  obtain ⟨hj, hu⟩ := hβ _ _ _ _ ((hx x₀).2.2.1.symm.trans (hx₀.trans h₀))
  replace hs := hexp (hx x₀).1 hs₀ hs
  replace hu := hexp (hx x₀).2.1 hu₀ hu
  have hxs : ∀ x, i x = i₀ → s x = s₀ → x = x₀ := fun x h1 h2 => hinj _ _ (by rw [h1, h2, hx₀])
  have hxu : ∀ x, j x = j₀ → u x = u₀ → x = x₀ := fun x h1 h2 => hinj _ _ (by
    rw [(hx x).2.2.1, (hx x₀).2.2.1, h1, h2, hj, hu])
  -- the lists
  have hmin : ∀ x, i x = i₀ → x ≠ x₀ → s₀ < s x := fun x h1 h2 => by
    rcases lt_trichotomy (s x) s₀ with h | h | h
    · exact (hfirst _ ⟨(hx x).1.1, h⟩ _ _ (h1 ▸ (hx x).2.2.1)).elim
    · exact (h2 (hxs x h1 h)).elim
    · exact h
  obtain ⟨l, hl⟩ : ∃ l, lower i₀ = x₀ :: l := by
    rcases hlo : lower i₀ with - | ⟨y, l⟩
    · have := ((hlow i₀).2 x₀).2 hi
      rw [hlo] at this
      simp at this
    · by_cases hy : y = x₀
      · exact ⟨l, by rw [hy]⟩
      · have h1 := (hlow i₀).1
        have h2 := ((hlow i₀).2 x₀).2 hi
        have h3 := ((hlow i₀).2 y).1 (by rw [hlo]; exact List.mem_cons_self)
        rw [hlo] at h1 h2
        have h4 := (List.pairwise_cons.1 h1).1 x₀ ((List.mem_cons.1 h2).resolve_left (Ne.symm hy))
        exact ((h4.trans_eq hs).not_gt (hmin y h3 hy)).elim
  obtain ⟨u₁, u₂, hu₁⟩ := List.append_of_mem (((hupp j₀).2 x₀).2 hj)
  have hsort := (hupp j₀).1
  rw [hu₁] at hsort
  have hu₂ : ∀ x, x ∈ u₂ ↔ j x = j₀ ∧ u₀ < u x := fun x => by
    constructor
    · intro h
      refine ⟨((hupp j₀).2 x).1 (by rw [hu₁]; simp [h]), ?_⟩
      rw [← hu]
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1).1 x h
    · rintro ⟨h1, h2⟩
      have h3 := ((hupp j₀).2 x).2 h1
      rw [hu₁, List.mem_append, List.mem_cons] at h3
      rcases h3 with h3 | rfl | h3
      · exact (((List.pairwise_append.1 hsort).2.2 x h3 x₀ List.mem_cons_self).not_gt
          (hu.trans_lt h2)).elim
      · exact (h2.ne' hu).elim
      · exact h3
  have hn₀ : n x₀ = -2 * N - 1 := by
    obtain ⟨-, -, -, h1, h2, -⟩ := hx x₀
    rw [hi, hj, hs, hu] at h1 h2
    have h3 : (n x₀ : ℝ) < -2 * N := h1.trans hN.2
    have h4 : (-2 * N - 1 : ℝ) < n x₀ + 1 := hN.1.trans h2
    have h5 : n x₀ < -2 * N := by exact_mod_cast h3
    have h6 : -2 * N - 1 < n x₀ + 1 := by exact_mod_cast h4
    omega
  have hel₀ : el i₀ = m := by
    have h1 := (hel i₀).trans hm.symm
    have h2 : (el i₀ : ℝ) = m := by linarith
    exact_mod_cast h2
  refine ⟨c, Function.update lower i₀ (l ++ [x₀]), upper,
    fun y => if y = x₀ then n y + 2 * m else if y ∈ u₂ then n y + 2 else n y,
    fun y => if y = x₀ then t y + (m - 1) else if y ∈ u₂ then t y - 1 else t y,
    ⟨i, j, Function.update s x₀ s₁, u, fun x => ?_, fun x y hxy => ?_, fun i₁ j₁ z w hzw => ?_,
      fun i₁ => ?_, hupp⟩, el, Function.update mu j₀ (mu j₀ + 1), hel, fun j₁ => ?_,
      hval.trans ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx x
    by_cases hxx : x = x₀
    · subst hxx
      simp only [Function.update_self, if_true, hi, hj, hu]
      refine ⟨hs₁, hu₀, h₁, ?_, ?_, ?_⟩
      · rw [hn₀]
        push_cast
        linarith [hN'.1]
      · rw [hn₀]
        push_cast
        linarith [hN'.2]
      · rw [hi, hj, hs, hu] at h6
        push_cast
        linarith
    · simp only [Function.update_of_ne hxx, if_neg hxx]
      have hjw : j x ≠ j₀ ∨ Circle.exp (u x) ≠ Circle.exp u₀ := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hxx (hxu x h.1 (hexp h2 hu₀ h.2))
      refine ⟨h1, h2, (hne _ _ _ _ hjw).2 h3, ?_⟩
      by_cases hjx : j x = j₀
      · rw [hjx] at h3 h4 h5 h6 ⊢
        simp only [Function.update_self, hu₂, hjx, true_and]
        rcases lt_trichotomy (u x) u₀ with h | h | h
        · obtain ⟨a1, a2⟩ := hbefore _ ⟨h2.1, h⟩ _ _ h3
          rw [if_neg h.not_gt, if_neg h.not_gt, a1, a2]
          exact ⟨h4, h5, h6⟩
        · exact (hxx (hxu x hjx h)).elim
        · obtain ⟨a1, a2⟩ := hafter _ ⟨h, h2.2⟩ _ _ h3
          rw [if_pos h, if_pos h, a1, a2]
          push_cast
          exact ⟨by linarith, by linarith, by linarith⟩
      · have h7 : x ∉ u₂ := fun h => hjx ((hu₂ x).1 h).1
        simp only [Function.update_of_ne hjx, if_neg h7]
        exact ⟨h4, h5, h6⟩
  · have key : ∀ x, x ≠ x₀ → α (i x) (Circle.exp (s x)) ≠ α i₀ (Circle.exp s₁) := fun x _ h => by
      obtain ⟨h1, h2⟩ := hα _ _ _ _ h
      exact hlast _ ⟨le_rfl, hs₁.2⟩ _ _ (h.symm.trans (hx x).2.2.1)
    by_cases h1 : x = x₀ <;> by_cases h2 : y = x₀
    · rw [h1, h2]
    · rw [h1, Function.update_self, Function.update_of_ne h2, hi] at hxy
      exact (key y h2 hxy.symm).elim
    · rw [h2, Function.update_self, Function.update_of_ne h1, hi] at hxy
      exact (key x h1 hxy).elim
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hxy
      exact hinj _ _ hxy
  · by_cases hjw : j₁ ≠ j₀ ∨ w ≠ Circle.exp u₀
    · obtain ⟨x, hxz⟩ := hall i₁ j₁ z w ((hne _ _ _ _ hjw).1 hzw)
      have hxx : x ≠ x₀ := by
        rintro rfl
        have h1 := (hx₀.trans h₀).symm.trans (hxz.trans ((hne _ _ _ _ hjw).1 hzw))
        obtain ⟨h2, h3⟩ := hβ _ _ _ _ h1
        rcases hjw with h | h
        · exact h h2.symm
        · exact h h3.symm
      exact ⟨x, by rw [Function.update_of_ne hxx, hxz]⟩
    · rw [not_or, not_not, not_not] at hjw
      refine ⟨x₀, ?_⟩
      rw [Function.update_self, hi, h₁, hzw, hjw.1, hjw.2]
  · by_cases hii : i₁ = i₀
    · subst hii
      rw [Function.update_self]
      have h1 := (hlow i₁).1
      rw [hl, List.pairwise_cons] at h1
      have hlx : ∀ x ∈ l, x ≠ x₀ ∧ i x = i₁ := fun x hxl => by
        refine ⟨fun h => ?_, ((hlow i₁).2 x).1 (by rw [hl]; exact List.mem_cons_of_mem _ hxl)⟩
        have := h1.1 x hxl
        rw [h] at this
        exact this.false
      refine ⟨List.pairwise_append.2 ⟨h1.2.imp_of_mem fun {x y} hxl hyl hxy => ?_,
        List.pairwise_singleton _ _, fun x hxl y hy => ?_⟩, fun x => ?_⟩
      · rwa [Function.update_of_ne (hlx x hxl).1, Function.update_of_ne (hlx y hyl).1]
      · rw [List.mem_singleton.1 hy, Function.update_self, Function.update_of_ne (hlx x hxl).1]
        by_contra h
        exact hlast _ ⟨not_lt.1 h, (hx x).1.2⟩ _ _ ((hlx x hxl).2 ▸ (hx x).2.2.1)
      · have h2 := (hlow i₁).2 x
        rw [hl, List.mem_cons] at h2
        rw [List.mem_append, List.mem_singleton, or_comm]
        exact h2
    · rw [Function.update_of_ne hii]
      refine ⟨(hlow i₁).1.imp_of_mem fun {x y} hxl hyl hxy => ?_, (hlow i₁).2⟩
      have hxx : ∀ x ∈ lower i₁, x ≠ x₀ := fun x hxl h =>
        hii ((((hlow i₁).2 x).1 hxl).symm.trans (h ▸ hi))
      rwa [Function.update_of_ne (hxx x hxl), Function.update_of_ne (hxx y hyl)]
  · by_cases hjj : j₁ = j₀
    · subst hjj
      have := hmu j₁
      simp only [Function.update_self] at this ⊢
      push_cast
      linarith
    · simpa only [Function.update_of_ne hjj] using hmu j₁
  · have h := AdditionalLemmas.Hennings.contraction_ofFn_base_lower_even P (fun i => (el i, lower i))
      (fun j => (mu j, upper j)) i₀ j₀ (l := l) (u₁ := u₁) (u₂ := u₂) (fun x => n x + 1) t hl hu₁
      (by rwa [List.flatMap_def, List.map_ofFn])
      ⟨-N, by simp only [hn₀]; ring⟩
    refine h.symm.trans ?_
    congr 1
    · refine congrArg List.ofFn (funext fun p => ?_)
      by_cases hp : p = i₀
      · subst hp
        simp
      · simp [hp]
    · refine congrArg List.ofFn (funext fun p => ?_)
      by_cases hp : p = j₀
      · subst hp
        simp
      · simp [hp]
    · funext y
      simp only [hel₀]
      split_ifs <;> ring
    · funext y
      simp only [hel₀]

end FurtherProofs.KuperbergFramed
