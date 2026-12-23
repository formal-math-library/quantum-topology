/-
The lists and labels of a framed diagram after an upper circle has been slid over another one.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Slide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NamedReading

/-!
# An upper circle slid over another one

An upper circle of a framed diagram is slid over another upper circle: part of it is replaced by an
arc which runs once along the other circle and has a copy of each of its crossings. The copies stand
next to the crossings on the lower circles, and their labels differ from those of the crossings by
constants. Kuperberg's rule gives the same endomorphism for the new circles.

## Main results

* `IsReadingElement.slide`: the endomorphism after the slide.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open AdditionalLemmas.Hennings (contraction)
open scoped Real

universe w v u

namespace FurtherProofs.KuperbergFramed

/-- A list in increasing order stays so with copies next to some of its entries, if no other entry
stands between an entry and its copy. -/
theorem pairwise_withCopies {X : Type w} [DecidableEq X] {c l : List X} {s : X → X} {n : X → ℤ}
    {f : X → ℝ} (hl : l.Pairwise fun x y => f x < f y)
    (hs : ∀ x ∈ l, x ∈ c → (Even (n x) → f x < f (s x)) ∧ (¬Even (n x) → f (s x) < f x) ∧
      ∀ y ∈ l, y ≠ x → f y ∉ uIcc (f x) (f (s x)) ∧ (y ∈ c → f (s y) ∉ uIcc (f x) (f (s x)))) :
    (withCopies c s n l).Pairwise fun x y => f x < f y := by
  refine List.pairwise_flatMap.2 ⟨fun x hx => ?_, hl.imp_of_mem fun {x y} hx hy hxy => ?_⟩
  · by_cases h1 : x ∈ c
    · rw [if_pos h1]
      split_ifs with h2
      · simpa using (hs x hx h1).1 h2
      · simpa using (hs x hx h1).2.1 h2
    · simp [h1]
  · have key {z : X} : ∀ a ∈ (if z ∈ c then (if Even (n z) then [z, s z] else [s z, z]) else [z]),
        a = z ∨ z ∈ c ∧ a = s z := fun a ha => by
      split_ifs at ha with h1 h2
      · simp at ha
        tauto
      · simp at ha
        tauto
      · simp at ha
        tauto
    have hne : y ≠ x := fun h => (h ▸ hxy).false
    have h1 : ∀ a, (a = x ∨ x ∈ c ∧ a = s x) → f a < f y := by
      rintro a (rfl | ⟨hc, rfl⟩)
      · exact hxy
      · by_contra h
        exact ((hs x hx hc).2.2 y hy hne).1 (Icc_subset_uIcc ⟨hxy.le, not_lt.1 h⟩)
    intro a ha b hb
    rcases key b hb with rfl | ⟨hc, rfl⟩
    · exact h1 a (key a ha)
    · by_contra h
      have h2 : f a ∈ uIcc (f y) (f (s y)) :=
        Icc_subset_uIcc' ⟨not_lt.1 h, (h1 a (key a ha)).le⟩
      rcases key a ha with rfl | ⟨hc', rfl⟩
      · exact ((hs y hy hc).2.2 a hx hne.symm).1 h2
      · exact ((hs y hy hc).2.2 x hx hne.symm).2 hc' h2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H]

/-- The crossings may have any names. -/
theorem IsReading.isReadingElement {L : C} {P : TypedIntegrals H L} {S : Type*} {g : ℕ}
    {α β : Fin g → Circle → S} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {X : Type}
    [Finite X] [DecidableEq X] {lower upper : Fin g → List X} {n t : X → ℤ}
    (h : IsReading α β ϑl ψl ϑu ψu lower upper n t) {el mu : Fin g → ℤ}
    (hel : ∀ i, (el i : ℝ) - 1 / 2 = θl i) (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -θu j) :
    IsReadingElement P α β θl ϑl ψl θu ϑu ψu
      (contraction P (List.ofFn fun i => (el i, lower i)) (List.ofFn fun j => (mu j, upper j))
        (fun x => n x + 1) t) := by
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  obtain ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩ := h
  have hmap {l : List X} {x : Fin c} : x ∈ l.map e ↔ e.symm x ∈ l := by
    rw [List.mem_map]
    exact ⟨fun ⟨a, h1, h2⟩ => by rwa [← h2, e.symm_apply_apply], fun h => ⟨_, h, by simp⟩⟩
  refine ⟨c, fun i => (lower i).map e, fun j => (upper j).map e, n ∘ e.symm, t ∘ e.symm,
    ⟨i ∘ e.symm, j ∘ e.symm, s ∘ e.symm, u ∘ e.symm, fun x => hx _, fun x y hxy =>
      e.symm.injective (hinj _ _ hxy), fun i₀ j₀ z w h => ?_, fun p => ⟨?_, fun x => ?_⟩,
      fun q => ⟨?_, fun x => ?_⟩⟩, el, mu, hel, hmu, ?_⟩
  · obtain ⟨x, hx⟩ := hall i₀ j₀ z w h
    exact ⟨e x, by simpa using hx⟩
  · exact List.pairwise_map.2 ((hlow p).1.imp fun h => by simpa using h)
  · exact hmap.trans ((hlow p).2 _)
  · exact List.pairwise_map.2 ((hupp q).1.imp fun h => by simpa using h)
  · exact hmap.trans ((hupp q).2 _)
  · have h1 := AdditionalLemmas.Hennings.contraction_map P e.injective
      (List.ofFn fun i => (el i, lower i)) (List.ofFn fun j => (mu j, upper j))
      (fun x => n (e.symm x) + 1) (fun x => t (e.symm x))
    simp only [List.map_ofFn, e.symm_apply_apply] at h1
    exact h1.symm

/-- **An upper circle slid over another one.** The circle `γ` agrees with the upper circle `β j`
except between `u₀` and `u₁`, where it meets the lower circles in copies of the crossings of `β m`.
Behind this part the rotation and the twist are larger by `k`, where `k + 1 / 2` is the total
rotation along `β m`. -/
theorem IsReadingElement.slide {L : C} {P : TypedIntegrals H L} {S : Type*} {g : ℕ}
    {α β : Fin g → Circle → S} {γ : Circle → S} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
    {w : End (𝟙_ C)} (hw : IsReadingElement P α β θl ϑl ψl θu ϑu ψu w)
    (hβ : ∀ l z l' z', β l z = β l' z' → l = l' ∧ z = z') {m j : Fin g} (hmj : m ≠ j)
    (hγ : Function.Injective γ) (hγβ : ∀ l, l ≠ j → ∀ z z', γ z ≠ β l z') {u₀ u₁ : ℝ}
    (h₀ : 0 < u₀) (h₀₁ : u₀ < u₁) (h₁ : u₁ < 2 * π)
    (hout : ∀ u ∈ Icc 0 (2 * π), u ∉ Ioo u₀ u₁ → γ (Circle.exp u) = β j (Circle.exp u))
    (hold : ∀ u ∈ Ioo u₀ u₁, ∀ i z, α i z ≠ β j (Circle.exp u)) {V ϑ ψ : ℝ → ℝ} {a b k : ℤ}
    (hk : (k : ℝ) + 1 / 2 = θu m)
    (hbefore : ∀ u ∈ Ioc 0 u₀, ∀ i z, α i z = β j (Circle.exp u) → ϑ u = ϑu j u ∧ ψ u = ψu j u)
    (hafter : ∀ u ∈ Ico u₁ (2 * π), ∀ i z, α i z = β j (Circle.exp u) →
      ϑ u = ϑu j u + k ∧ ψ u = ψu j u + k)
    (hV : ∀ u ∈ Ioo 0 (2 * π), ∀ u' ∈ Ioo 0 (2 * π), (∃ i z, α i z = β m (Circle.exp u)) →
      (∃ i z, α i z = β m (Circle.exp u')) → u < u' → V u < V u')
    (hcopy : ∀ i, ∀ s ∈ Ioo 0 (2 * π), ∀ u ∈ Ioo 0 (2 * π),
      α i (Circle.exp s) = β m (Circle.exp u) → V u ∈ Ioo u₀ u₁ ∧ ∃ s' ∈ Ioo 0 (2 * π),
        α i (Circle.exp s') = γ (Circle.exp (V u)) ∧
        ψ (V u) - ψl i s' = ψu m u - ψl i s + b ∧ ∃ N : ℤ,
          2 * (ϑl i s - ϑu m u) ∈ Ioo (N : ℝ) (N + 1) ∧
          2 * (ϑl i s' - ϑ (V u)) ∈ Ioo (N + 2 * a : ℝ) (N + 2 * a + 1) ∧
          (Odd N → s < s') ∧ (Even N → s' < s) ∧
          ∀ τ ∈ Ioo (min s s') (max s s'), ∀ z,
            (∀ l, α i (Circle.exp τ) ≠ β l z) ∧ α i (Circle.exp τ) ≠ γ z)
    (hfinger : ∀ v ∈ Ioo u₀ u₁, ∀ i z, α i z = γ (Circle.exp v) →
      ∃ u ∈ Ioo 0 (2 * π), V u = v ∧ ∃ i z, α i z = β m (Circle.exp u)) :
    IsReadingElement P α (Function.update β j γ) θl ϑl ψl (Function.update θu j (θu j + k))
      (Function.update ϑu j ϑ) (Function.update ψu j ψ) w := by
  classical
  obtain ⟨c, lower, upper, n, t, ⟨p, q, s, u, hx, hinj, hall, hlow, hupp⟩, el, mu, hel, hmu, rfl⟩ :=
    hw
  have hexp : ∀ {a b : ℝ}, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) →
      Circle.exp a = Circle.exp b → a = b := fun {a b} ha hb hab =>
    Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith) (Ioo_subset_Ico_self ha)
      (Ioo_subset_Ico_self hb) hab
  -- the copies of the crossings
  have hc (x : {x // q x = m}) : V (u x) ∈ Ioo u₀ u₁ ∧ ∃ s' ∈ Ioo 0 (2 * π),
      α (p x) (Circle.exp s') = γ (Circle.exp (V (u x))) ∧
      ψ (V (u x)) - ψl (p x) s' = t x + b ∧
      2 * (ϑl (p x) s' - ϑ (V (u x))) ∈ Ioo (n x + 2 * a : ℝ) (n x + 2 * a + 1) ∧
      (Odd (n x) → s x < s') ∧ (Even (n x) → s' < s x) ∧
      ∀ τ ∈ Ioo (min (s x) s') (max (s x) s'), ∀ z,
        (∀ l, α (p x) (Circle.exp τ) ≠ β l z) ∧ α (p x) (Circle.exp τ) ≠ γ z := by
    obtain ⟨x, rfl⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx x
    obtain ⟨h7, s', hs', h8, h9, N, h10, h11, h12, h13, h14⟩ := hcopy _ _ h1 _ h2 h3
    have hN : N = n x := by
      have h15 : (N : ℝ) < n x + 1 := h10.1.trans h5
      have h16 : (n x : ℝ) < N + 1 := h4.trans h10.2
      have h17 : N < n x + 1 := by exact_mod_cast h15
      have h18 : n x < N + 1 := by exact_mod_cast h16
      omega
    subst hN
    exact ⟨h7, s', hs', h8, h6 ▸ h9, h11, h12, h13, h14⟩
  choose hVu s' hs' hγs hts hns hodd heven hfree using hc
  have hd (x : Fin c) (hqx : q x = j) : u x ≤ u₀ ∨ u₁ ≤ u x := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hold _ h _ _ (hqx ▸ (hx x).2.2.1)
  have hγx (x : Fin c) (hqx : q x = j) : γ (Circle.exp (u x)) = β j (Circle.exp (u x)) :=
    hout _ (Ioo_subset_Icc_self (hx x).2.1) fun h => hold _ h _ _ (hqx ▸ (hx x).2.2.1)
  -- the lists
  obtain ⟨d₁, hd₁⟩ : ∃ d, d = (upper j).filter fun x => u x ≤ u₀ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d, d = (upper j).filter fun x => u₁ ≤ u x := ⟨_, rfl⟩
  have hmem₁ (x : Fin c) : x ∈ d₁ ↔ q x = j ∧ u x ≤ u₀ := by simp [hd₁, (hupp j).2]
  have hmem₂ (x : Fin c) : x ∈ d₂ ↔ q x = j ∧ u₁ ≤ u x := by simp [hd₂, (hupp j).2]
  have hj : upper j = d₁ ++ d₂ := by
    refine eq_of_pairwise_lt (hupp j).1 (List.pairwise_append.2 ⟨hd₁ ▸ (hupp j).1.filter _,
      hd₂ ▸ (hupp j).1.filter _, fun x h1 y h2 => ?_⟩) fun x => ?_
    · exact (((hmem₁ x).1 h1).2.trans_lt h₀₁).trans_le ((hmem₂ y).1 h2).2
    · rw [List.mem_append, hmem₁, hmem₂, ← and_or_left, (hupp j).2]
      exact ⟨fun h => ⟨h, hd x h⟩, And.left⟩
  have hxc (x : Fin c) (y : {x // q x = m}) :
      α (p x) (Circle.exp (s x)) ≠ α (p y) (Circle.exp (s' y)) := fun h => by
    have h2 : γ (Circle.exp (V (u y))) = β (q x) (Circle.exp (u x)) :=
      (hγs y).symm.trans (h.symm.trans (hx x).2.2.1)
    by_cases hq : q x = j
    · have h3 := hexp ⟨h₀.trans (hVu y).1, (hVu y).2.trans h₁⟩ (hx x).2.1
        (hγ (h2.trans (hq ▸ (hγx x hq).symm)))
      rcases hd x hq with h4 | h4
      · exact ((hVu y).1.trans_eq h3).not_ge h4
      · exact (h3.symm.trans_lt (hVu y).2).not_ge h4
    · exact hγβ _ hq _ _ h2
  have hVV (x y : {x // q x = m}) : u x < u y → V (u x) < V (u y) :=
    hV _ (hx x).2.1 _ (hx y).2.1 ⟨_, _, x.2 ▸ (hx x).2.2.1⟩ ⟨_, _, y.2 ▸ (hx y).2.2.1⟩
  have hcc (x y : {x // q x = m}) (h : α (p x) (Circle.exp (s' x)) = α (p y) (Circle.exp (s' y))) :
      x = y := by
    have h2 := hexp ⟨h₀.trans (hVu x).1, (hVu x).2.trans h₁⟩
      ⟨h₀.trans (hVu y).1, (hVu y).2.trans h₁⟩ (hγ ((hγs x).symm.trans (h.trans (hγs y))))
    have h3 : u x = u y := by
      rcases lt_trichotomy (u x) (u y) with h3 | h3 | h3
      · exact ((hVV x y h3).ne h2).elim
      · exact h3
      · exact ((hVV y x h3).ne' h2).elim
    refine Subtype.ext (hinj _ _ ?_)
    rw [(hx x).2.2.1, (hx y).2.2.1, x.2, y.2, h3]
  have hI (x : {x // q x = m}) {τ : ℝ} (h : (∃ l z, α (p x) (Circle.exp τ) = β l z) ∨
      ∃ z, α (p x) (Circle.exp τ) = γ z) (h1 : τ ≠ s x) (h2 : τ ≠ s' x) :
      τ ∉ uIcc (s x) (s' x) := fun h3 => by
    have h4 : τ ∈ Ioo (min (s x) (s' x)) (max (s x) (s' x)) :=
      ⟨h3.1.lt_of_ne fun h => (min_choice (s x) (s' x)).elim (fun h5 => h1 (h.symm.trans h5))
        fun h5 => h2 (h.symm.trans h5), h3.2.lt_of_ne fun h => (max_choice (s x) (s' x)).elim
          (fun h5 => h1 (h.trans h5)) fun h5 => h2 (h.trans h5)⟩
    rcases h with ⟨l, z, h⟩ | ⟨z, h⟩
    · exact (hfree x τ h4 z).1 l h
    · exact (hfree x τ h4 z).2 h
  let copy : Fin c ⊕ {x // q x = m} → Fin c ⊕ {x // q x = m} :=
    Sum.elim (fun x => if h : q x = m then .inr ⟨x, h⟩ else .inl x) .inr
  have hcopy' (x : Fin c) (h : q x = m) : copy (.inl x) = .inr ⟨x, h⟩ := dif_pos h
  have hmem (y : Fin c ⊕ {x // q x = m}) :
      y ∈ ((upper m).map Sum.inl).map copy ↔ ∃ x : {x // q x = m}, .inr x = y := by
    rw [List.map_map, List.mem_map]
    exact ⟨fun ⟨x, h, h'⟩ => ⟨⟨x, ((hupp m).2 x).1 h⟩, (hcopy' x _).symm.trans h'⟩,
      fun ⟨x, h⟩ => ⟨x, ((hupp m).2 x).2 x.2, (hcopy' x x.2).trans h⟩⟩
  let n' : Fin c ⊕ {x // q x = m} → ℤ :=
    Sum.elim (fun x => if x ∈ d₂ then n x - 2 * k else n x) fun x => n x + 2 * a
  let t' : Fin c ⊕ {x // q x = m} → ℤ :=
    Sum.elim (fun x => if x ∈ d₂ then t x + k else t x) fun x => t x + b
  have hread : IsReading α (Function.update β j γ) ϑl ψl (Function.update ϑu j ϑ)
      (Function.update ψu j ψ)
      (fun i => withCopies ((upper m).map Sum.inl) copy (Sum.elim (fun x => n x + 1) 0)
        ((lower i).map Sum.inl))
      (Function.update (fun l => (upper l).map Sum.inl) j
        (d₁.map Sum.inl ++ ((upper m).map Sum.inl).map copy ++ d₂.map Sum.inl)) n' t' := by
    refine ⟨Sum.elim p (p ·), Sum.elim q fun _ => j, Sum.elim s s', Sum.elim u (V <| u ·), ?_, ?_,
      ?_, fun i => ⟨?_, fun x => ?_⟩, fun l => ⟨?_, fun x => ?_⟩⟩
    · rintro (x | x)
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx x
        refine ⟨h1, h2, ?_⟩
        by_cases hq : q x = j
        · rw [hq] at h3 h4 h5 h6
          simp only [n', t', Sum.elim_inl, hq, Function.update_self, hγx x hq, hmem₂, true_and]
          refine ⟨h3, ?_⟩
          rcases hd x hq with h7 | h7
          · obtain ⟨h8, h9⟩ := hbefore _ ⟨h2.1, h7⟩ _ _ h3
            rw [if_neg (h7.trans_lt h₀₁).not_ge, if_neg (h7.trans_lt h₀₁).not_ge, h8, h9]
            exact ⟨h4, h5, h6⟩
          · obtain ⟨h8, h9⟩ := hafter _ ⟨h7, h2.2⟩ _ _ h3
            rw [if_pos h7, if_pos h7, h8, h9]
            push_cast
            exact ⟨by linarith, by linarith, by linarith⟩
        · simp only [n', t', Sum.elim_inl, hmem₂, hq, false_and, if_false, Function.update_of_ne hq]
          exact ⟨h3, h4, h5, h6⟩
      · simp only [n', t', Sum.elim_inr, Function.update_self]
        push_cast
        exact ⟨hs' x, ⟨h₀.trans (hVu x).1, (hVu x).2.trans h₁⟩, hγs x, (hns x).1, (hns x).2,
          (hts x).symm⟩
    · rintro (x | x) (y | y) h
      · exact congrArg _ (hinj x y h)
      · exact (hxc x y h).elim
      · exact (hxc y x h.symm).elim
      · exact congrArg _ (hcc x y h)
    · intro i l z w h
      by_cases hl : l = j
      · rw [hl, Function.update_self] at h
        obtain ⟨v, hv, rfl⟩ : w ∈ Circle.exp '' Icc 0 (0 + 2 * π) := by
          rw [Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
          trivial
        rw [zero_add] at hv
        by_cases hv' : v ∈ Ioo u₀ u₁
        · obtain ⟨v', hv₁, rfl, i', z', h1⟩ := hfinger v hv' i z h
          obtain ⟨x, h2⟩ := hall i' m z' _ h1
          obtain ⟨h3, h4⟩ := hβ _ _ _ _ ((hx x).2.2.1.symm.trans (h2.trans h1))
          refine ⟨.inr ⟨x, h3⟩, (hγs ⟨x, h3⟩).trans (Eq.trans ?_ h.symm)⟩
          rw [hexp (hx x).2.1 hv₁ h4]
        · exact (hall i j z _ (h.trans (hout v hv hv'))).imp' .inl fun _ h => h
      · rw [Function.update_of_ne hl] at h
        exact (hall i l z w h).imp' .inl fun _ h => h
    · refine pairwise_withCopies (List.pairwise_map.2 (hlow i).1) fun x hxl' hxm => ?_
      obtain ⟨x, hxl, rfl⟩ := List.mem_map.1 hxl'
      have hxq : q x = m := ((hupp m).2 x).1 ((List.mem_map_of_injective Sum.inl_injective).1 hxm)
      rw [hcopy' x hxq]
      refine ⟨fun h => hodd ⟨x, hxq⟩ ?_, fun h => heven ⟨x, hxq⟩ ?_, fun y hyl' hyx => ?_⟩
      · simpa [Int.even_add_one] using h
      · simpa [Int.even_add_one] using h
      obtain ⟨y, hyl, rfl⟩ := List.mem_map.1 hyl'
      have hpy : p y = p x := (((hlow i).2 y).1 hyl).trans (((hlow i).2 x).1 hxl).symm
      refine ⟨hI ⟨x, hxq⟩ (.inl ⟨_, _, hpy ▸ (hx y).2.2.1⟩)
        (fun h => hyx (congrArg _ (hinj y x ?_))) fun h => hxc y ⟨x, hxq⟩ ?_, fun hym => ?_⟩
      · rw [hpy]; exact congrArg (fun τ => α (p x) (Circle.exp τ)) h
      · rw [hpy]; exact congrArg (fun τ => α (p x) (Circle.exp τ)) h
      have hyq : q y = m := ((hupp m).2 y).1 ((List.mem_map_of_injective Sum.inl_injective).1 hym)
      rw [hcopy' y hyq]
      refine hI ⟨x, hxq⟩ (.inr ⟨_, hpy ▸ hγs ⟨y, hyq⟩⟩) (fun h => hxc x ⟨y, hyq⟩ ?_) fun h =>
        hyx (congrArg _ (Subtype.ext_iff.1 (hcc ⟨y, hyq⟩ ⟨x, hxq⟩ ?_)))
      · show _ = α (p y) _
        rw [hpy]; exact congrArg (fun τ => α (p x) (Circle.exp τ)) h.symm
      · show α (p y) _ = _
        rw [hpy]; exact congrArg (fun τ => α (p x) (Circle.exp τ)) h
    · rw [mem_withCopies]
      constructor
      · rintro (hy | ⟨y, hy, hy', rfl⟩)
        · obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
          exact ((hlow i).2 x).1 h
        · obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
          rw [hcopy' x (((hupp m).2 x).1 ((List.mem_map_of_injective Sum.inl_injective).1 hy'))]
          exact ((hlow i).2 x).1 h
      · rcases x with x | x <;> intro h
        · exact .inl (List.mem_map_of_mem (((hlow i).2 x).2 h))
        · exact .inr ⟨.inl x, List.mem_map_of_mem (((hlow i).2 x).2 h),
            List.mem_map_of_mem (((hupp m).2 x).2 x.2), hcopy' x x.2⟩
    · by_cases hl : l = j
      · rw [hl, Function.update_self]
        refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_map.2
          (hd₁ ▸ (hupp j).1.filter _), List.pairwise_map.2 (List.pairwise_map.2
          ((hupp m).1.imp_of_mem fun {x y} hx hy hxy => ?_)), fun x hx y hy => ?_⟩,
          List.pairwise_map.2 (hd₂ ▸ (hupp j).1.filter _), fun x hx y hy => ?_⟩
        · rw [hcopy' x (((hupp m).2 x).1 hx), hcopy' y (((hupp m).2 y).1 hy)]
          exact hVV _ _ hxy
        · obtain ⟨x, h, rfl⟩ := List.mem_map.1 hx
          obtain ⟨y, rfl⟩ := (hmem y).1 hy
          exact ((hmem₁ x).1 h).2.trans_lt (hVu y).1
        · obtain ⟨y, h, rfl⟩ := List.mem_map.1 hy
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨x, h', rfl⟩ := List.mem_map.1 hx
            exact (((hmem₁ x).1 h').2.trans_lt h₀₁).trans_le ((hmem₂ y).1 h).2
          · obtain ⟨x, rfl⟩ := (hmem x).1 hx
            exact (hVu x).2.trans_le ((hmem₂ y).1 h).2
      · rw [Function.update_of_ne hl]
        exact List.pairwise_map.2 (hupp l).1
    · by_cases hl : l = j
      · rw [hl, Function.update_self, List.mem_append, List.mem_append, hmem]
        rcases x with x | x
        · simpa [hmem₁, hmem₂, ← and_or_left] using hd x
        · simp
      · rw [Function.update_of_ne hl]
        rcases x with x | x
        · simp [(hupp l).2]
        · simp [Ne.symm hl]
  have hmm : mu m = -k := by
    have h1 : (mu m : ℝ) = (-k : ℤ) := by
      push_cast
      linarith [hmu m]
    exact_mod_cast h1
  have h1 := hread.isReadingElement (P := P) (mu := Function.update mu j (mu j + mu m))
    (θu := Function.update θu j (θu j + k)) hel fun l => by
      by_cases hl : l = j
      · rw [hl, Function.update_self, Function.update_self, hmm]
        push_cast
        linarith [hmu j]
      · rw [Function.update_of_ne hl, Function.update_of_ne hl, hmu]
  convert h1 using 1
  have h2 := AdditionalLemmas.Hennings.contraction_map P (Sum.inl_injective (β := {x // q x = m}))
    (List.ofFn fun i => (el i, lower i)) (List.ofFn fun l => (mu l, upper l))
    (Sum.elim (fun x => n x + 1) 0) (Sum.elim t 0)
  rw [List.map_ofFn, List.map_ofFn] at h2
  refine h2.symm.trans ((AdditionalLemmas.Hennings.contraction_ofFn_slide_upper P
    (fun i => (el i, (lower i).map Sum.inl)) (fun l => (mu l, (upper l).map Sum.inl)) hmj
    (d₁ := d₁.map Sum.inl) (d₂ := d₂.map Sum.inl) ?_ copy (Sum.elim (fun x => n x + 1) 0)
    (Sum.elim t 0) (fun x => n' x + 1) t' a b ?_ ?_ ?_ ?_).symm.trans ?_)
  · exact (congrArg _ hj).trans List.map_append
  · rw [List.flatMap_def, List.map_ofFn]
    exact hread.nodup
  · intro x hxm
    obtain ⟨x, h, rfl⟩ := List.mem_map.1 hxm
    rw [hcopy' x (((hupp m).2 x).1 h)]
    exact ⟨add_right_comm _ _ _, rfl⟩
  · intro x hxd
    obtain ⟨x, h, rfl⟩ := List.mem_map.1 hxd
    simp only [n', t', Sum.elim_inl, if_pos h, hmm]
    constructor <;> ring
  · intro i x hxl hxd
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hxl
    have h : x ∉ d₂ := fun h => hxd (List.mem_map_of_mem h)
    simp only [n', t', Sum.elim_inl, if_neg h, true_and]
  · congr 1
    refine congrArg List.ofFn (funext fun l => ?_)
    by_cases hl : l = j
    · rw [hl, Function.update_self, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, Function.update_of_ne hl]

end FurtherProofs.KuperbergFramed
