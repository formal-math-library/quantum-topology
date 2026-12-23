/-
The order of the equations of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Building
import Mathlib.GroupTheory.Perm.Fin

/-!
# The order of the equations of a building

The linear problem of a building has the equations of the upper problem, then those of the lower
problems, then those at the punctures.  They may also be listed by the punctures of the upper
problem.  The permutation between the two lists keeps the order of the first two kinds of equations
and that of the last one, and so its sign is read off the pairs that it exchanges.

## Main results

* `KnotContact.sign_eq_prod_of_strictMono`: the sign of a permutation that keeps the order of the
  first places and that of the last ones.
* `KnotContact.DiscProblem.Gluing.exists_perm`: the permutation of the equations and its sign.
-/

open Set

noncomputable section

namespace KnotContact

/-- The sign of a permutation that keeps the order of the first `b` places and of the last `c`. -/
theorem sign_eq_prod_of_strictMono {b c N : ℕ} (h : b + c = N) {π : Equiv.Perm (Fin N)}
    (h₁ : StrictMono fun x => π (Fin.cast h (Fin.castAdd c x)))
    (h₂ : StrictMono fun y => π (Fin.cast h (Fin.natAdd b y))) :
    Equiv.Perm.sign π = ∏ x, ∏ y,
      if π (Fin.cast h (Fin.castAdd c x)) < π (Fin.cast h (Fin.natAdd b y)) then 1 else -1 := by
  subst h
  have key (i : Fin (b + c)) (f : Fin (b + c) → ℤˣ) :
      ∏ j ∈ Finset.Ioi i, f j = ∏ j, if i < j then f j else 1 := by
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have hl (x x' : Fin b) : (if Fin.castAdd c x < Fin.castAdd c x' then
      if π (Fin.castAdd c x) < π (Fin.castAdd c x') then 1 else -1 else 1 : ℤˣ) = 1 := by
    split_ifs with h h'
    · rfl
    · exact absurd (h₁ h) h'
    · rfl
  have hr (y y' : Fin c) : (if Fin.natAdd b y < Fin.natAdd b y' then
      if π (Fin.natAdd b y) < π (Fin.natAdd b y') then 1 else -1 else 1 : ℤˣ) = 1 := by
    split_ifs with h h'
    · rfl
    · exact absurd (h₂ ((Fin.natAdd_lt_natAdd_iff b).1 h)) h'
    · rfl
  have h0 (x : Fin b) (y : Fin c) : Fin.castAdd c x < Fin.natAdd b y :=
    Fin.lt_def.2 (x.2.trans_le (Nat.le_add_right b y))
  simp only [Equiv.Perm.sign_eq_prod_prod_Ioi, key, Fin.prod_univ_add, hl, hr, h0,
    (h0 _ _).not_gt, if_true, if_false, Finset.prod_const_one, one_mul, mul_one, Fin.cast_eq_self]

/-- The order of the places in a sequence of blocks. -/
theorem finSigmaFinEquiv_lt_iff {m : ℕ} (b : Fin m → ℕ) {x y : Σ i, Fin (b i)} :
    finSigmaFinEquiv x < finSigmaFinEquiv y ↔ toLex x < toLex y := by
  have h := (blockOrder 0 b).lt_iff_lt (x := toLex (.inr (toLex x))) (y := toLex (.inr (toLex y)))
  simpa [blockOrder_inr] using h

namespace DiscProblem.Gluing

variable {P : DiscProblem} {m : ℕ}

/-- The punctures of a lower problem come from the puncture where it hangs. -/
theorem source_index (G : Gluing P m) (i : Fin m) (l : Fin (G.lower i).arity) :
    G.source (G.index i l) = G.place i :=
  (G.range_index i).subset (mem_range_self l)

/-- The places of the equations at the punctures of a building. -/
private theorem exists_places (G : Gluing P m) (n' : Fin m → ℕ) (c : Fin G.arity → ℕ)
    {e : Fin P.arity → ℕ} (he : ∀ i, e (G.place i) = n' i + ∑ l, c (G.index i l))
    (he' : ∀ l, G.source l ∉ range G.place → e (G.source l) = c l) :
    ∃ g : (Σ l, Fin (c l)) → Σ j, Fin (e j),
      (∀ i l x, g ⟨G.index i l, x⟩ =
        ⟨G.place i, Fin.cast (he i).symm (Fin.natAdd _ (finSigmaFinEquiv ⟨l, x⟩))⟩) ∧
      (∀ l hl x, g ⟨l, x⟩ = ⟨G.source l, Fin.cast (he' l hl).symm x⟩) ∧
      (∀ y, (g y).1 = G.source y.1) ∧ ∀ x y, toLex x < toLex y → toLex (g x) < toLex (g y) := by
  have h (y : Σ l, Fin (c l)) : ∃ w : Σ j, Fin (e j),
      (∀ i l x, y = ⟨G.index i l, x⟩ → w =
        ⟨G.place i, Fin.cast (he i).symm (Fin.natAdd _ (finSigmaFinEquiv ⟨l, x⟩))⟩) ∧
      ∀ l hl x, y = ⟨l, x⟩ → w = ⟨G.source l, Fin.cast (he' l hl).symm x⟩ := by
    obtain ⟨l, x⟩ := y
    by_cases hl : G.source l ∈ range G.place
    · obtain ⟨i, hi⟩ := hl
      obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
      refine ⟨⟨G.place i, Fin.cast (he i).symm (Fin.natAdd _ (finSigmaFinEquiv ⟨l, x⟩))⟩,
        fun i' l' x' h => ?_, ?_⟩
      · obtain rfl : i = i' := G.place_strictMono.injective (by
          rw [← G.source_index i l, ← G.source_index i' l']
          exact congrArg (fun y => G.source y.1) h)
        obtain rfl : l = l' := (G.index_strictMono i).injective (congrArg Sigma.fst h)
        rw [sigma_mk_injective h]
      · rintro _ hl _ ⟨⟩
        exact absurd ⟨i, hi⟩ hl
    · refine ⟨⟨G.source l, Fin.cast (he' l hl).symm x⟩, ?_, ?_⟩
      · rintro i l _ ⟨⟩
        exact absurd ⟨i, (G.source_index i l).symm⟩ hl
      · rintro _ _ _ ⟨⟩
        rfl
  choose g hg hg' using h
  replace hg i l x := hg _ i l x rfl
  replace hg' l hl x := hg' _ l hl x rfl
  have hg₀ (l x) : (g ⟨l, x⟩).1 = G.source l := by
    by_cases h : G.source l ∈ range G.place
    · obtain ⟨i, hi⟩ := h
      obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
      exact (congrArg Sigma.fst (hg i l x)).trans hi
    · exact congrArg Sigma.fst (hg' l h x)
  refine ⟨g, hg, hg', fun y => hg₀ y.1 y.2, fun ⟨l, x⟩ ⟨l', x'⟩ h => ?_⟩
  have hle : l ≤ l' := by
    cases h with
    | left _ _ h => exact h.le
    | right _ _ h => exact le_rfl
  obtain hs | hs := (G.source_monotone hle).lt_or_eq
  · exact Sigma.Lex.lt_def.2 (.inl ((hg₀ l x).trans_lt (hs.trans_eq (hg₀ l' x').symm)))
  by_cases hl : G.source l ∈ range G.place
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨l, rfl⟩ := (G.range_index i).superset hi.symm
    obtain ⟨l', rfl⟩ := (G.range_index i).superset (hi.trans hs).symm
    rw [hg, hg]
    refine Sigma.Lex.right _ _ (Fin.lt_def.2 (Nat.add_lt_add_left
      ((finSigmaFinEquiv_lt_iff _).2 ?_) _))
    obtain hl | rfl := ((G.index_strictMono i).le_iff_le.1 hle).lt_or_eq
    · exact Sigma.Lex.left _ _ hl
    cases h with
    | left _ _ h => exact absurd h (lt_irrefl _)
    | right _ _ h => exact Sigma.Lex.right _ _ h
  · obtain rfl : l = l' := (G.existsUnique _ hl).unique rfl hs.symm
    rw [hg' l hl, hg' l hl]
    cases h with
    | left _ _ h => exact absurd h (lt_irrefl _)
    | right _ _ h => exact Sigma.Lex.right _ _ h

/-- **The order of the equations of a building.**  The blocks of the lower problems and of the
operators at the punctures may be sorted by the punctures of the upper problem. -/
theorem exists_perm (G : Gluing P m) (n : ℕ) (n' : Fin m → ℕ) (c : Fin G.arity → ℕ)
    {e : Fin P.arity → ℕ} (he : ∀ i, e (G.place i) = n' i + ∑ l, c (G.index i l))
    (he' : ∀ l, G.source l ∉ range G.place → e (G.source l) = c l) :
    ∃ (h : n + ∑ i, n' i + ∑ l, c l = n + ∑ j, e j) (π : Equiv.Perm (Fin (n + ∑ j, e j))),
      Equiv.Perm.sign π = ∏ i, (-1) ^ (n' i * ∑ l with G.source l < G.place i, c l) ∧
      (∀ j, π (Fin.cast h (Fin.castAdd _ (Fin.castAdd _ j))) = Fin.castAdd _ j) ∧
      (∀ i x, π (Fin.cast h (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv ⟨i, x⟩)))) =
        Fin.natAdd n (finSigmaFinEquiv ⟨G.place i, Fin.cast (he i).symm (Fin.castAdd _ x)⟩)) ∧
      (∀ i l x, π (Fin.cast h (Fin.natAdd _ (finSigmaFinEquiv ⟨G.index i l, x⟩))) =
        Fin.natAdd n (finSigmaFinEquiv
          ⟨G.place i, Fin.cast (he i).symm (Fin.natAdd _ (finSigmaFinEquiv ⟨l, x⟩))⟩)) ∧
      ∀ l (hl : G.source l ∉ range G.place) x,
        π (Fin.cast h (Fin.natAdd _ (finSigmaFinEquiv ⟨l, x⟩))) =
          Fin.natAdd n (finSigmaFinEquiv ⟨G.source l, Fin.cast (he' l hl).symm x⟩) := by
  obtain ⟨g, hg, hg', hg₀, hg₁⟩ := G.exists_places n' c he he'
  let f : (Σ i, Fin (n' i)) → Σ j, Fin (e j) := fun x =>
    ⟨G.place x.1, Fin.cast (he x.1).symm (Fin.castAdd _ x.2)⟩
  let F : Fin (n + ∑ i, n' i + ∑ l, c l) → Fin (n + ∑ j, e j) := Fin.append
    (Fin.append (fun j => Fin.castAdd _ j)
      fun x => Fin.natAdd n (finSigmaFinEquiv (f (finSigmaFinEquiv.symm x))))
    fun y => Fin.natAdd n (finSigmaFinEquiv (g (finSigmaFinEquiv.symm y)))
  have hF₀ (j : Fin n) : F (Fin.castAdd _ (Fin.castAdd _ j)) = Fin.castAdd _ j := by
    simp only [F, Fin.append_left]
  have hF₁ (x) : F (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv x))) =
      Fin.natAdd n (finSigmaFinEquiv (f x)) := by
    simp only [F, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
  have hF₂ (y) : F (Fin.natAdd _ (finSigmaFinEquiv y)) = Fin.natAdd n (finSigmaFinEquiv (g y)) := by
    simp only [F, Fin.append_right, Equiv.symm_apply_apply]
  -- the order of the places
  have h₁ : StrictMono fun x => F (Fin.castAdd _ x) := fun x y h => by
    induction x using Fin.addCases with
    | left x =>
      induction y using Fin.addCases with
      | left y =>
        simp only [hF₀]
        exact Fin.lt_def.2 (Fin.lt_def.1 h)
      | right y =>
        obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective y
        simp only [hF₀, hF₁]
        exact Fin.lt_def.2 (x.2.trans_le (Nat.le_add_right _ _))
    | right x =>
      induction y using Fin.addCases with
      | left y => exact absurd (Fin.lt_def.1 h) (not_lt.2 (y.2.le.trans (Nat.le_add_right _ _)))
      | right y =>
        obtain ⟨⟨i, x⟩, rfl⟩ := finSigmaFinEquiv.surjective x
        obtain ⟨⟨i', y⟩, rfl⟩ := finSigmaFinEquiv.surjective y
        simp only [hF₁]
        refine (Fin.natAdd_lt_natAdd_iff n).2 ((finSigmaFinEquiv_lt_iff _).2 ?_)
        replace h := (finSigmaFinEquiv_lt_iff _).1 ((Fin.natAdd_lt_natAdd_iff n).1 h)
        cases h with
        | left _ _ h => exact Sigma.Lex.left _ _ (G.place_strictMono h)
        | right _ _ h => exact Sigma.Lex.right _ _ h
  have h₂ : StrictMono fun y => F (Fin.natAdd _ y) := fun x y h => by
    obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [hF₂]
    exact (Fin.natAdd_lt_natAdd_iff n).2 ((finSigmaFinEquiv_lt_iff _).2 (hg₁ _ _
      ((finSigmaFinEquiv_lt_iff _).1 h)))
  have hlt₀ (j : Fin n) (y) : F (Fin.castAdd _ (Fin.castAdd _ j)) < F (Fin.natAdd _ y) := by
    obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective y
    rw [hF₀, hF₂]
    exact Fin.lt_def.2 (j.2.trans_le (Nat.le_add_right _ _))
  have hgf (x y) (h : G.source y.1 < G.place x.1) : F (Fin.natAdd _ (finSigmaFinEquiv y)) <
      F (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv x))) := by
    rw [hF₁, hF₂, Fin.natAdd_lt_natAdd_iff, finSigmaFinEquiv_lt_iff]
    exact Sigma.Lex.lt_def.2 (.inl ((hg₀ y).trans_lt h))
  have hlt (x y) : F (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv x))) <
      F (Fin.natAdd _ (finSigmaFinEquiv y)) ↔ ¬ G.source y.1 < G.place x.1 := by
    refine ⟨fun h h' => h.not_gt (hgf x y h'), fun h => ?_⟩
    rw [hF₁, hF₂, Fin.natAdd_lt_natAdd_iff, finSigmaFinEquiv_lt_iff]
    obtain ⟨i, x⟩ := x
    obtain ⟨l, y⟩ := y
    obtain h | h := (not_lt.1 h).lt_or_eq
    · exact Sigma.Lex.lt_def.2 (.inl (h.trans_eq (hg₀ ⟨l, y⟩).symm))
    obtain ⟨l, rfl⟩ := (G.range_index i).superset h.symm
    rw [hg]
    exact Sigma.Lex.right _ _ (Fin.lt_def.2 (x.2.trans_le (Nat.le_add_right _ _)))
  -- the map is a bijection
  have hF : Function.Bijective F := by
    refine ⟨Fin.append_injective_iff.2 ⟨by simpa only [F, Fin.append_left] using h₁.injective,
      by simpa only [F, Fin.append_right] using h₂.injective, fun x y => ?_⟩, fun z => ?_⟩
    · suffices h : F (Fin.castAdd _ x) ≠ F (Fin.natAdd _ y) by
        simpa only [F, Fin.append_left, Fin.append_right] using h
      induction x using Fin.addCases with
      | left x => exact (hlt₀ x y).ne
      | right x =>
        obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective x
        obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective y
        by_cases h : G.source y.1 < G.place x.1
        exacts [(hgf x y h).ne', ((hlt x y).2 h).ne]
    · induction z using Fin.addCases with
      | left z => exact ⟨_, hF₀ z⟩
      | right z =>
        obtain ⟨⟨j, z⟩, rfl⟩ := finSigmaFinEquiv.surjective z
        by_cases h : j ∈ range G.place
        · obtain ⟨i, rfl⟩ := h
          obtain ⟨z, rfl⟩ : ∃ w, z = Fin.cast (he i).symm w := ⟨Fin.cast (he i) z, rfl⟩
          induction z using Fin.addCases with
          | left z => exact ⟨_, hF₁ ⟨i, z⟩⟩
          | right z =>
            obtain ⟨⟨l, z⟩, rfl⟩ := finSigmaFinEquiv.surjective z
            exact ⟨_, (hF₂ ⟨G.index i l, z⟩).trans (by rw [hg])⟩
        · obtain ⟨l, rfl, -⟩ := G.existsUnique j h
          obtain ⟨z, rfl⟩ : ∃ w, z = Fin.cast (he' l h).symm w := ⟨Fin.cast (he' l h) z, rfl⟩
          exact ⟨_, (hF₂ ⟨l, z⟩).trans (by rw [hg' l h])⟩
  -- the permutation and its sign
  have h : n + ∑ i, n' i + ∑ l, c l = n + ∑ j, e j := Fin.equiv_iff_eq.1 ⟨.ofBijective F hF⟩
  let π : Equiv.Perm (Fin (n + ∑ j, e j)) := (finCongr h).symm.trans (.ofBijective F hF)
  have hπ (x) : π (Fin.cast h x) = F x := rfl
  refine ⟨h, π, ?_, hF₀, fun i x => hF₁ _, fun i l x => ?_, fun l hl x => ?_⟩
  · rw [sign_eq_prod_of_strictMono h h₁ h₂]
    simp only [hπ, Fin.prod_univ_add, hlt₀, if_true, Finset.prod_const_one, one_mul]
    rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    have key (x : Fin (n' i)) :
        (∏ y, if F (Fin.castAdd _ (Fin.natAdd n (finSigmaFinEquiv ⟨i, x⟩))) < F (Fin.natAdd _ y)
          then (1 : ℤˣ) else -1) = (-1) ^ ∑ l with G.source l < G.place i, c l := by
      rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma, ← Finset.prod_pow_eq_pow_sum,
        Finset.prod_filter]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp only [hlt, ite_not, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> simp
    simp only [key, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  · rw [hπ, hF₂, hg]
  · rw [hπ, hF₂, hg' l hl]

end DiscProblem.Gluing

end KnotContact

end
