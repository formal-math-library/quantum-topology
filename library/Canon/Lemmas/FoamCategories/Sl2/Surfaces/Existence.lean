/-
Every diagram of elementary sl2 foams can be drawn.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Drawing
import Mathlib.Data.List.ReduceOption

/-!
# Drawing foams

Between two webs that show ladders in equally many rows, every composite of elementary foams has a
surface, if there are two rows more than rungs at every height. The rungs are first moved to where
the next elementary foam needs them. The membranes of an elementary foam change the height only in
the columns of its rungs, where the labels of the uprights change.

* `FoamCat.Sl2.labelSum`: the height at an upright.
* `FoamCat.Sl2.Shows.change`: a change of the labels between two rows.
* `FoamCat.Sl2.CanDraw`: the diagrams that can be drawn.
* `FoamCat.Sl2.exists_draws`: all of them can, given enough rows.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ}

/-- The sum of the labels of the uprights on the left. -/
def labelSum (ℓ : Labels m) (i : ℕ) : ℤ := ∑ s : Fin m with s.1 < i, ((ℓ s : ℕ) : ℤ)

/-- The sum grows by the label of an upright. -/
theorem labelSum_succ (ℓ : Labels m) (i : Fin m) :
    labelSum ℓ (i + 1) = labelSum ℓ i + ((ℓ i : ℕ) : ℤ) := by
  have h : (Finset.univ.filter fun s : Fin m => s.1 < i + 1) =
      insert i (Finset.univ.filter fun s : Fin m => s.1 < i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [labelSum, h, Finset.sum_insert (by simp), add_comm, labelSum]

/-- A rung changes the sum of the labels on the left only between its uprights. -/
theorem labelSum_act {r : Rung m} {ℓ ℓ' : Labels m} (h : r.act (some ℓ) = some ℓ') (i : ℕ) :
    labelSum ℓ' i = labelSum ℓ i +
      if i = (r.step.2 : ℕ) + 1 then (r.step.1 : ℤ) * r.label else 0 := by
  unfold Rung.act at h
  simp only at h
  split_ifs at h with hr
  obtain rfl := Option.some_injective _ h
  have hne := r.step.source_ne_target
  have key : ∀ x : Fin m, (((Function.update (Function.update ℓ r.step.source
      ⟨ℓ r.step.source - r.label, by omega⟩) r.step.target
        ⟨ℓ r.step.target + r.label, by omega⟩ x : Fin 3) : ℕ) : ℤ) =
      (ℓ x : ℕ) + ((if x = r.step.target then (r.label : ℤ) else 0) -
        if x = r.step.source then (r.label : ℤ) else 0) := fun x => by
    by_cases h₁ : x = r.step.target
    · subst h₁
      simp [hne.symm]
    · by_cases h₂ : x = r.step.source
      · subst h₂
        simp [h₁]
        omega
      · simp [h₁, h₂]
  unfold labelSum
  rw [Finset.sum_congr rfl fun x _ => key x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_right_inj]
  rcases Int.units_eq_one_or r.step.1 with h | h <;>
    simp only [Step.source, Step.target, Step.left, Step.right, h, if_true,
      show (-1 : ℤˣ) ≠ 1 by decide, if_false, Units.val_one, Units.val_neg] <;>
    split_ifs <;> omega

/-- The labels between two rows, from those below. -/
theorem wordAct_drop (ℓ : Labels m) (w v : Rows m) {j : ℕ} (hj : j ≤ w.length) :
    wordAct Rung.act ((w ++ v).drop j).reduceOption (some ℓ) =
      wordAct Rung.act (w.drop j).reduceOption (wordAct Rung.act v.reduceOption (some ℓ)) := by
  rw [List.drop_append_of_le_length hj, List.reduceOption_append, wordAct_append]

/-- A web that shows some rows shows others with the labels between two rows changed, if its heights
change there accordingly. -/
theorem Shows.change {ℓ ℓ' ℓx ℓy : Labels m} {w w' : Rows m} {x₁ x₂ y₁ y₂ : Option (Rung m)}
    {H H' : ℤ × ℤ →₀ ℤ} (h : Shows ℓ (w ++ [x₁, x₂] ++ w') H)
    (hw' : wordAct Rung.act w'.reduceOption (some ℓ) = some ℓ')
    (hx : wordAct Rung.act [x₂].reduceOption (some ℓ') = some ℓx)
    (hy : wordAct Rung.act [y₂].reduceOption (some ℓ') = some ℓy)
    (hxy : wordAct Rung.act [x₁].reduceOption (some ℓx) =
      wordAct Rung.act [y₁].reduceOption (some ℓy))
    (h₀ : ∀ i j, j ≠ (w.length : ℤ) + 1 → H' (i, j) = H (i, j))
    (h₁ : ∀ i ≤ m, H' (i, (w.length : ℤ) + 1) =
      H (i, (w.length : ℤ) + 1) + (labelSum ℓy i - labelSum ℓx i)) :
    Shows ℓ (w ++ [y₁, y₂] ++ w') H' := by
  intro j hj
  have hH : H' (0, 0) = H (0, 0) := h₀ 0 0 (by omega)
  have hx' : wordAct Rung.act ([x₁, x₂] ++ w').reduceOption (some ℓ) =
      wordAct Rung.act ([y₁, y₂] ++ w').reduceOption (some ℓ) := by
    rw [List.reduceOption_append, wordAct_append, hw', List.reduceOption_append, wordAct_append,
      hw', show [x₁, x₂] = [x₁] ++ [x₂] from rfl, show [y₁, y₂] = [y₁] ++ [y₂] from rfl,
      List.reduceOption_append, wordAct_append, hx, List.reduceOption_append, wordAct_append, hy,
      hxy]
  obtain ⟨ℓj, h₂, h₃⟩ := h j (by simpa using hj)
  rcases lt_trichotomy j (w.length + 1) with hlt | rfl | hgt
  · refine ⟨ℓj, ?_, fun i hi => ?_⟩
    · rw [List.append_assoc, wordAct_drop _ _ _ (by omega), ← hx', ← wordAct_drop _ _ _ (by omega),
        ← List.append_assoc]
      exact h₂
    · rw [h₀ _ _ (by omega), hH]
      exact h₃ i hi
  · have drop : ∀ z₁ z₂ : Option (Rung m), wordAct Rung.act
        ((w ++ [z₁, z₂] ++ w').drop (w.length + 1)).reduceOption (some ℓ) =
          wordAct Rung.act [z₂].reduceOption (some ℓ') := fun z₁ z₂ => by
      rw [show w ++ [z₁, z₂] ++ w' = (w ++ [z₁]) ++ ([z₂] ++ w') by simp,
        List.drop_left' (by simp), List.reduceOption_append, wordAct_append, hw']
    rw [drop, hx] at h₂
    obtain rfl := Option.some_injective _ h₂
    refine ⟨ℓy, (drop _ _).trans hy, fun i hi => ?_⟩
    have h₄ := h₃ i hi
    push_cast at h₄ ⊢
    rw [h₁ i hi, hH, h₄]
    unfold labelSum
    ring
  · refine ⟨ℓj, ?_, fun i hi => ?_⟩
    · have drop : ∀ z₁ z₂ : Option (Rung m), (w ++ [z₁, z₂] ++ w').drop j =
          w'.drop (j - (w.length + 2)) := fun z₁ z₂ => by
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega)]
        simp
      rw [drop] at h₂ ⊢
      exact h₂
    · rw [h₀ _ _ (by omega), hH]
      exact h₃ i hi

/-- A brick can be given any other height. -/
theorem exists_membrane (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {δ : ℤ} (hδ : δ ≠ 0) :
    ∃ S : FoamBetween (web H) (web (H + single p δ)), IsMembrane S := by
  obtain ⟨k, rfl | rfl⟩ := δ.eq_nat_or_neg
  · exact ⟨_, .raise H p (by omega)⟩
  · exact ⟨_, .lower H p (by omega)⟩

/-- Two webs agree outside the ladder with `L` rows. -/
def AgreeOutside (m L : ℕ) (H H' : ℤ × ℤ →₀ ℤ) : Prop :=
  ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < L) → H' (i, j) = H (i, j)

/-- The brick between two rows in the column of a step lies in the ladder. -/
theorem agreeOutside_single {L : ℕ} (H : ℤ × ℤ →₀ ℤ) (a : Step m) {k : ℕ} (hk : k + 1 < L) (δ : ℤ) :
    AgreeOutside m L H (H + single (((a.2 : ℕ) : ℤ) + 1, (k : ℤ) + 1) δ) := by
  intro i j hij
  have := a.2.2
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
  rintro ⟨⟩
  omega

/-- If the labels between two rows change at one step, the change is drawn by one membrane. -/
theorem Shows.exists_membrane {ℓ ℓ' ℓx ℓy : Labels m} {w w' : Rows m}
    {x₁ x₂ y₁ y₂ : Option (Rung m)} {H : ℤ × ℤ →₀ ℤ} (h : Shows ℓ (w ++ [x₁, x₂] ++ w') H)
    (hw' : wordAct Rung.act w'.reduceOption (some ℓ) = some ℓ')
    (hx : wordAct Rung.act [x₂].reduceOption (some ℓ') = some ℓx)
    (hy : wordAct Rung.act [y₂].reduceOption (some ℓ') = some ℓy)
    (hxy : wordAct Rung.act [x₁].reduceOption (some ℓx) =
      wordAct Rung.act [y₁].reduceOption (some ℓy)) (r : Rung m)
    (hr : r.act (some ℓx) = some ℓy ∨ r.act (some ℓy) = some ℓx) :
    ∃ (H' : ℤ × ℤ →₀ ℤ) (S : FoamBetween (web H) (web H')), IsMembrane S ∧
      Shows ℓ (w ++ [y₁, y₂] ++ w') H' ∧
        AgreeOutside m (w ++ [x₁, x₂] ++ w').length H H' := by
  obtain ⟨δ, hδ, hsum⟩ : ∃ δ : ℤ, δ ≠ 0 ∧ ∀ i, labelSum ℓy i - labelSum ℓx i =
      if i = (r.step.2 : ℕ) + 1 then δ else 0 := by
    have hne : (r.step.1 : ℤ) * r.label ≠ 0 :=
      mul_ne_zero r.step.1.ne_zero (by cases r <;> simp [Rung.label])
    rcases hr with hr | hr
    · exact ⟨_, hne, fun i => by rw [labelSum_act hr i]; ring⟩
    · exact ⟨_, neg_ne_zero.2 hne, fun i => by rw [labelSum_act hr i]; split_ifs <;> ring⟩
  obtain ⟨S, hS⟩ := FoamCat.Sl2.exists_membrane H
    (((r.step.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) hδ
  refine ⟨_, S, hS, h.change hw' hx hy hxy (fun i j hj => ?_) (fun i hi => ?_),
    agreeOutside_single H r.step (by simp) δ⟩
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne, add_zero]
    rintro ⟨⟩
    exact hj rfl
  · rw [Finsupp.add_apply, hsum, Finsupp.single_apply]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [Prod.mk.injEq]
    omega

/-- The labels under a row of a drawn ladder. -/
theorem Shows.exists_labels {ℓ : Labels m} {w v : Rows m} {H : ℤ × ℤ →₀ ℤ}
    (h : Shows ℓ (w ++ v) H) : ∃ ℓ', wordAct Rung.act v.reduceOption (some ℓ) = some ℓ' := by
  obtain ⟨ℓ', h', -⟩ := h w.length (by simp)
  rw [List.drop_left] at h'
  exact ⟨ℓ', h'⟩

variable {ℓ : Labels m} {H₀ : ℤ × ℤ →₀ ℤ} {u : Rows m}

/-- A composite ends in a web that shows its rows. -/
theorem Draws.shows {v d n} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} (h : Draws ℓ u v d n T) :
    Shows ℓ v H := by
  induction h with
  | refl h => exact h
  | up _ _ _ h' _ => exact h'
  | down _ _ _ h' _ => exact h'
  | move _ _ _ _ _ h' _ => exact h'
  | exchange _ _ _ _ _ _ _ h' _ => exact h'
  | dot _ _ _ _ _ _ ih => exact ih
  | rungDot _ _ _ _ _ _ ih => exact ih
  | param _ _ _ _ ih => exact ih

/-- The diagram `d` can be drawn from the web of `H₀` to one that shows the rows `v`, without a
change outside the ladder. -/
def CanDraw (ℓ : Labels m) (H₀ : ℤ × ℤ →₀ ℤ) (u v : Rows m) (d : List (Layer (Rung m) (Gen m))) :
    Prop :=
  ∃ (H : ℤ × ℤ →₀ ℤ) (T : Continuation H₀ H) (n : SymPoly 2 ℤ),
    AgreeOutside m v.length H₀ H ∧ Draws ℓ u v d n T

/-- A rung moves up or down. -/
theorem CanDraw.swap {w w' : Rows m} {r : Rung m} {d} :
    CanDraw ℓ H₀ u (w ++ [none, some r] ++ w') d ↔
      CanDraw ℓ H₀ u (w ++ [some r, none] ++ w') d := by
  constructor
  · rintro ⟨H, T, n, hH, hT⟩
    have hs := hT.shows
    obtain ⟨ℓ', hw'⟩ := hs.exists_labels
    obtain ⟨ℓx, hx⟩ := Shows.exists_labels (w := w ++ [none]) (v := [some r] ++ w')
      (by simpa using hs)
    rw [List.reduceOption_append, wordAct_append, hw'] at hx
    obtain ⟨H', S, hS, hs', ha⟩ := hs.exists_membrane (y₁ := some r) (y₂ := none) hw' hx rfl
      hx.symm r (Or.inr hx)
    exact ⟨H', _, n, fun i j hij => (ha i j (by simpa using hij)).trans
      (hH i j (by simpa using hij)), .up r hT hS hs'⟩
  · rintro ⟨H, T, n, hH, hT⟩
    have hs := hT.shows
    obtain ⟨ℓ', hw'⟩ := hs.exists_labels
    obtain ⟨ℓx, hx⟩ := Shows.exists_labels (w := w) (v := [some r, none] ++ w')
      (by simpa using hs)
    rw [List.reduceOption_append, wordAct_append, hw'] at hx
    obtain ⟨H', S, hS, hs', ha⟩ := hs.exists_membrane (y₁ := none) (y₂ := some r) hw' rfl hx
      hx r (Or.inl hx)
    exact ⟨H', _, n, fun i j hij => (ha i j (by simpa using hij)).trans
      (hH i j (by simpa using hij)), .down r hT hS hs'⟩

/-- A rung moves past empty rows. -/
theorem CanDraw.swap_replicate {d} {r : Rung m} (k : ℕ) (w w' : Rows m) :
    CanDraw ℓ H₀ u (w ++ some r :: (List.replicate k none ++ w')) d ↔
      CanDraw ℓ H₀ u (w ++ (List.replicate k none ++ some r :: w')) d := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have h₁ := CanDraw.swap (ℓ := ℓ) (H₀ := H₀) (u := u) (d := d) (w := w) (r := r)
      (w' := List.replicate k none ++ w')
    have h₂ := ih (w ++ [none])
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ] at h₁ h₂ ⊢
    exact h₁.symm.trans h₂

/-- All rungs can be moved to the bottom. -/
theorem CanDraw.normal {d} (w v : Rows m) : CanDraw ℓ H₀ u (w ++ v) d ↔
    CanDraw ℓ H₀ u (w ++ (List.replicate (v.length - v.reduceOption.length) none ++
      v.reduceOption.map some)) d := by
  induction v generalizing w with
  | nil => simp
  | cons x v ih =>
    have hle := v.reduceOption_length_le
    cases x with
    | none =>
      have := ih (w ++ [none])
      rw [List.reduceOption_cons_of_none, List.length_cons, Nat.succ_sub hle,
        List.replicate_succ]
      simpa using this
    | some r =>
      have := ih (w ++ [some r])
      rw [List.reduceOption_cons_of_some, List.length_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.map_cons, ← CanDraw.swap_replicate]
      simpa using this

/-- The rungs can be drawn in any rows. -/
theorem CanDraw.of_reduceOption_eq {v v' : Rows m} {d} (hl : v.length = v'.length)
    (hr : v.reduceOption = v'.reduceOption) (h : CanDraw ℓ H₀ u v d) : CanDraw ℓ H₀ u v' d := by
  have h₁ := (CanDraw.normal (ℓ := ℓ) (H₀ := H₀) (u := u) (d := d) [] v).1 h
  rw [hl, hr] at h₁
  exact (CanDraw.normal [] v').2 h₁

/-- A rung acts only on labels. -/
theorem exists_of_isSome_act {r : Rung m} {x : Option (Labels m)} (h : (r.act x).isSome) :
    ∃ ℓ', x = some ℓ' := by
  cases x with
  | none => simp at h
  | some ℓ' => exact ⟨ℓ', rfl⟩

/-- An elementary foam on two rows is drawn by one membrane. -/
theorem CanDraw.move {w w' p q : Rows m} {d} (g : Gen m) (hg : IsTwoRow g.1.2.2.2 p q)
    (hreg : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    (h : CanDraw ℓ H₀ u (w ++ p ++ w') d) :
    CanDraw ℓ H₀ u (w ++ q ++ w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) := by
  obtain ⟨H, T, n, hH, hT⟩ := h
  have hs := hT.shows
  obtain ⟨⟨ℓ', lo, hi, P⟩, hP⟩ := g
  obtain ⟨hs₁, hs₂, -⟩ := id hP
  simp only at hg
  obtain ⟨x₁, x₂, y₁, y₂, ℓx, ℓy, r, rfl, rfl, hx, hy, hxy, hr⟩ :
      ∃ (x₁ x₂ y₁ y₂ : Option (Rung m)) (ℓx ℓy : Labels m) (r : Rung m),
        p = [x₁, x₂] ∧ q = [y₁, y₂] ∧
        wordAct Rung.act [x₂].reduceOption (some ℓ') = some ℓx ∧
        wordAct Rung.act [y₂].reduceOption (some ℓ') = some ℓy ∧
        wordAct Rung.act [x₁].reduceOption (some ℓx) =
          wordAct Rung.act [y₁].reduceOption (some ℓy) ∧
        (r.act (some ℓx) = some ℓy ∨ r.act (some ℓy) = some ℓx) := by
    cases hg with
    | create a =>
      rw [hs₂] at hs₁
      obtain ⟨ℓy, hy⟩ := exists_of_isSome_act hs₁
      exact ⟨_, _, _, _, ℓ', ℓy, _, rfl, rfl, rfl, hy, by
        rw [← hy]; exact hs₂, Or.inl hy⟩
    | annihilate a =>
      obtain ⟨ℓx, hx⟩ := exists_of_isSome_act hs₁
      exact ⟨_, _, _, _, ℓx, ℓ', _, rfl, rfl, hx, rfl, by
        rw [← hx]; exact hs₂, Or.inr hx⟩
    | split a =>
      rw [hs₂] at hs₁
      obtain ⟨ℓy, hy⟩ := exists_of_isSome_act hs₁
      exact ⟨_, _, _, _, ℓ', ℓy, _, rfl, rfl, rfl, hy, by
        rw [← hy]; exact hs₂, Or.inl hy⟩
    | merge a =>
      obtain ⟨ℓx, hx⟩ := exists_of_isSome_act hs₁
      exact ⟨_, _, _, _, ℓx, ℓ', _, rfl, rfl, hx, rfl, by
        rw [← hx]; exact hs₂, Or.inr hx⟩
  obtain ⟨H', S, hS, hs', ha⟩ := hs.exists_membrane hreg.symm hx hy hxy r hr
  exact ⟨H', _, _, fun i j hij => (ha i j (by simpa using hij)).trans
    (hH i j (by simpa using hij)), .move _ hg hreg hT hS hs'⟩

/-- An exchange is drawn by two membranes. -/
theorem CanDraw.exchange {w w' : Rows m} {a b : Step m} {d} (g : Gen m)
    (hg : g.1.2 = ⟨_, _, .exchange a b⟩) (hreg : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    (h : CanDraw ℓ H₀ u (w ++ [some (.single a), some (.single b)] ++ w') d) :
    CanDraw ℓ H₀ u (w ++ [some (.single b), some (.single a)] ++ w')
      (d ++ [(w.reduceOption, g, w'.reduceOption)]) := by
  obtain ⟨H, T, n, hH, hT⟩ := h
  have hs := hT.shows
  obtain ⟨⟨ℓ', P⟩, hP⟩ := g
  simp only at hg
  subst hg
  obtain ⟨hs₁, hs₂, -⟩ := id hP
  obtain ⟨ℓx, hx⟩ := exists_of_isSome_act hs₁
  rw [hs₂] at hs₁
  obtain ⟨ℓy, hy⟩ := exists_of_isSome_act hs₁
  change (Rung.single b).act (some ℓ') = some ℓx at hx
  change (Rung.single a).act (some ℓ') = some ℓy at hy
  have hne : ∀ c : Step m, (c.1 : ℤ) ≠ 0 := fun c => c.1.ne_zero
  obtain ⟨S, hS⟩ := FoamCat.Sl2.exists_membrane H
    (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (neg_ne_zero.2 (hne b))
  obtain ⟨S', hS'⟩ := FoamCat.Sl2.exists_membrane
    (H + single (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (-(b.1 : ℤ)))
    (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (hne a)
  refine ⟨_, _, n, fun i j hij => ?_, .exchange _ rfl hreg hT hS hS' ?_ ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hij hH
    rw [agreeOutside_single _ a (L := w.length + (0 + 1 + 1) + w'.length) (by omega) _ i j hij,
      agreeOutside_single _ b (L := w.length + (0 + 1 + 1) + w'.length) (by omega) _ i j hij]
    exact hH i j hij
  · intro i hi
    obtain ⟨ℓ₁, h₁, e₁⟩ := hs (w.length + 1) (by simp)
    obtain ⟨ℓ₂, h₂, e₂⟩ := hs (w.length + 2) (by simp)
    rw [show w ++ [some (Rung.single a), some (Rung.single b)] ++ w' =
      (w ++ [some (Rung.single a)]) ++ ([some (Rung.single b)] ++ w') by simp,
      List.drop_left' (by simp), List.reduceOption_append, wordAct_append, ← hreg] at h₁
    rw [List.drop_left' (by simp), ← hreg] at h₂
    obtain rfl := Option.some_injective _ h₂
    obtain rfl := Option.some_injective _ (hx.symm.trans h₁)
    have e := labelSum_act hx i
    have e₁ := e₁ i hi
    have e₂ := e₂ i hi
    simp only [Rung.step, Rung.label, labelSum] at e
    push_cast at e e₁ e₂
    rw [Finsupp.add_apply, Finsupp.add_apply, e₁, e₂, Finsupp.single_apply, Finsupp.single_apply,
      e]
    simp only [Prod.mk.injEq, and_true]
    split_ifs <;> omega
  · refine hs.change hreg.symm hx hy ?_ (fun i j hj => ?_) fun i hi => ?_
    · rw [← hx, ← hy]
      exact hs₂
    · have : ∀ (c : ℤ) (δ : ℤ), single (c, (w.length : ℤ) + 1) δ (i, j) = 0 := fun c δ =>
        Finsupp.single_eq_of_ne (by rintro ⟨⟩; exact hj rfl)
      rw [Finsupp.add_apply, Finsupp.add_apply, this, this, add_zero, add_zero]
    · have : ∀ (c : Step m) (δ : ℤ), single (((c.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) δ
          ((i : ℤ), (w.length : ℤ) + 1) = if i = (c.2 : ℕ) + 1 then δ else 0 := fun c δ => by
        rw [Finsupp.single_apply]
        refine if_congr ?_ rfl rfl
        rw [Prod.mk.injEq]
        omega
      have e₁ : labelSum ℓx i = labelSum ℓ' i + if i = (b.2 : ℕ) + 1 then (b.1 : ℤ) else 0 := by
        simpa [Rung.step, Rung.label] using labelSum_act hx i
      have e₂ : labelSum ℓy i = labelSum ℓ' i + if i = (a.2 : ℕ) + 1 then (a.1 : ℤ) else 0 := by
        simpa [Rung.step, Rung.label] using labelSum_act hy i
      rw [Finsupp.add_apply, Finsupp.add_apply, this, this, e₁, e₂]
      split_ifs <;> ring

/-- A dot on an upright is drawn on its segment. -/
theorem CanDraw.dot {w w' : Rows m} {j : Fin m} {d} (g : Gen m) (hg : g.1.2 = ⟨_, _, .dot j⟩)
    (hreg : g.reg = wordAct Rung.act w'.reduceOption (some ℓ)) (h : CanDraw ℓ H₀ u (w ++ w') d) :
    CanDraw ℓ H₀ u (w ++ w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) := by
  obtain ⟨H, T, n, hH, hT⟩ := h
  obtain ⟨⟨ℓ', P⟩, hP⟩ := g
  simp only at hg
  subst hg
  obtain ⟨-, -, hj⟩ := id hP
  simp only at hj
  obtain ⟨ℓ'', h₁, h₂⟩ := hT.shows w.length (by simp)
  rw [List.drop_left, ← hreg] at h₁
  obtain rfl := Option.some_injective _ h₁
  have hjump : jump H ((((j : ℕ) : ℤ) + 1, (w.length : ℤ)), 1) ≠ 0 := by
    have e₁ := h₂ j j.2.le
    have e₂ := h₂ (j + 1) j.2
    have e := labelSum_succ ℓ' j
    simp only [labelSum] at e
    push_cast at e₂
    simp only [jump, leftBrick, rightBrick, add_sub_cancel_right]
    rw [e₁, e₂, e, hj]
    simp
  obtain ⟨e, he⟩ := exists_segmentOf_eq hjump
  exact ⟨H, _, _, hH, .dot _ rfl hreg hT e he⟩

/-- A dot on a rung is drawn on its segment. -/
theorem CanDraw.rungDot {w w' : Rows m} {a : Step m} {d} (g : Gen m)
    (hg : g.1.2 = ⟨_, _, .rungDot a⟩)
    (hreg : g.reg = wordAct Rung.act w'.reduceOption (some ℓ))
    (h : CanDraw ℓ H₀ u (w ++ some (.single a) :: w') d) :
    CanDraw ℓ H₀ u (w ++ some (.single a) :: w') (d ++ [(w.reduceOption, g, w'.reduceOption)]) := by
  obtain ⟨H, T, n, hH, hT⟩ := h
  have hs := hT.shows
  have hjump : jump H ((((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1), 0) ≠ 0 := by
    have ha : (a.2 : ℕ) + 1 ≤ m := by omega
    obtain ⟨ℓ₁, h₁, e₁⟩ := hs w.length (by simp)
    obtain ⟨ℓ₂, h₂, e₂⟩ := hs (w.length + 1) (by simp)
    have e₁ := e₁ _ ha
    have e₂ := e₂ _ ha
    rw [List.drop_left, List.reduceOption_cons_of_some, wordAct_cons] at h₁
    rw [show w ++ some (Rung.single a) :: w' = (w ++ [some (.single a)]) ++ w' by simp,
      List.drop_left' (by simp)] at h₂
    rw [h₂] at h₁
    have e₃ := labelSum_act h₁ ((a.2 : ℕ) + 1)
    have hne : (a.1 : ℤ) ≠ 0 := a.1.ne_zero
    simp only [Rung.step, Rung.label, if_true, labelSum] at e₃
    push_cast at e₁ e₂ e₃
    simp only [jump, leftBrick, rightBrick, add_sub_cancel_right]
    omega
  obtain ⟨e, he⟩ := exists_segmentOf_eq hjump
  exact ⟨H, _, _, hH, .rungDot _ hg hreg hT e he⟩

/-- A word without empty rows. -/
theorem reduceOption_map_some (l : List (Rung m)) : (l.map some).reduceOption = l := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]

/-- The rungs can be moved to where a layer is drawn. -/
theorem CanDraw.layer_of {v x y : Rows m} {d} {l : Layer (Rung m) (Gen m)}
    (hv : v.reduceOption = l.1 ++ x.reduceOption ++ l.2.2)
    (hlen : l.1.length + x.length + l.2.2.length ≤ v.length) (hxy : y.length = x.length)
    (step : ∀ w w' : Rows m, w.reduceOption = l.1 → w'.reduceOption = l.2.2 →
      CanDraw ℓ H₀ u (w ++ x ++ w') d → CanDraw ℓ H₀ u (w ++ y ++ w') (d ++ [l]))
    (h : CanDraw ℓ H₀ u v d) : ∃ v' : Rows m, v'.length = v.length ∧
      v'.reduceOption = l.1 ++ y.reduceOption ++ l.2.2 ∧ CanDraw ℓ H₀ u v' (d ++ [l]) := by
  set w : Rows m := List.replicate (v.length - (l.1.length + x.length + l.2.2.length)) none ++
    l.1.map some with hw
  have hw₁ : w.reduceOption = l.1 := by
    rw [hw, List.reduceOption_append, List.reduceOption_replicate_none, reduceOption_map_some]
    rfl
  refine ⟨w ++ y ++ l.2.2.map some, ?_, ?_, step w _ hw₁ (reduceOption_map_some _)
    (h.of_reduceOption_eq ?_ ?_)⟩
  · simp [hw, hxy]
    omega
  · simp only [List.reduceOption_append, hw₁, reduceOption_map_some]
  · simp [hw]
    omega
  · simp only [hv, List.reduceOption_append, hw₁, reduceOption_map_some]

/-- **One layer.**  A diagram can be continued by one elementary foam. -/
theorem CanDraw.layer {v : Rows m} {d} {l : Layer (Rung m) (Gen m)}
    (hreg : l.2.1.reg = wordAct Rung.act l.2.2 (some ℓ))
    (hv : v.reduceOption = l.1 ++ l.2.1.dom ++ l.2.2)
    (hlen : v.reduceOption.length + 2 ≤ v.length) (h : CanDraw ℓ H₀ u v d) :
    ∃ v' : Rows m, v'.length = v.length ∧ v'.reduceOption = l.1 ++ l.2.1.cod ++ l.2.2 ∧
      CanDraw ℓ H₀ u v' (d ++ [l]) := by
  obtain ⟨l₁, ⟨⟨ℓ', lo, hi, P⟩, hP⟩, l₂⟩ := l
  rw [hv] at hlen
  simp only [List.length_append] at hlen hv hreg ⊢
  set g : Gen m := ⟨(ℓ', ⟨lo, hi, P⟩), hP⟩ with hg
  have two : ∀ {p q : Rows m}, IsTwoRow P p q → p.reduceOption = g.dom → q.reduceOption = g.cod →
      p.length = 2 → q.length = 2 → ∃ v' : Rows m, v'.length = v.length ∧
        v'.reduceOption = l₁ ++ g.cod ++ l₂ ∧ CanDraw ℓ H₀ u v' (d ++ [(l₁, g, l₂)]) :=
    fun {p q} hpq h₁ h₂ h₃ h₄ => by
      rw [← h₂]
      refine h.layer_of (l := (l₁, g, l₂)) (by rw [h₁]; exact hv) (by rw [h₃]; simp only; omega)
        (h₄.trans h₃.symm) fun w w' hw hw' h' => ?_
      have := h'.move g hpq (by rw [hw']; exact hreg)
      rwa [hw, hw'] at this
  cases P with
  | create a => exact two (.create a) rfl rfl rfl rfl
  | annihilate a => exact two (.annihilate a) rfl rfl rfl rfl
  | split a => exact two (.split a) rfl rfl rfl rfl
  | merge a => exact two (.merge a) rfl rfl rfl rfl
  | exchange a b =>
    refine h.layer_of (l := (l₁, g, l₂)) (x := [some (.single a), some (.single b)])
      (y := [some (.single b), some (.single a)]) hv (by simp; omega) rfl fun w w' hw hw' h' => ?_
    have := h'.exchange g rfl (by rw [hw']; exact hreg)
    rwa [hw, hw'] at this
  | param =>
    refine h.layer_of (l := (l₁, g, l₂)) (x := []) (y := []) hv (by simp; omega) rfl
      fun w w' hw hw' h' => ?_
    rw [List.append_nil] at h' ⊢
    obtain ⟨H, T, n, hH, hT⟩ := h'
    have := hT.param g rfl (by rw [hw']; exact hreg)
    rw [hw, hw'] at this
    exact ⟨H, T, _, hH, this⟩
  | dot j =>
    refine h.layer_of (l := (l₁, g, l₂)) (x := []) (y := []) hv (by simp; omega) rfl
      fun w w' hw hw' h' => ?_
    rw [List.append_nil] at h' ⊢
    have := h'.dot g rfl (by rw [hw']; exact hreg)
    rwa [hw, hw'] at this
  | rungDot a =>
    refine h.layer_of (l := (l₁, g, l₂)) (x := [some (.single a)]) (y := [some (.single a)]) hv
      (by simp; omega) rfl fun w w' hw hw' h' => ?_
    rw [List.append_assoc, List.singleton_append] at h' ⊢
    have := h'.rungDot g rfl (by rw [hw']; exact hreg)
    rwa [hw, hw'] at this

/-- **Diagrams.**  A composite of elementary foams can be drawn if the rows are enough. -/
theorem CanDraw.diag {v : Rows m} {y d₀ d}
    (hd : IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) v.reduceOption y d)
    (hlen : ∀ d₁ d₂ w, d = d₁ ++ d₂ →
      IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) v.reduceOption w d₁ →
        w.length + 2 ≤ v.length) (h : CanDraw ℓ H₀ u v d₀) :
    ∃ v' : Rows m, v'.length = v.length ∧ v'.reduceOption = y ∧ CanDraw ℓ H₀ u v' (d₀ ++ d) := by
  induction d generalizing v d₀ with
  | nil => exact ⟨v, rfl, hd, by rwa [List.append_nil]⟩
  | cons l d ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := id hd
    obtain ⟨v', hl, hr, h'⟩ := h.layer h₁ h₃ (hlen [] _ _ rfl rfl)
    rw [← hr] at h₄
    obtain ⟨v'', hl', hr', h''⟩ := ih h₄ (fun d₁ d₂ w e hw => by
      rw [hl]
      exact hlen (l :: d₁) d₂ w (by rw [e]; rfl) ⟨h₁, h₂, h₃, hr ▸ hw⟩) h'
    exact ⟨v'', hl'.trans hl, hr', by simpa using h''⟩

/-- The rows and the outside determine the web. -/
theorem Shows.unique {q : Rows m} {H H' : ℤ × ℤ →₀ ℤ} (h : Shows ℓ q H) (h' : Shows ℓ q H')
    (ha : AgreeOutside m q.length H H') : H' = H := by
  ext ⟨i, j⟩
  by_cases hij : 0 < i ∧ i < m ∧ 0 < j ∧ j < q.length
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hij.1.le
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hij.2.2.1.le
    obtain ⟨ℓ₁, h₁, e₁⟩ := h j (by omega)
    obtain ⟨ℓ₂, h₂, e₂⟩ := h' j (by omega)
    obtain rfl := Option.some_injective _ (h₁.symm.trans h₂)
    rw [e₁ i (by omega), e₂ i (by omega), ha 0 0 (by simp)]
  · exact ha i j hij

/-- The rungs keep the sum of all labels. -/
theorem labelSum_wordAct {w : List (Rung m)} {ℓ ℓ' : Labels m}
    (h : wordAct Rung.act w (some ℓ) = some ℓ') : labelSum ℓ' m = labelSum ℓ m := by
  induction w generalizing ℓ' with
  | nil => rw [Option.some_injective _ h]
  | cons r w ih =>
    rw [wordAct_cons] at h
    obtain ⟨ℓ'', h''⟩ := exists_of_isSome_act (r := r) (by rw [h]; rfl)
    rw [h''] at h
    rw [labelSum_act h, ih h'', if_neg (by omega), add_zero]

/-- **Other ladders in a web.**  A web that shows a ladder agrees outside with one that shows any
other ladder with the same ends in as many rows. -/
theorem Shows.exists_agreeOutside {p q : Rows m} {H : ℤ × ℤ →₀ ℤ} (hp : Shows ℓ p H)
    (hpq : q.length = p.length)
    (h : wordAct Rung.act q.reduceOption (some ℓ) = wordAct Rung.act p.reduceOption (some ℓ)) :
    ∃ H', Shows ℓ q H' ∧ AgreeOutside m p.length H H' := by
  classical
  have labels : ∀ j, ∃ ℓ', wordAct Rung.act (q.drop j).reduceOption (some ℓ) = some ℓ' := by
    obtain ⟨ℓ₀, h₀, -⟩ := hp 0 (Nat.zero_le _)
    rw [List.drop_zero, ← h] at h₀
    clear h hpq
    induction q generalizing ℓ₀ with
    | nil => exact fun j => ⟨ℓ, by simp⟩
    | cons r q ih =>
      intro j
      cases j with
      | zero => exact ⟨ℓ₀, h₀⟩
      | succ j =>
        cases r with
        | none => exact ih ℓ₀ h₀ j
        | some r =>
          rw [List.reduceOption_cons_of_some, wordAct_cons] at h₀
          obtain ⟨ℓ₁, h₁⟩ := exists_of_isSome_act (r := r) (by rw [h₀]; rfl)
          exact ih ℓ₁ h₁ j
  choose lev hlev using labels
  let f : ℤ × ℤ → ℤ := fun x => if 0 < x.1 ∧ x.1 < m ∧ 0 < x.2 ∧ x.2 < p.length then
    H (0, 0) + labelSum (lev x.2.toNat) x.1.toNat else H x
  let H' : ℤ × ℤ →₀ ℤ := Finsupp.onFinset (H.support ∪ Finset.Ioo 0 (m : ℤ) ×ˢ
    Finset.Ioo 0 (p.length : ℤ)) f fun x hx => by
      by_cases h : 0 < x.1 ∧ x.1 < m ∧ 0 < x.2 ∧ x.2 < p.length
      · simp [h]
      · simp only [f, if_neg h] at hx
        simp [hx]
  refine ⟨H', fun j hj => ⟨lev j, hlev j, fun i hi => ?_⟩, fun i j hij => if_neg hij⟩
  have h₀ : H' (0, 0) = H (0, 0) := by
    show f (0, 0) = _
    exact if_neg (by simp)
  rw [h₀]
  by_cases hij : 0 < (i : ℤ) ∧ (i : ℤ) < m ∧ 0 < (j : ℤ) ∧ (j : ℤ) < p.length
  · exact (if_pos hij).trans (by simp only [Int.toNat_natCast]; rfl)
  obtain ⟨ℓ', h', e⟩ := hp j (hpq ▸ hj)
  refine (if_neg hij).trans ((e i hi).trans (congrArg (H (0, 0) + ·) ?_))
  show labelSum ℓ' i = labelSum (lev j) i
  by_cases hi₀ : i = 0
  · simp [hi₀, labelSum]
  by_cases him : i = m
  · rw [him, labelSum_wordAct h', labelSum_wordAct (hlev j)]
  obtain rfl : ℓ' = lev j := by
    refine Option.some_injective _ (h'.symm.trans ((?_ : _ = _).trans (hlev j)))
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact h.symm
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  rfl

/-- **Drawing.**  Every diagram can be drawn between any two webs that show ladders with its ends in
equally many rows, enough of them, and agree elsewhere. -/
theorem exists_draws {p q : Rows m} {H : ℤ × ℤ →₀ ℤ} (hpq : p.length = q.length) (hp : Shows ℓ p H₀)
    (hq : Shows ℓ q H)
    (hout : ∀ i j : ℤ, ¬ (0 < i ∧ i < m ∧ 0 < j ∧ j < p.length) → H (i, j) = H₀ (i, j))
    {d : List (Layer (Rung m) (Gen m))}
    (hd : IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) p.reduceOption q.reduceOption d)
    (hroom : ∀ d₁ d₂ w, d = d₁ ++ d₂ →
      IsDiag Rung.act Gen.reg Gen.dom Gen.cod (some ℓ) p.reduceOption w d₁ →
        w.length + 2 ≤ p.length) :
    ∃ n T, Draws ℓ p q d n (T : Continuation H₀ H) := by
  have start : CanDraw ℓ H₀ p p [] := ⟨H₀, _, 1, fun _ _ _ => rfl, .refl hp⟩
  obtain ⟨v, hl, hr, h⟩ := start.diag hd hroom
  obtain ⟨H', T, n, hH', hT⟩ := h.of_reduceOption_eq (hl.trans hpq) hr
  obtain rfl := hq.unique hT.shows fun i j hij =>
    (hH' i j hij).trans (hout i j (by rwa [hpq])).symm
  exact ⟨n, T, hT⟩

end FoamCat.Sl2
