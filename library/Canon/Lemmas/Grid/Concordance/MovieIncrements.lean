/-
The clusters and the levels along a connected movie of plane diagrams.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.SaddleBridge
import Canon.Lemmas.Grid.Concordance.ClusterCount

/-!
# Clusters along a movie

Along a movie of plane diagrams the components of a level are sorted into clusters, the
components of the part of the surface below the level.  A birth makes a new cluster and adds one to
the level of a cluster family, a death takes a component away from a cluster and subtracts one, a
saddle subtracts one if it joins two clusters, keeps the level if it joins two components of one
cluster and adds one if it splits a component.  Along a connected movie between knot diagrams the
dying component always has a companion in its cluster, and twice the change of the level is minus
the Euler characteristic.

## Main results

* `Diagram.PlaneDiagram.IsSaddleIn.sharesBranchOff_eq_or`: the components are related at a saddle
  by a map onto one component fewer.
* `Diagram.PlaneMovie.cluster_induction`: induction along a connected movie.
* `Diagram.PlaneMovie.cluster_induction_deaths`: the same, with a count of the deaths.
-/

open Finset Function Grid

namespace Grid

/-- A surjective change of the components keeps the clusters. -/
theorem numClusters_comp_of_surjective {l l' : ℕ} (cl : Fin l → ℕ) {π : Fin l' → Fin l}
    (hπ : Surjective π) : numClusters (cl ∘ π) = numClusters cl := by
  unfold numClusters
  rw [← Finset.image_image, Finset.image_univ_of_surjective hπ]

/-- Joining two clusters leaves one cluster fewer. -/
theorem numClusters_merge {l l' : ℕ} {cl : Fin l → ℕ} {cl' : Fin l' → ℕ}
    {π : Fin l → Fin l'} (hπ : Surjective π) {p q : Fin l} (hne : cl p ≠ cl q)
    (hcl : ∀ t, cl' (π t) = if cl t = cl q then cl p else cl t) :
    numClusters cl' + 1 = numClusters cl := by
  unfold numClusters
  have h : univ.image cl' = (univ.image cl).erase (cl q) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, hπ.exists, hcl]
    constructor
    · rintro ⟨t, rfl⟩
      split_ifs with h
      · exact ⟨hne, p, rfl⟩
      · exact ⟨h, t, rfl⟩
    · rintro ⟨hx, t, rfl⟩
      exact ⟨t, if_neg hx⟩
  rw [h, card_erase_of_mem (mem_image_of_mem _ (mem_univ q))]
  have : 0 < (univ.image cl).card := card_pos.2 ⟨_, mem_image_of_mem _ (mem_univ q)⟩
  omega

end Grid

namespace Diagram

variable {n n' : ℕ}

namespace PlaneDiagram

variable {D : PlaneDiagram n} {D' : PlaneDiagram n'} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- **The components at a saddle.**  At a saddle, read in either direction, having a common branch
off the disc is the graph of a map from the components of the one diagram onto those of the other,
which has one component fewer. -/
theorem IsSaddleIn.sharesBranchOff_eq_or (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r) :
    (n = n' + 1 ∧ ∃ π : Fin n → Fin n', Surjective π ∧
      ∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j) ∨
    (n' = n + 1 ∧ ∃ π : Fin n' → Fin n, Surjective π ∧
      ∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i) := by
  have hl : ∀ i, ∃ j, D.SharesBranchOff D' x r i j := by
    rcases h with h | h
    · exact h.exists_sharesBranchOff_left
    · exact fun i => (h.exists_sharesBranchOff_right i).imp fun _ hij => hij.symm
  have hr : ∀ j, ∃ i, D.SharesBranchOff D' x r i j := by
    rcases h with h | h
    · exact h.exists_sharesBranchOff_right
    · exact fun j => (h.exists_sharesBranchOff_left j).imp fun _ hij => hij.symm
  obtain ⟨ℓ, hℓ, b₀, hb₀⟩ : ∃ ℓ : Fin n → ℕ, Injective ℓ ∧ ∃ b₀, b₀ ∉ Set.range ℓ :=
    ⟨fun i => (i : ℕ), Fin.val_injective, n, fun ⟨i, hi⟩ => i.2.ne hi⟩
  obtain ⟨κ, ℓ', X, Y, hκ, hℓ', hsub, hX, hY, hstep, hrel⟩ :=
    IsSaddleIn.exists_isLabelledStep h hℓ hb₀
  have hXr := hX.range_label
  have hYr := hY.range_label
  cases hstep with
  | chain => simp [PD.StepKind.isSaddle] at hκ
  | birth => simp [PD.StepKind.isSaddle] at hκ
  | death => simp [PD.StepKind.isSaddle] at hκ
  | merge Q hQ c o₀ o₁ ho lab₀ hlab₀ lab₁ hlab₁ a b hab _ _ hgone _ ha hb _ =>
    obtain ⟨Ca, -, hCa⟩ := ha
    obtain ⟨Cb, -, hCb⟩ := hb
    obtain ⟨p, hp⟩ : a ∈ Set.range ℓ := hXr ▸ ⟨Ca, hCa⟩
    obtain ⟨q, hq⟩ : b ∈ Set.range ℓ := hXr ▸ ⟨Cb, hCb⟩
    have hgone' : ∀ j, ℓ' j ≠ b := fun j hj => by
      obtain ⟨C, hC⟩ : b ∈ Set.range lab₁ := hYr.symm ▸ ⟨j, hj⟩
      exact hgone C hC
    choose π hπ using hl
    have hπℓ : ∀ i, ℓ' (π i) = if ℓ i = b then a else ℓ i := fun i => by
      rcases hrel i (π i) (hπ i) with e | ⟨e, e'⟩
      · rw [if_neg (e ▸ hgone' (π i)), e]
      · rw [if_pos e, e']
    have hiff : ∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j := fun i j => by
      refine ⟨fun hij => hℓ' ?_, fun e => e ▸ hπ i⟩
      rw [hπℓ]
      rcases hrel i j hij with e | ⟨e, e'⟩
      · rw [if_neg (e ▸ hgone' j), e]
      · rw [if_pos e, e']
    have hsurj : Surjective π := fun j => (hr j).imp fun i hij => (hiff i j).1 hij
    have hcard : (univ.image ℓ') = (univ.image ℓ).erase b := by
      ext y
      simp only [mem_image, mem_univ, true_and, mem_erase, hsurj.exists, hπℓ]
      constructor
      · rintro ⟨i, rfl⟩
        split_ifs with e
        · exact ⟨hab, p, hp⟩
        · exact ⟨e, i, rfl⟩
      · rintro ⟨hy, i, rfl⟩
        exact ⟨i, if_neg hy⟩
    have hc := congrArg Finset.card hcard
    rw [card_erase_of_mem (mem_image.2 ⟨q, mem_univ q, hq⟩), card_image_of_injective _ hℓ',
      card_image_of_injective _ hℓ, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin] at hc
    have := q.2
    exact Or.inl ⟨by omega, π, hsurj, hiff⟩
  | split Q hQ c o₀ o₁ ho lab₀ hlab₀ lab₁ hlab₁ a b hab _ _ hnew _ ha hb _ =>
    obtain ⟨Ca, -, hCa⟩ := ha
    obtain ⟨Cb, -, hCb⟩ := hb
    obtain ⟨p, hp⟩ : a ∈ Set.range ℓ' := hYr ▸ ⟨Ca, hCa⟩
    obtain ⟨q, hq⟩ : b ∈ Set.range ℓ' := hYr ▸ ⟨Cb, hCb⟩
    have hnew' : ∀ i, ℓ i ≠ b := fun i hi => by
      obtain ⟨C, hC⟩ : b ∈ Set.range lab₀ := hXr.symm ▸ ⟨i, hi⟩
      exact hnew C hC
    choose π hπ using hr
    have hπℓ : ∀ j, ℓ (π j) = if ℓ' j = b then a else ℓ' j := fun j => by
      rcases hrel (π j) j (hπ j) with e | ⟨e, e'⟩
      · rw [if_neg (e ▸ hnew' (π j)), e]
      · rw [if_pos e', e]
    have hiff : ∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i := fun i j => by
      refine ⟨fun hij => hℓ ?_, fun e => e ▸ hπ j⟩
      rw [hπℓ]
      rcases hrel i j hij with e | ⟨e, e'⟩
      · rw [if_neg (e ▸ hnew' i), e]
      · rw [if_pos e', e]
    have hsurj : Surjective π := fun i => (hl i).imp fun j hij => (hiff i j).1 hij
    have hcard : (univ.image ℓ) = (univ.image ℓ').erase b := by
      ext y
      simp only [mem_image, mem_univ, true_and, mem_erase, hsurj.exists, hπℓ]
      constructor
      · rintro ⟨i, rfl⟩
        split_ifs with e
        · exact ⟨hab, p, hp⟩
        · exact ⟨e, i, rfl⟩
      · rintro ⟨hy, i, rfl⟩
        exact ⟨i, if_neg hy⟩
    have hc := congrArg Finset.card hcard
    rw [card_erase_of_mem (mem_image.2 ⟨q, mem_univ q, hq⟩), card_image_of_injective _ hℓ',
      card_image_of_injective _ hℓ, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin] at hc
    have := q.2
    exact Or.inr ⟨by omega, π, hsurj, hiff⟩

end PlaneDiagram

/-- A surjection onto one number fewer identifies two numbers only. -/
private theorem exists_pair_of_surjective {π : Fin (n + 1) → Fin n} (hπ : Surjective π) :
    ∃ p q, p ≠ q ∧ π p = π q ∧
      ∀ t u, π t = π u → t = u ∨ (t = p ∧ u = q) ∨ (t = q ∧ u = p) := by
  obtain ⟨p, q, hpq, he⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by simp)
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hpq
  have hinj : Injective (π ∘ q.succAbove) := Finite.injective_iff_surjective.2 fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    rcases Fin.eq_self_or_eq_succAbove q x with h | ⟨i, rfl⟩
    · exact ⟨a, by rw [h]; exact he⟩
    · exact ⟨i, rfl⟩
  refine ⟨_, q, hpq, he, fun t u htu => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove q t with h' | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove q u with h | ⟨k, h⟩
  · exact Or.inl (h'.trans h.symm)
  · rw [h, h'] at htu ⊢
    have : a = k := hinj (he.trans htu)
    exact Or.inr (Or.inr ⟨rfl, this ▸ rfl⟩)
  · rw [h] at htu ⊢
    have : i = a := hinj (htu.trans he.symm)
    exact Or.inr (Or.inl ⟨this ▸ rfl, rfl⟩)
  · rw [h] at htu ⊢
    exact Or.inl (congrArg _ (hinj htu))

namespace PlaneMovie

/-- **Induction along a connected movie, counting deaths.**  A property of a level, a map of its
components to cluster names, a number and a count of deaths that is carried by every kind of step
holds at the end of a connected movie between knot diagrams, the number changed by half the
negative of the Euler characteristic and the count at most the number of steps with a dying
component. -/
theorem cluster_induction_deaths (M : PlaneMovie) (hM : M.IsConnected)
    (P : (X : PlaneLevel) → (Fin X.1 → ℕ) → ℤ → ℕ → Prop)
    (chain : ∀ {n} {D D' : PlaneDiagram n}, D.NumberedEquivalentWithin Set.univ D' →
      ∀ cl L d, P ⟨n, D⟩ cl L d → P ⟨n, D'⟩ cl L d)
    (birth : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} {x r},
      D.IsBirthIn D' j₀ x r → ∀ (cl : Fin n → ℕ) (L : ℤ) (c : ℕ), (∀ i, cl i ≠ c) →
      ∀ d : ℕ, P ⟨n, D⟩ cl L d →
        P ⟨n + 1, D'⟩ (Fin.insertNth (α := fun _ => ℕ) j₀ c cl) (L + 1) d)
    (death : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} {x r},
      D.IsBirthIn D' j₀ x r → ∀ (cl : Fin (n + 1) → ℕ) (L : ℤ) (i : Fin n),
      cl (j₀.succAbove i) = cl j₀ →
      ∀ d : ℕ, P ⟨n + 1, D'⟩ cl L d → P ⟨n, D⟩ (cl ∘ j₀.succAbove) (L - 1) (d + 1))
    (mergeClusters : ∀ {n} {D : PlaneDiagram (n + 1)} {D' : PlaneDiagram n} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j) →
      ∀ (cl : Fin (n + 1) → ℕ) (cl' : Fin n → ℕ) (L : ℤ) (p q : Fin (n + 1)), p ≠ q →
      π p = π q → cl p ≠ cl q → (∀ t, cl' (π t) = if cl t = cl q then cl p else cl t) →
      ∀ d : ℕ, P ⟨n + 1, D⟩ cl L d → P ⟨n, D'⟩ cl' (L - 1) d)
    (mergeWithin : ∀ {n} {D : PlaneDiagram (n + 1)} {D' : PlaneDiagram n} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j) →
      ∀ (cl' : Fin n → ℕ) (L : ℤ) (d : ℕ), P ⟨n + 1, D⟩ (cl' ∘ π) L d → P ⟨n, D'⟩ cl' L d)
    (split : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i) →
      ∀ (cl : Fin n → ℕ) (L : ℤ) (d : ℕ), P ⟨n, D⟩ cl L d → P ⟨n + 1, D'⟩ (cl ∘ π) (L + 1) d)
    {D₀ D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) {cl : Fin 1 → ℕ} {L : ℤ}
    (h : P ⟨1, D₀⟩ cl L 0) :
    ∃ (cl' : Fin 1 → ℕ) (L' : ℤ) (d : ℕ), 2 * L' = 2 * L - M.euler ∧
      d ≤ Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ∧ P ⟨1, D₁⟩ cl' L' d := by
  classical
  -- a choice respected by all steps is constant
  have hconst : ∀ S : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
      (∃ a, S (Fin.last M.length) a = false) → ∀ i a, S i a = false := by
    rintro S hS ⟨b, hb⟩ i a
    exact (hM.2 S hS i a _ b).trans hb
  -- what is carried along the movie
  let Inv : ∀ k : Fin (M.length + 1), (Fin (M.level k).1 → ℕ) → ℤ → Prop := fun k cl' L' =>
    (∃ d, P (M.level k) cl' L' d ∧ d ≤ (univ.filter fun i : Fin M.length =>
      i.castSucc < k ∧ ∃ a, ∀ b, ¬ (M.step i).Rel a b).card) ∧
    2 * L' + (∑ i : Fin M.length, if i.castSucc < k then (M.step i).euler else 0) -
      (M.level k).1 - 2 * numClusters cl' = 2 * L - 3 ∧
    ∃ f : ∀ i, Fin (M.level i).1 → ℕ, f k = cl' ∧
      ∀ (i : Fin M.length) a b, i.castSucc < k → (M.step i).Rel a b →
        f i.castSucc a = f i.succ b
  suffices hall : ∀ k, ∃ cl' L', Inv k cl' L' by
    obtain ⟨cl', L', ⟨d, hP, hd⟩, heq, -⟩ := hall (Fin.last M.length)
    have key : ∀ X : PlaneLevel, X = ⟨1, D₁⟩ → ∀ cl' : Fin X.1 → ℕ, P X cl' L' d →
        (X.1 : ℤ) = 1 ∧ (numClusters cl' : ℤ) = 1 ∧ ∃ cl'', P ⟨1, D₁⟩ cl'' L' d := by
      rintro _ rfl c hc
      exact ⟨rfl, by simp [numClusters], c, hc⟩
    obtain ⟨e1, e2, c, hc⟩ := key _ hN cl' hP
    refine ⟨c, L', d, ?_, hd.trans ?_, hc⟩
    swap
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_le_card fun i hi =>
        mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.2⟩
    have : (∑ i : Fin M.length, if i.castSucc < Fin.last M.length then (M.step i).euler else 0) =
        M.euler := Finset.sum_congr rfl fun i _ => if_pos (Fin.castSucc_lt_last i)
    omega
  intro k
  induction k using Fin.induction with
  | zero =>
    have key : ∀ X : PlaneLevel, X = ⟨1, D₀⟩ → ∃ cl' : Fin X.1 → ℕ, P X cl' L 0 ∧
        (X.1 : ℤ) = 1 ∧ (numClusters cl' : ℤ) = 1 := by
      rintro _ rfl
      exact ⟨cl, h, rfl, by simp [numClusters]⟩
    obtain ⟨c, hc, e1, e2⟩ := key _ h0
    refine ⟨c, L, ⟨0, hc, Nat.zero_le _⟩, ?_, Function.update (fun _ _ => 0) 0 c,
      Function.update_self .., fun i a b hi => absurd hi (Fin.not_lt_zero _)⟩
    simp only [Fin.not_lt_zero, if_false, Finset.sum_const_zero]
    omega
  | succ k ih =>
    obtain ⟨cl₀, L₀, ⟨d₀, hP, hd₀⟩, heq, f, hfk, hf⟩ := ih
    have hsum : (∑ i : Fin M.length, if i.castSucc < k.succ then (M.step i).euler else 0) =
        (∑ i : Fin M.length, if i.castSucc < k.castSucc then (M.step i).euler else 0) +
          (M.step k).euler := by
      rw [← Finset.sum_erase_add univ _ (mem_univ k), ← Finset.sum_erase_add univ
        (fun i : Fin M.length => if i.castSucc < k.castSucc then (M.step i).euler else 0)
        (mem_univ k), if_pos Fin.castSucc_lt_succ, if_neg (lt_irrefl _), add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (mem_erase.1 hi).1
      have hiff : i.castSucc < k.succ ↔ i.castSucc < k.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := fun e : (i : ℕ) = k => hik (Fin.ext e)
        omega
      simp only [hiff]
    -- the companion of a dying component
    have hm : ∀ j₀, (∀ a b, (M.step k).Rel a b → a ≠ j₀) → ∃ a, a ≠ j₀ ∧ cl₀ a = cl₀ j₀ := by
      intro j₀ hj₀
      by_contra hno
      let T : ∀ i, Fin (M.level i).1 → Bool := fun i a =>
        decide (i ≤ k.castSucc ∧ f i a = cl₀ j₀)
      have hT := hconst T (fun i a b hab => ?_) ?_ k.castSucc j₀
      · simp [T, hfk] at hT
      · by_cases hi : i.castSucc < k.castSucc
        · have h1 : i.succ ≤ k.castSucc := Fin.castSucc_lt_iff_succ_le.1 hi
          simp only [T, hi.le, h1, true_and, hf i a b hi hab]
        · have h1 : ¬ i.succ ≤ k.castSucc := fun e => hi (Fin.castSucc_lt_iff_succ_le.2 e)
          have h2 : ¬ (i.castSucc ≤ k.castSucc ∧ f i.castSucc a = cl₀ j₀) := by
            rintro ⟨hle, hfa⟩
            obtain rfl : i = k := Fin.castSucc_injective _ (le_antisymm hle (not_lt.1 hi))
            rw [hfk] at hfa
            exact hno ⟨a, hj₀ a b hab, hfa⟩
          simp only [T, h1, h2, false_and]
      · have h1 : (M.level (Fin.last M.length)).1 = 1 := congrArg Sigma.fst hN
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp [T, (Fin.castSucc_lt_last k).not_ge]
    -- one step
    have step : ∀ X Y : PlaneLevel, ∀ s : PlaneStep X Y, ∀ c : Fin X.1 → ℕ, P X c L₀ d₀ →
        (∀ j₀, (∀ a b, s.Rel a b → a ≠ j₀) → ∃ a, a ≠ j₀ ∧ c a = c j₀) →
        ∃ (c' : Fin Y.1 → ℕ) (L' : ℤ) (φ : ℕ → ℕ) (d' : ℕ), P Y c' L' d' ∧
          (d' = d₀ ∨ d' = d₀ + 1 ∧ ∃ a, ∀ b, ¬ s.Rel a b) ∧
          2 * L' + s.euler - Y.1 - 2 * numClusters c' = 2 * L₀ - X.1 - 2 * numClusters c ∧
          ∀ a b, s.Rel a b → φ (c a) = c' b := by
      intro X Y s c hc hm
      cases s with
      | chain h =>
        exact ⟨c, L₀, id, d₀, chain h c L₀ d₀ hc, .inl rfl, by simp [PlaneStep.euler],
          fun a b e => congrArg c e⟩
      | @birth n D₀ D D' D₁ j₀ x r h₀ hb h₁ =>
        obtain ⟨v, hv⟩ : ∃ v, ∀ i, c i ≠ v := ⟨Finset.univ.sup c + 1, fun i =>
          (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))).ne⟩
        refine ⟨_, L₀ + 1, id, d₀, chain h₁ _ _ _ (birth hb c L₀ v hv d₀ (chain h₀ c L₀ d₀ hc)),
          .inl rfl, ?_, ?_⟩
        · rw [numClusters_insertNth j₀ hv]
          simp only [PlaneStep.euler]
          push_cast
          ring
        · rintro a b rfl
          exact (Fin.insertNth_apply_succAbove (α := fun _ => ℕ) j₀ v c a).symm
      | @death n D D₁ D₀ D' j₀ x r h₀ hb h₁ =>
        obtain ⟨a, ha, hca⟩ := hm j₀ fun a b e => e ▸ Fin.succAbove_ne j₀ b
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
        refine ⟨_, L₀ - 1, id, d₀ + 1,
          chain h₁ _ _ _ (death hb c L₀ i hca d₀ (chain h₀ c L₀ d₀ hc)),
          .inr ⟨rfl, j₀, fun b e => Fin.succAbove_ne j₀ b e.symm⟩, ?_, ?_⟩
        · rw [numClusters_comp_succAbove j₀ ⟨i, hca⟩]
          simp only [PlaneStep.euler]
          push_cast
          ring
        · rintro a b rfl
          rfl
      | @saddle n n' D₀ D D' D₁ x r h₀ hs h₁ =>
        have hc' := chain h₀ c L₀ d₀ hc
        rcases PlaneDiagram.IsSaddleIn.sharesBranchOff_eq_or hs with
          ⟨rfl, π, hπ, hiff⟩ | ⟨rfl, π, hπ, hiff⟩
        · obtain ⟨p, q, hpq, he, hfib⟩ := exists_pair_of_surjective hπ
          obtain ⟨g, hg⟩ := hπ.hasRightInverse
          by_cases hcl : c p = c q
          · have hd : ∀ t, c (g (π t)) = c t := fun t => by
              rcases hfib (g (π t)) t (hg (π t)) with e | ⟨e, e'⟩ | ⟨e, e'⟩
              · rw [e]
              · rw [e, e', hcl]
              · rw [e, e', hcl]
            have he2 : (c ∘ g) ∘ π = c := funext hd
            refine ⟨c ∘ g, L₀, id, d₀, chain h₁ _ _ _ (mergeWithin hs π hiff _ _ _ (by rwa [he2])),
              .inl rfl, ?_, fun a b hab => ?_⟩
            · rw [← numClusters_comp_of_surjective (c ∘ g) hπ, he2]
              simp only [PlaneStep.euler]
              push_cast
              ring
            · obtain rfl := (hiff a b).1 hab
              exact (hd a).symm
          · let φ : ℕ → ℕ := fun v => if v = c q then c p else v
            have hd : ∀ t, φ (c (g (π t))) = φ (c t) := fun t => by
              rcases hfib (g (π t)) t (hg (π t)) with e | ⟨e, e'⟩ | ⟨e, e'⟩
              · rw [e]
              · rw [e, e']
                simp [φ]
              · rw [e, e']
                simp [φ]
            refine ⟨φ ∘ c ∘ g, L₀ - 1, φ, d₀,
              chain h₁ _ _ _ (mergeClusters hs π hiff c _ L₀ p q hpq he hcl hd d₀ hc'),
              .inl rfl, ?_, fun a b hab => ?_⟩
            · rw [← numClusters_merge hπ hcl (cl' := φ ∘ c ∘ g) hd]
              simp only [PlaneStep.euler]
              push_cast
              ring
            · obtain rfl := (hiff a b).1 hab
              exact (hd a).symm
        · refine ⟨c ∘ π, L₀ + 1, id, d₀, chain h₁ _ _ _ (split hs π hiff c L₀ d₀ hc'), .inl rfl, ?_,
            fun a b hab => ?_⟩
          · rw [numClusters_comp_of_surjective c hπ]
            simp only [PlaneStep.euler]
            push_cast
            ring
          · obtain rfl := (hiff a b).1 hab
            rfl
    obtain ⟨c', L', φ, d', hP', hdd, hnum, hφ⟩ := step _ _ (M.step k) cl₀ hP hm
    have hd' : d' ≤ (univ.filter fun i : Fin M.length =>
        i.castSucc < k.succ ∧ ∃ a, ∀ b, ¬ (M.step i).Rel a b).card := by
      have hsub : (univ.filter fun i : Fin M.length =>
          i.castSucc < k.castSucc ∧ ∃ a, ∀ b, ¬ (M.step i).Rel a b) ⊆
          univ.filter fun i : Fin M.length =>
            i.castSucc < k.succ ∧ ∃ a, ∀ b, ¬ (M.step i).Rel a b := fun i hi => by
        simp only [mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.1.trans Fin.castSucc_lt_succ, hi.2.2⟩
      rcases hdd with rfl | ⟨rfl, hdie⟩
      · exact hd₀.trans (card_le_card hsub)
      · refine (Nat.succ_le_succ hd₀).trans
          (card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨k, ?_, ?_⟩))
        · exact mem_filter.2 ⟨mem_univ k, Fin.castSucc_lt_succ, hdie⟩
        · exact fun hk => lt_irrefl _ (mem_filter.1 hk).2.1
    refine ⟨c', L', ⟨d', hP', hd'⟩, by omega, Function.update (fun i => φ ∘ f i) k.succ c',
      Function.update_self .., fun i a b hi hab => ?_⟩
    have hne : i.castSucc ≠ k.succ := hi.ne
    rw [Function.update_of_ne hne]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self, comp_apply, hfk]
      exact hφ a b hab
    · have hlt : i.castSucc < k.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi ⊢
        have := fun e : (i : ℕ) = k => hik (Fin.ext e)
        omega
      rw [Function.update_of_ne fun e => hik (Fin.succ_injective _ e), comp_apply, comp_apply,
        hf i a b hlt hab]

/-- **Induction along a connected movie.**  A property of a level, a map of its components to
cluster names and a number that is carried by every kind of step holds at the end of a connected
movie between knot diagrams, the number changed by half the negative of the Euler
characteristic. -/
theorem cluster_induction (M : PlaneMovie) (hM : M.IsConnected)
    (P : (X : PlaneLevel) → (Fin X.1 → ℕ) → ℤ → Prop)
    (chain : ∀ {n} {D D' : PlaneDiagram n}, D.NumberedEquivalentWithin Set.univ D' →
      ∀ cl L, P ⟨n, D⟩ cl L → P ⟨n, D'⟩ cl L)
    (birth : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} {x r},
      D.IsBirthIn D' j₀ x r → ∀ (cl : Fin n → ℕ) (L : ℤ) (c : ℕ), (∀ i, cl i ≠ c) →
      P ⟨n, D⟩ cl L → P ⟨n + 1, D'⟩ (Fin.insertNth (α := fun _ => ℕ) j₀ c cl) (L + 1))
    (death : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₀ : Fin (n + 1)} {x r},
      D.IsBirthIn D' j₀ x r → ∀ (cl : Fin (n + 1) → ℕ) (L : ℤ) (i : Fin n),
      cl (j₀.succAbove i) = cl j₀ →
      P ⟨n + 1, D'⟩ cl L → P ⟨n, D⟩ (cl ∘ j₀.succAbove) (L - 1))
    (mergeClusters : ∀ {n} {D : PlaneDiagram (n + 1)} {D' : PlaneDiagram n} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j) →
      ∀ (cl : Fin (n + 1) → ℕ) (cl' : Fin n → ℕ) (L : ℤ) (p q : Fin (n + 1)), p ≠ q →
      π p = π q → cl p ≠ cl q → (∀ t, cl' (π t) = if cl t = cl q then cl p else cl t) →
      P ⟨n + 1, D⟩ cl L → P ⟨n, D'⟩ cl' (L - 1))
    (mergeWithin : ∀ {n} {D : PlaneDiagram (n + 1)} {D' : PlaneDiagram n} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π i = j) →
      ∀ (cl' : Fin n → ℕ) (L : ℤ), P ⟨n + 1, D⟩ (cl' ∘ π) L → P ⟨n, D'⟩ cl' L)
    (split : ∀ {n} {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {x r},
      D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r →
      ∀ (π : Fin (n + 1) → Fin n), (∀ i j, D.SharesBranchOff D' x r i j ↔ π j = i) →
      ∀ (cl : Fin n → ℕ) (L : ℤ), P ⟨n, D⟩ cl L → P ⟨n + 1, D'⟩ (cl ∘ π) (L + 1))
    {D₀ D₁ : PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩) {cl : Fin 1 → ℕ} {L : ℤ}
    (h : P ⟨1, D₀⟩ cl L) :
    ∃ (cl' : Fin 1 → ℕ) (L' : ℤ), 2 * L' = 2 * L - M.euler ∧ P ⟨1, D₁⟩ cl' L' := by
  obtain ⟨cl', L', -, he, -, hP⟩ := M.cluster_induction_deaths hM (fun X cl L _ => P X cl L)
    (fun h cl L _ => chain h cl L) (fun h cl L c hc _ => birth h cl L c hc)
    (fun h cl L i hi _ => death h cl L i hi)
    (fun h π hπ cl cl' L p q hpq he hne hcl _ => mergeClusters h π hπ cl cl' L p q hpq he hne hcl)
    (fun h π hπ cl' L _ => mergeWithin h π hπ cl' L) (fun h π hπ cl L _ => split h π hπ cl L)
    h0 hN h
  exact ⟨cl', L', he, hP⟩

end PlaneMovie

end Diagram
