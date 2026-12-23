/-
The steps of a movie of surfaces at a saddle between labelled braids, on collapsed homology.
-/
import Canon.Lemmas.Grid.Torsion.LevelInvariance
import Canon.Lemmas.Grid.Torsion.LevelMovieState
import Canon.Lemmas.Grid.Torsion.OSwitchBraid
import Canon.Lemmas.Grid.Torsion.StateSaddle

/-!
# The state of a movie at a saddle

At a saddle of labelled braids the two diagrams become, after labelled moves, two diagrams with
switched `O`s.  With the maps `F` and `E` of the switch, `E F` being the arc between the two
components, a saddle that merges two clusters keeps both counters of the state, and a saddle
that merges two components of one cluster, or a reverse saddle, raises the power by one.

## Main results

* `Grid.Diagram.IsBraidSaddle.levelMovieState_mergeClusters`: a merge of two clusters.
* `Grid.Diagram.IsBraidSaddle.levelMovieState_mergeWithin`: a merge within a cluster.
* `Grid.Diagram.IsBraidSaddle.levelMovieState_split`: a split.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l q : ℕ}

/-- Two labels with one image under a map onto one label fewer are the only ones, so the map
with one of them sent to `none` is a bijection. -/
theorem exists_optionEquiv {π : Fin (l + 1 + 1) → Fin (l + 1)} (hπ : Function.Surjective π)
    {a b : Fin (l + 1 + 1)} (hab : a ≠ b) (heq : π a = π b) :
    ∃ E₀ : Fin (l + 1 + 1) ≃ Option (Fin (l + 1)),
      E₀ b = none ∧ ∀ t, t ≠ b → E₀ t = some (π t) := by
  let g : Fin (l + 1 + 1) → Option (Fin (l + 1)) := fun t => if t = b then none else some (π t)
  have hs : Function.Surjective g := by
    rintro (_ | y)
    · exact ⟨b, if_pos rfl⟩
    · obtain ⟨t, rfl⟩ := hπ y
      by_cases ht : t = b
      · exact ⟨a, by simp [g, hab, ht, heq]⟩
      · exact ⟨t, if_neg ht⟩
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨hs, by simp⟩),
    if_pos rfl, fun t ht => if_neg ht⟩

/-- The label other than `b` over a merged label. -/
theorem optionEquiv_symm_some {π : Fin (l + 1 + 1) → Fin (l + 1)} {b : Fin (l + 1 + 1)}
    {E₀ : Fin (l + 1 + 1) ≃ Option (Fin (l + 1))}
    (hE₀ : ∀ t, t ≠ b → E₀ t = some (π t)) (hb : E₀ b = none) (y : Fin (l + 1)) :
    E₀.symm (some y) ≠ b ∧ π (E₀.symm (some y)) = y := by
  have hne : E₀.symm (some y) ≠ b := fun e => by
    rw [← e, E₀.apply_symm_apply] at hb
    exact Option.some_ne_none _ hb
  have h := hE₀ _ hne
  rw [E₀.apply_symm_apply] at h
  exact ⟨hne, (Option.some.inj h).symm⟩

/-- The labels over one merged label. -/
theorem filter_eq_of_optionEquiv {π : Fin (l + 1 + 1) → Fin (l + 1)} {b : Fin (l + 1 + 1)}
    {E₀ : Fin (l + 1 + 1) ≃ Option (Fin (l + 1))}
    (hE₀ : ∀ t, t ≠ b → E₀ t = some (π t)) (hb : E₀ b = none) (y : Fin (l + 1)) :
    (univ.filter fun t => π t = y) =
      if y = π b then {E₀.symm (some y), b} else {E₀.symm (some y)} := by
  have h₁ : π (E₀.symm (some y)) = y := (optionEquiv_symm_some hE₀ hb y).2
  ext t
  rw [mem_filter]
  simp only [mem_univ, true_and]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · by_cases e : t = b
    · subst e
      rw [if_pos ht.symm]
      simp
    · have : t = E₀.symm (some y) := E₀.injective (by rw [hE₀ t e, ht, E₀.apply_symm_apply])
      split_ifs <;> simp [this]
  · split_ifs at ht with hy <;> simp only [mem_insert, mem_singleton] at ht
    · rcases ht with rfl | rfl
      exacts [h₁, hy.symm]
    · rw [ht, h₁]

/-- The sum of the operators over one merged label. -/
theorem sum_filter_eq_of_optionEquiv {M : Type*} [AddCommMonoid M]
    {π : Fin (l + 1 + 1) → Fin (l + 1)} {b : Fin (l + 1 + 1)}
    {E₀ : Fin (l + 1 + 1) ≃ Option (Fin (l + 1))}
    (hE₀ : ∀ t, t ≠ b → E₀ t = some (π t)) (hb : E₀ b = none) (F : Fin (l + 1 + 1) → M)
    (y : Fin (l + 1)) :
    (∑ t with π t = y, F t) =
      if y = π b then F (E₀.symm (some y)) + F b else F (E₀.symm (some y)) := by
  rw [filter_eq_of_optionEquiv hE₀ hb]
  split_ifs
  · rw [sum_pair (optionEquiv_symm_some hE₀ hb y).1]
  · rw [sum_singleton]

/-- A surjective map to one label fewer has only one pair of labels with one image. -/
theorem eq_or_eq_of_map_eq {π : Fin (l + 1 + 1) → Fin (l + 1)} (hπ : Function.Surjective π)
    {a b t u : Fin (l + 1 + 1)} (hab : a ≠ b) (heq : π a = π b) (htu : t ≠ u)
    (h : π t = π u) : (a = t ∧ b = u) ∨ (a = u ∧ b = t) := by
  obtain ⟨E₀, hb, hE₀⟩ := exists_optionEquiv hπ htu h
  by_cases ha : a = u
  · refine Or.inr ⟨ha, E₀.injective ?_⟩
    rw [hE₀ t htu, hE₀ b fun e => hab (ha.trans e.symm), ← heq, ha, ← h]
  · by_cases hbu : b = u
    · refine Or.inl ⟨E₀.injective ?_, hbu⟩
      rw [hE₀ t htu, hE₀ a ha, heq, hbu, ← h]
    · exact absurd (E₀.injective (by rw [hE₀ a ha, hE₀ b hbu, heq])) hab

/-- The operators of a cell weight and of a label anticommute up to the parity there times the
variable. -/
theorem cellMap_comp_labelOp_add {G : Diagram n} {lab : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (hm : ∀ t, lab (m t) = t) {t : Fin (l + 1)} {F : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) F)
    (c : Fin n × Fin n → ZMod 2) :
    G.cellMap m c * F + F * G.cellMap m c = G.labelParity lab c t • G.collapsedVar m := by
  have hsurj : Function.Surjective (G.comp ∘ m) := fun u =>
    ⟨e u, e.injective (by rw [Function.comp_apply, he, hm])⟩
  have himg : (univ.filter fun c => lab c = t).image G.comp = {e.symm t} := by
    ext u
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨?_, fun hu => ⟨m t, hm t, by rw [hu, Equiv.eq_symm_apply, he, hm]⟩⟩
    rintro ⟨i, hi, rfl⟩
    rw [Equiv.eq_symm_apply, he, hi]
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    cellMap_comp_oneX_add hsurj (fun c => by simp [← he, G.comp_next]) hF c, himg, sum_singleton,
    labelParity_eq_cellParity e he]

/-- The operator of a label commutes with that of a cell weight even at the label. -/
theorem commute_cellMap_labelOp {G : Diagram n} {lab : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (hm : ∀ t, lab (m t) = t) {t : Fin (l + 1)} {F : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) F)
    {c : Fin n × Fin n → ZMod 2} (hc : G.labelParity lab c t = 0) :
    Commute (G.cellMap m c) F := by
  have h := cellMap_comp_labelOp_add e he hm hF c
  rw [hc, zero_smul] at h
  rw [Commute, SemiconjBy, eq_neg_of_add_eq_zero_left h, ZModModule.neg_eq_self]

/-- Two operators with one anticommutator with a third commute in sum with it, in characteristic
two. -/
theorem commute_add_of_add_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {A F F' u : Module.End (ZMod 2) M} (h₁ : A * F + F * A = u) (h₂ : A * F' + F' * A = u) :
    Commute A (F + F') := by
  have h : A * F + F * A + (A * F' + F' * A) = 0 := by rw [h₁, h₂, ZModModule.add_self]
  rw [Commute, SemiconjBy, mul_add, add_mul, ← sub_eq_zero, ZModModule.sub_eq_add, ← h]
  abel

/-- An anticommutator that is a multiple of the variable moves one operator past another. -/
theorem comp_eq_add_aeval_of_add_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {A F u : Module.End (ZMod 2) M} {p : ZMod 2} (h : A * F + F * A = p • u) :
    F ∘ₗ A = A ∘ₗ F + Polynomial.aeval u (Polynomial.C p * Polynomial.X) := by
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, ← h,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← add_assoc, ZModModule.add_self, zero_add]

/-- The operators of two labels at which a cell weight has one parity commute in sum with it. -/
theorem commute_cellMap_labelOp_add {G : Diagram n} {lab : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (hm : ∀ t, lab (m t) = t) {t t' : Fin (l + 1)}
    {F F' : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) F)
    (hF' : IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t')) F')
    {c : Fin n × Fin n → ZMod 2} (hc : G.labelParity lab c t = G.labelParity lab c t') :
    Commute (G.cellMap m c) (F + F') := by
  have h := cellMap_comp_labelOp_add e he hm hF c
  rw [hc] at h
  exact commute_add_of_add_eq h (cellMap_comp_labelOp_add e he hm hF' c)

section Switch

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {d k : ℕ} {S S' : Diagram n} {j j' : Fin n} {μ : Fin n → Fin (l + 1 + 1)}
  {π : Fin (l + 1 + 1) → Fin (l + 1)}

/-- The parities after a switch of `O`s are the sums over the merged labels. -/
theorem IsOSwitch.labelParity_eq_sum (h : IsOSwitch S S' j j') (c : Fin n × Fin n → ZMod 2)
    (y : Fin (l + 1)) :
    S'.labelParity (π ∘ μ) c y = ∑ t with π t = y, S.labelParity μ c t := by
  unfold labelParity
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_add_distrib, h.2.1]
  simp only [Function.comp_apply, sum_ite_eq, mem_filter, mem_univ, true_and]

/-- The parities in clusters pull back along the merge of labels. -/
theorem IsOSwitch.clusterParity_eq (h : IsOSwitch S S' j j') (cl : Fin (l + 1) → Option (Fin q))
    (c : Fin n × Fin n → ZMod 2) :
    S.clusterParity μ (cl ∘ π) c = S'.clusterParity (π ∘ μ) cl c := by
  funext i
  simp only [clusterParity_apply, h.labelParity_eq_sum]
  rw [← sum_fiberwise_of_maps_to (g := π) (t := univ.filter fun y => cl y = some i)
    fun t ht => by simpa using ht]
  refine sum_congr rfl fun y hy => sum_congr ?_ fun _ _ => rfl
  rw [mem_filter] at hy
  ext t
  simp only [Function.comp_apply, mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun ht => ⟨by rw [ht]; exact hy.2, ht⟩⟩

/-- The cell of the column `j'` in the row of the `O` of `j` is odd exactly at the two labels. -/
theorem labelParity_single_switch (S : Diagram n) (ε : S.Component ≃ Fin (l + 1 + 1))
    (hε : ∀ c, ε (S.comp c) = μ c) (j j' : Fin n) (t : Fin (l + 1 + 1)) :
    S.labelParity μ (Pi.single (j', S.O j) 1) t =
      (if μ j' = t then 1 else 0) + if μ j = t then 1 else 0 := by
  have hlab : μ (S.X.symm (S.O j)) = μ j := by
    rw [← hε, ← hε]
    congr 1
    rw [← S.next_apply, S.comp_next]
  unfold labelParity
  rw [sum_eq_single (j', S.O j) (fun p _ hp => by rw [Pi.single_eq_of_ne hp, zero_mul])
    fun hp => absurd (mem_univ _) hp, Pi.single_eq_same, one_mul, hlab]

/-- The marks of a switch: of the two columns the first keeps its mark. -/
theorem exists_switchMarks (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    (hπ : Function.Surjective π) {j j' : Fin n} (hne : μ j ≠ μ j') (heq : π (μ j) = π (μ j')) :
    ∃ (mS : Fin (l + 1 + 1) → Fin n) (mS' : Fin (l + 1) → Fin n),
      (∀ t, μ (mS t) = t) ∧ (∀ y, π (μ (mS' y)) = y) ∧
      Set.range mS = insert j' (Set.range mS') ∧ j ∈ Set.range mS' ∧ j' ∉ Set.range mS' := by
  obtain ⟨m₀, hm₀⟩ := S.exists_marking ε hε
  set mS := Function.update (Function.update m₀ (μ j) j) (μ j') j' with hmS
  have hlab : ∀ t, μ (mS t) = t := fun t => by
    rcases eq_or_ne t (μ j') with rfl | h'
    · simp [mS]
    rcases eq_or_ne t (μ j) with rfl | h₁
    · simp [mS, Function.update_of_ne h']
    · simp [mS, Function.update_of_ne h', Function.update_of_ne h₁, hm₀]
  have hj' : mS (μ j') = j' := by simp [mS]
  have hj : mS (μ j) = j := by simp [mS, Function.update_of_ne hne]
  obtain ⟨E₀, hb, hE₀⟩ := exists_optionEquiv hπ hne heq
  have hne₀ : ∀ y, E₀.symm (some y) ≠ μ j' := fun y => (optionEquiv_symm_some hE₀ hb y).1
  refine ⟨mS, fun y => mS (E₀.symm (some y)), hlab, fun y => ?_, ?_,
    ⟨π (μ j), ?_⟩, fun ⟨y, hy⟩ => hne₀ y ?_⟩
  · rw [hlab]
    exact (optionEquiv_symm_some hE₀ hb y).2
  · ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    refine ⟨?_, fun hx => hx.elim (fun e => ⟨_, hj'.trans e.symm⟩) fun ⟨y, hy⟩ => ⟨_, hy⟩⟩
    rintro ⟨t, rfl⟩
    by_cases ht : t = μ j'
    · exact Or.inl (by rw [ht, hj'])
    · exact Or.inr ⟨π t, by rw [← hE₀ t ht, E₀.symm_apply_apply]⟩
  · show mS (E₀.symm (some (π (μ j)))) = j
    rw [← hE₀ _ hne, E₀.symm_apply_apply, hj]
  · have h := congrArg μ hy
    rwa [hlab] at h

/-- The maps of a switch with what the steps of a movie use of them. -/
theorem IsOSwitch.exists_movieMaps (h : IsOSwitch S S' j j') (ε : S.Component ≃ Fin (l + 1 + 1))
    (hε : ∀ c, ε (S.comp c) = μ c) (ε' : S'.Component ≃ Fin (l + 1))
    (hε' : ∀ c, ε' (S'.comp c) = π (μ c)) {mS : Fin (l + 1 + 1) → Fin n}
    {mS' : Fin (l + 1) → Fin n} (hm : Set.range mS = insert j' (Set.range mS'))
    (hj : j ∈ Set.range mS') (hj' : j' ∉ Set.range mS')
    {f : Fin (l + 1 + 1) → Module.End (ZMod 2) (S.collapsedHomology mS)}
    (hf : ∀ t, IsInduced S mS S mS (S.oneXOp (univ.filter fun c => μ c = t)) (f t))
    {g : Fin (l + 1) → Module.End (ZMod 2) (S'.collapsedHomology mS')}
    (hg : ∀ y, IsInduced S' mS' S' mS' (S'.oneXOp (univ.filter fun c => (π ∘ μ) c = y)) (g y)) :
    ∃ (F : S.collapsedHomology mS →ₗ[ZMod 2] S'.collapsedHomology mS')
      (E : S'.collapsedHomology mS' →ₗ[ZMod 2] S.collapsedHomology mS),
      F ∘ₗ S.collapsedVar mS = S'.collapsedVar mS' ∘ₗ F ∧
      E ∘ₗ S'.collapsedVar mS' = S.collapsedVar mS ∘ₗ E ∧
      F ∘ₗ E = 0 ∧ E ∘ₗ F = S.cellMap mS (Pi.single (j', S.O j) 1) ∧
      F ∘ₗ f (μ j') ∘ₗ E = S'.collapsedVar mS' ∧
      (∀ y, F ∘ₗ (∑ t with π t = y, f t) = g y ∘ₗ F ∧
        E ∘ₗ g y = (∑ t with π t = y, f t) ∘ₗ E) ∧
      ∀ c, F ∘ₗ S.cellMap mS c = S'.cellMap mS' c ∘ₗ F ∧
        E ∘ₗ S'.cellMap mS' c = S.cellMap mS c ∘ₗ E := by
  obtain ⟨F, E, hFv, hEv, hFE, hEF, hP, hD, hA⟩ := h.exists_saddleMaps hm hj hj'
  refine ⟨F, E, hFv, hEv, hFE, hEF, (hP (f (μ j')) ?_).1, fun y => ?_, hA⟩
  · rw [show S.comp j' = ε.symm (μ j') by rw [Equiv.eq_symm_apply, hε],
      ← S.filter_label_eq_columns ε hε]
    exact hf _
  · refine hD (univ.filter fun c => (π ∘ μ) c = y)
      (fun c => by simp [← hε', S'.comp_next]) _ _ ?_ (hg y)
    simp only [Function.comp_apply, oneXOp_filter_comp]
    exact isInduced_sum _ fun t _ => hf t

/-- The parities in the clusters after a join of two clusters. -/
theorem IsOSwitch.clusterParity_joinCluster (h : IsOSwitch S S' j j') {a : Fin (l + 1 + 1)}
    {cl : Fin (l + 1 + 1) → Option (Fin (q + 1))} {x : Fin (q + 1)} (hy : cl a ≠ some x)
    {cl' : Fin (l + 1) → Option (Fin q)} (hcl : ∀ t, cl' (π t) = joinCluster x (cl a) (cl t))
    (c : Fin n × Fin n → ZMod 2) (i : Fin q) :
    S'.clusterParity (π ∘ μ) cl' c i = S.clusterParity μ cl c (x.succAbove i) +
      if cl a = some (x.succAbove i) then S.clusterParity μ cl c x else 0 := by
  rw [← h.clusterParity_eq, clusterParity_apply, clusterParity_apply,
    clusterParity_apply, ← sum_filter_add_sum_filter_not
      (univ.filter fun t => (cl' ∘ π) t = some i) (fun t => cl t = some (x.succAbove i))]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, hcl]
    exact ⟨And.right, fun ht => ⟨by rw [ht, joinCluster_succAbove], ht⟩⟩
  · rw [← joinCluster_succAbove (x := x) (y := cl a) i]
    simp only [Function.comp_apply, hcl, joinCluster_eq_iff hy, Option.some.injEq,
      Fin.succAbove_ne x i]
    by_cases hya : cl a = some (x.succAbove i)
    · rw [if_pos hya]
      refine sum_congr ?_ fun _ _ => rfl
      ext t
      simp only [mem_filter, mem_univ, true_and, hya, and_true]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
      · tauto
      · refine ⟨by tauto, ?_⟩
        rw [h1]
        simp [(Fin.succAbove_ne x i).symm]
    · rw [if_neg hya]
      refine sum_eq_zero fun t ht => ?_
      simp only [mem_filter, mem_univ, true_and] at ht
      have := Ne.symm hya
      tauto

/-- **A merge of two clusters at a switch of `O`s.** -/
theorem IsOSwitch.levelMovieState_mergeClusters (h : IsOSwitch S S' j j')
    (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    (ε' : S'.Component ≃ Fin (l + 1)) (hε' : ∀ c, ε' (S'.comp c) = π (μ c))
    (hπ : Function.Surjective π) {mS : Fin (l + 1 + 1) → Fin n} {mS' : Fin (l + 1) → Fin n}
    (hmS : ∀ t, μ (mS t) = t) (hm : Set.range mS = insert j' (Set.range mS'))
    (hj : j ∈ Set.range mS') (hj' : j' ∉ Set.range mS') {a b : Fin (l + 1 + 1)}
    (hab : (a = μ j ∧ b = μ j') ∨ (a = μ j' ∧ b = μ j)) (hne : a ≠ b) (heq : π a = π b)
    {cl : Fin (l + 1 + 1) → Option (Fin (q + 1))} {x : Fin (q + 1)} (hx : cl b = some x)
    (hy : cl a ≠ some x) {cl' : Fin (l + 1) → Option (Fin q)}
    (hcl : ∀ t, cl' (π t) = joinCluster x (cl a) (cl t))
    (hs : LevelMovieState v₀ fK S μ mS cl d k) :
    LevelMovieState v₀ fK S' (π ∘ μ) mS' cl' d k := by
  intro g hg
  obtain ⟨f, hf⟩ := S.exists_labelOps ε hε mS
  obtain ⟨F, E, hFv, hEv, -, hEF, -, hD, hA⟩ := h.exists_movieMaps ε hε ε' hε' hm hj hj' hf hg
  obtain ⟨E₀, hb, hE₀⟩ := exists_optionEquiv hπ hne heq
  have ha : E₀.symm (some (π b)) = a := by
    rw [← heq, ← hE₀ a hne, E₀.symm_apply_apply]
  have hsum : ∀ y, (∑ t with π t = y, f t) =
      if y = π b then f (E₀.symm (some y)) + f b else f (E₀.symm (some y)) :=
    sum_filter_eq_of_optionEquiv hE₀ hb f
  have hπs : ∀ y, π (E₀.symm (some y)) = y := fun y => (optionEquiv_symm_some hE₀ hb y).2
  have hnone : E₀.symm none = b := by rw [← hb, E₀.symm_apply_apply]
  have hpar : ∀ t, S.labelParity μ (Pi.single (j', S.O j) 1) t =
      (if a = t then 1 else 0) + if b = t then 1 else 0 := fun t => by
    rw [S.labelParity_single_switch ε hε]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [add_comm _ _, rfl]
  have key := ((hs f hf).transport E₀ id (fun _ => rfl) LinearMap.id LinearMap.id rfl rfl rfl
    (f' := fun o => f (E₀.symm o)) (fun t => by simp) fun _ => rfl).mergeClusters
      (v' := S'.collapsedVar mS') (proj' := S'.clusterParity (π ∘ μ) cl') (π b)
      (by rw [hnone, hx]) (by rw [ha]; exact hy)
      (fun s t => commute_of_isInduced_oneXOp (hf _) (hf _)) (f' := g) id (fun c i => ?_)
      (A' := fun c => S'.cellMap mS' c) (Pi.single (j', S.O j) 1) (fun i => ?_) F E hFv hEv hEF
      (fun c => (hA c).2) (fun y hy => ?_) ?_ (fun y hy => ?_) ?_
  · convert key using 1
    funext y
    rw [ha, ← hcl, hπs]
  · rw [ha, id]
    exact h.clusterParity_joinCluster hy hcl c i
  · rw [ha, clusterParity_apply]
    simp only [hpar, sum_add_distrib, sum_ite_eq, mem_filter, mem_univ, true_and]
    rw [add_comm, hx]
    simp only [Option.some.injEq, eq_comm]
  · rw [(hD y).2, hsum, if_neg hy]
  · rw [(hD _).2, hsum, if_pos rfl, hnone]
  · refine commute_cellMap_labelOp ε hε hmS (hf _) ?_
    have h1 : E₀.symm (some y) ≠ a := fun e => hy (by rw [← hπs y, e, heq])
    have h2 : E₀.symm (some y) ≠ b := fun e => by simpa [hb] using congrArg E₀ e
    simp [hpar, h1.symm, h2.symm]
  · rw [ha, hnone]
    refine commute_cellMap_labelOp_add (m := mS) ε hε hmS (hf a) (hf b) ?_
    simp [hpar, hne, hne.symm]

/-- The cell of a switch has parity zero at every merged label. -/
theorem IsOSwitch.clusterParity_single_eq_zero (h : IsOSwitch S S' j j')
    (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    (heq : π (μ j) = π (μ j')) (cl : Fin (l + 1) → Option (Fin q)) :
    S.clusterParity μ (cl ∘ π) (Pi.single (j', S.O j) 1) = 0 := by
  funext i
  rw [h.clusterParity_eq, clusterParity_apply]
  refine sum_eq_zero fun y _ => ?_
  rw [h.labelParity_eq_sum]
  simp only [S.labelParity_single_switch ε hε, sum_add_distrib, sum_ite_eq, mem_filter, mem_univ,
    true_and, heq, CharTwo.add_self_eq_zero]

/-- **A merge within a cluster at a switch of `O`s.** -/
theorem IsOSwitch.levelMovieState_mergeWithin (h : IsOSwitch S S' j j')
    (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    (ε' : S'.Component ≃ Fin (l + 1)) (hε' : ∀ c, ε' (S'.comp c) = π (μ c))
    (hπ : Function.Surjective π) (hne : μ j ≠ μ j') (heq : π (μ j) = π (μ j'))
    {mS : Fin (l + 1 + 1) → Fin n} {mS' : Fin (l + 1) → Fin n}
    (hmS : ∀ t, μ (mS t) = t) (hm : Set.range mS = insert j' (Set.range mS'))
    (hj : j ∈ Set.range mS') (hj' : j' ∉ Set.range mS') {cl : Fin (l + 1) → Option (Fin q)}
    (hs : LevelMovieState v₀ fK S μ mS (cl ∘ π) d k) :
    LevelMovieState v₀ fK S' (π ∘ μ) mS' cl d (k + 1) := by
  intro g hg
  obtain ⟨f, hf⟩ := S.exists_labelOps ε hε mS
  obtain ⟨F, E, hFv, hEv, -, hEF, -, hD, hA⟩ := h.exists_movieMaps ε hε ε' hε' hm hj hj' hf hg
  obtain ⟨E₀, hb, hE₀⟩ := exists_optionEquiv hπ hne heq
  have ha : E₀.symm (some (π (μ j'))) = μ j := by
    rw [← heq, ← hE₀ _ hne, E₀.symm_apply_apply]
  have hnone : E₀.symm none = μ j' := by rw [← hb, E₀.symm_apply_apply]
  have key := ((hs f hf).transport E₀ id (fun _ => rfl) LinearMap.id LinearMap.id rfl rfl rfl
    (f' := fun o => f (E₀.symm o)) (fun t => by simp) fun _ => rfl).mergeWithin
      (v' := S'.collapsedVar mS') (proj' := S'.clusterParity (π ∘ μ) cl) (π (μ j'))
      (fun s t => commute_of_isInduced_oneXOp (hf _) (hf _)) (f' := g) id
      (fun c => h.clusterParity_eq cl c)
      (A' := fun c => S'.cellMap mS' c) F E hFv hEv (Pi.single (j', S.O j) 1)
      (h.clusterParity_single_eq_zero ε hε heq cl) hEF (fun c => (hA c).2) (fun y hy => ?_) ?_ ?_
      ?_ (fun y hy => ?_) ?_ (fun c => Polynomial.C (S.labelParity μ c (μ j')) * Polynomial.X)
      (fun c => ?_) (fun c => ⟨_, mul_comm _ _⟩) (fun c => (cellMap_comp_collapsedVar c).symm)
      (fun o => (comp_collapsedVar_of_isInduced_oneXOp (hf _)).symm)
  · convert key using 1
    funext y
    exact congrArg cl (optionEquiv_symm_some hE₀ hb y).2.symm
  · rw [(hD y).2, sum_filter_eq_of_optionEquiv hE₀ hb f, if_neg hy]
  · rw [(hD _).2, sum_filter_eq_of_optionEquiv hE₀ hb f, if_pos rfl, hnone]
  · rw [hnone]
    exact comp_self_eq_zero_of_isInduced_oneXOp (hf _)
  · rw [hnone]
    refine (add_comm _ _).trans ((cellMap_comp_labelOp_add (m := mS) ε hε hmS (hf _) _).trans ?_)
    simp [S.labelParity_single_switch ε hε, hne]
  · refine commute_cellMap_labelOp (m := mS) ε hε hmS (hf _) ?_
    have h1 : E₀.symm (some y) ≠ μ j := fun e => hy (by
      rw [← (optionEquiv_symm_some hE₀ hb y).2, e, heq])
    have h2 := (optionEquiv_symm_some hE₀ hb y).1
    simp [S.labelParity_single_switch ε hε, h1.symm, h2.symm]
  · rw [ha, hnone]
    refine commute_cellMap_labelOp_add (m := mS) ε hε hmS (hf _) (hf _) ?_
    simp [S.labelParity_single_switch ε hε, hne, hne.symm]
  · rw [hnone]
    exact comp_eq_add_aeval_of_add_eq
      (cellMap_comp_labelOp_add (m := mS) (F := f (μ j')) ε hε hmS (hf _) c)

/-- **A split at a switch of `O`s.** -/
theorem IsOSwitch.levelMovieState_split (h : IsOSwitch S S' j j')
    (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    (ε' : S'.Component ≃ Fin (l + 1)) (hε' : ∀ c, ε' (S'.comp c) = π (μ c))
    (hπ : Function.Surjective π) (hne : μ j ≠ μ j') (heq : π (μ j) = π (μ j'))
    {mS : Fin (l + 1 + 1) → Fin n} {mS' : Fin (l + 1) → Fin n}
    (hm : Set.range mS = insert j' (Set.range mS'))
    (hj : j ∈ Set.range mS') (hj' : j' ∉ Set.range mS') {cl : Fin (l + 1) → Option (Fin q)}
    (hs : LevelMovieState v₀ fK S' (π ∘ μ) mS' cl d k) :
    LevelMovieState v₀ fK S μ mS (cl ∘ π) d (k + 1) := by
  intro f hf
  obtain ⟨g, hg⟩ := S'.exists_labelOps (lab := π ∘ μ) ε' hε' mS'
  obtain ⟨F, E, hFv, hEv, hFE, -, hv, hD, hA⟩ := h.exists_movieMaps ε hε ε' hε' hm hj hj' hf hg
  obtain ⟨E₀, hb, hE₀⟩ := exists_optionEquiv hπ hne heq
  have hnone : E₀.symm none = μ j' := by rw [← hb, E₀.symm_apply_apply]
  have key := ((hs g hg).split (v' := S.collapsedVar mS) (π (μ j'))
    (fun s t => commute_of_isInduced_oneXOp (hg _) (hg _)) (f' := fun o => f (E₀.symm o))
    (fun s t => commute_of_isInduced_oneXOp (hf _) (hf _))
    (proj' := S.clusterParity μ (cl ∘ π)) id (fun c => (h.clusterParity_eq cl c).symm)
    (A' := fun c => S.cellMap mS c) E F hEv hFv hFE (by rw [hnone]; exact hv)
    (fun y hy => ?_) ?_ ?_ (fun c => (hA c).1) (fun c => (cellMap_comp_collapsedVar c).symm)
    fun o => (comp_collapsedVar_of_isInduced_oneXOp (hg _)).symm).transport E₀.symm id
      (proj' := S.clusterParity μ (cl ∘ π)) (v' := S.collapsedVar mS) (f' := f)
      (A' := fun c => S.cellMap mS c) (fun _ => rfl) LinearMap.id LinearMap.id rfl rfl rfl
      (fun _ => rfl) fun _ => rfl
  · convert key using 1
    funext t
    rw [Function.comp_apply, Equiv.symm_symm]
    by_cases ht : t = μ j'
    · rw [ht, hb, Option.getD_none]
    · rw [hE₀ t ht, Option.getD_some]
  · rw [← sum_filter_eq_of_optionEquiv hE₀ hb f y |>.trans (if_neg hy), (hD y).1]
  · rw [hnone, ← sum_filter_eq_of_optionEquiv hE₀ hb f (π (μ j')) |>.trans (if_pos rfl), (hD _).1]
  · rw [hnone]
    exact comp_self_eq_zero_of_isInduced_oneXOp (hf _)

end Switch

section Braid

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {d k : ℕ} {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin (l + 1 + 1)}
  {lab' : Fin n' → Fin (l + 1)} {π : Fin (l + 1 + 1) → Fin (l + 1)}

/-- The labels of a saddle are merged onto all labels. -/
theorem IsBraidSaddle.surjective_merge (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1 + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c) :
    Function.Surjective π := by
  obtain ⟨N, S, S', j, j', μ, ε, ε', -, -, hε', -⟩ := h.exists_isOSwitch e he e' he'
  intro y
  obtain ⟨c, hc⟩ := S'.comp_surjective (ε'.symm y)
  exact ⟨μ c, by rw [← hε', hc, ε'.apply_symm_apply]⟩

/-- **A merge of two clusters at a saddle between labelled braids.** -/
theorem IsBraidSaddle.levelMovieState_mergeClusters (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1 + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1 + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t) {a b : Fin (l + 1 + 1)}
    (hne : a ≠ b) (heq : π a = π b) {cl : Fin (l + 1 + 1) → Option (Fin (q + 1))} {x : Fin (q + 1)}
    (hx : cl b = some x) (hy : cl a ≠ some x) {cl' : Fin (l + 1) → Option (Fin q)}
    (hcl : ∀ t, cl' (π t) = joinCluster x (cl a) (cl t))
    (hs : LevelMovieState v₀ fK G lab m cl d k) :
    LevelMovieState v₀ fK G' lab' m' cl' d k := by
  obtain ⟨N, S, S', j, j', μ, ε, ε', hsw, hε, hε', hμ, hμπ, hG, hG'⟩ :=
    h.exists_isOSwitch e he e' he'
  have hπ := h.surjective_merge e he e' he'
  obtain ⟨mS, mS', hmS, hmS', hr, hj, hj'⟩ := exists_switchMarks ε hε hπ hμ hμπ
  have hab := eq_or_eq_of_map_eq hπ hne heq hμ hμπ
  have h1 := (levelEquiv_of_lMoveEquiv hG e he ε hε hm hmS).levelMovieState e he hs
  have h2 := hsw.levelMovieState_mergeClusters ε hε ε' hε' hπ hmS hr hj hj' hab hne heq hx hy hcl h1
  exact (levelEquiv_of_lMoveEquiv hG' e' he' ε' hε' hm' hmS').symm.levelMovieState ε' hε' h2

/-- **A merge within a cluster at a saddle between labelled braids.** -/
theorem IsBraidSaddle.levelMovieState_mergeWithin (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1 + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1 + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 1) → Option (Fin q)}
    (hs : LevelMovieState v₀ fK G lab m (cl ∘ π) d k) :
    LevelMovieState v₀ fK G' lab' m' cl d (k + 1) := by
  obtain ⟨N, S, S', j, j', μ, ε, ε', hsw, hε, hε', hμ, hμπ, hG, hG'⟩ :=
    h.exists_isOSwitch e he e' he'
  have hπ := h.surjective_merge e he e' he'
  obtain ⟨mS, mS', hmS, hmS', hr, hj, hj'⟩ := exists_switchMarks ε hε hπ hμ hμπ
  have h1 := (levelEquiv_of_lMoveEquiv hG e he ε hε hm hmS).levelMovieState e he hs
  have h2 := hsw.levelMovieState_mergeWithin ε hε ε' hε' hπ hμ hμπ hmS hr hj hj' h1
  exact (levelEquiv_of_lMoveEquiv hG' e' he' ε' hε' hm' hmS').symm.levelMovieState ε' hε' h2

/-- **A split, which is a reverse saddle, between labelled braids.** -/
theorem IsBraidSaddle.levelMovieState_split (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1 + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1 + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 1) → Option (Fin q)}
    (hs : LevelMovieState v₀ fK G' lab' m' cl d k) :
    LevelMovieState v₀ fK G lab m (cl ∘ π) d (k + 1) := by
  obtain ⟨N, S, S', j, j', μ, ε, ε', hsw, hε, hε', hμ, hμπ, hG, hG'⟩ :=
    h.exists_isOSwitch e he e' he'
  have hπ := h.surjective_merge e he e' he'
  obtain ⟨mS, mS', hmS, hmS', hr, hj, hj'⟩ := exists_switchMarks ε hε hπ hμ hμπ
  have h1 := (levelEquiv_of_lMoveEquiv hG' e' he' ε' hε' hm' hmS').levelMovieState e' he' hs
  have h2 := hsw.levelMovieState_split ε hε ε' hε' hπ hμ hμπ hr hj hj' h1
  exact (levelEquiv_of_lMoveEquiv hG e he ε hε hm hmS).symm.levelMovieState ε hε h2

end Braid

end Diagram

end Grid
