/-
Cluster families across a saddle between labelled braids.
-/
import Canon.Lemmas.Grid.Concordance.Invariance
import Canon.Lemmas.Grid.Concordance.Saddle
import Canon.Lemmas.Grid.Concordance.SaddleBlock
import Canon.Lemmas.Grid.ValidLabelling

/-!
# Saddles between labelled braids

Two grid diagrams whose labelled braids are, up to labelled Markov moves, two words that differ by
one letter in front, the labels of the first mapped by `π` to those of the second, are joined by
labelled grid moves to two diagrams with switched `X`s.  So a saddle carries cluster families,
and every property of their kind, from the one to the other.

* `Grid.Diagram.IsBraidSaddle`: the situation, the first diagram having one component more.
* `Grid.Diagram.IsBraidSaddle.exists_saddleDiagrams`, `Grid.Diagram.IsBraidSaddle.exists_isSwitch`:
  the two diagrams with switched `X`s.
* `Grid.Diagram.IsBraidSaddle.merge_clusters`, `Grid.Diagram.IsBraidSaddle.merge_within`,
  `Grid.Diagram.IsBraidSaddle.split`: the three kinds of saddles, with the levels.
* `Grid.Diagram.exists_familyMap_reindex`: other numbers of the components.
-/

open Finset Equiv

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'}

/-- A valid labelling is carried along a sequence of labelled moves. -/
theorem LMoveEquiv.exists_equiv {lab : Fin n → Fin l} {lab' : Fin n' → Fin l}
    (h : G.LMoveEquiv lab G' lab') (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c) :
    ∃ e' : G'.Component ≃ Fin l, ∀ c, e' (G'.comp c) = lab' c := by
  suffices H : ∀ D : (k : ℕ) × Diagram k × (Fin k → Fin l),
      Relation.ReflTransGen (LMove l) ⟨n, G, lab⟩ D →
        ∃ e' : D.2.1.Component ≃ Fin l, ∀ c, e' (D.2.1.comp c) = D.2.2 c from
    H ⟨n', G', lab'⟩ h
  intro D hD
  induction hD with
  | refl => exact ⟨e, he⟩
  | tail _ hBC ih =>
    obtain ⟨eB, heB⟩ := ih
    exact hBC.exists_equiv eB heB

/-- **Other numbers of the components** are a map of families. -/
theorem exists_familyMap_reindex (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) {l' : ℕ}
    (σ : Fin l' ≃ Fin l) : ∃ Φ, IsFamilyMap G G m (m ∘ σ) cl (cl ∘ σ) 0 Φ := by
  have hclu : numClusters (cl ∘ σ) = numClusters cl := by
    unfold numClusters
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ => ⟨σ.symm t, by simpa using ht⟩⟩
  refine ⟨fun v T => v (T.map σ.toEmbedding), ⟨fun _ _ => rfl, fun v u T => ?_, fun v L hl T => ?_,
    fun v e hd T => ?_, fun v L hv T => ?_⟩⟩
  · rw [familyDiff_map]
    rfl
  · simpa using hl (T.map σ.toEmbedding)
  · simpa [hclu] using hd (T.map σ.toEmbedding)
  · have hiff : IsTransversal (cl ∘ σ) T ↔ IsTransversal cl (T.map σ.toEmbedding) := by
      rw [isTransversal_iff, isTransversal_iff]
      simp only [Finset.filter_map, Finset.card_map, Function.comp_def, Equiv.coe_toEmbedding]
      exact σ.forall_congr fun _ => Iff.rfl
    rw [hiff]
    exact hv.topCoeff_eq _

variable {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}

section Label

variable {G' : Diagram n} {lab : Fin n → Fin (l + 1)} {π : Fin (l + 1) → Fin l}

/-- A map onto one number fewer identifies two numbers, and away from either of the two it is
bijective. -/
private theorem exists_equiv_comp_succAbove (hπ : Function.Surjective π) {p q : Fin (l + 1)}
    (hpq : p ≠ q) (hπpq : π p = π q) :
    ∃ (a : Fin l) (σ : Fin l ≃ Fin l), q.succAbove a = p ∧ ∀ t, σ t = π (q.succAbove t) := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hpq
  have hs : Function.Surjective (π ∘ q.succAbove) := fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    rcases eq_or_ne x q with rfl | hx
    · exact ⟨a, by rw [Function.comp_apply, ha, hπpq]⟩
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hx
      exact ⟨t, rfl⟩
  exact ⟨a, Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 hs, hs⟩, ha, fun _ => rfl⟩

variable (ε' : G'.Component ≃ Fin l) (hε' : ∀ c, ε' (G'.comp c) = π (lab c))
include ε' hε'

/-- A valid labelling takes every label. -/
private theorem surjective_of_label : Function.Surjective π := fun t => by
  obtain ⟨c, hc⟩ := G'.exists_label_eq (lab := π ∘ lab) ε' hε' t
  exact ⟨lab c, hc⟩

/-- **A saddle that joins two clusters**, for labelled diagrams with switched `X`s. -/
theorem IsSwitch.merge_clusters_label (h : IsSwitch G G') (hP : IsFamilyKind P)
    {m : Fin (l + 1) → Fin n}
    (hm : ∀ t, lab (m t) = t) {cl : Fin (l + 1) → ℕ} {cl' : Fin l → ℕ} {L : ℤ}
    {p q : Fin (l + 1)} (hπpq : π p = π q) (hne : cl p ≠ cl q)
    (hcl : ∀ t, cl' (π t) = if cl t = cl q then cl p else cl t)
    (hF : P G m cl L) :
    ∃ m' : Fin l → Fin n, (∀ t, π (lab (m' t)) = t) ∧ P G' m' cl' (L - 1) := by
  obtain ⟨a, σ, rfl, hσ⟩ := exists_equiv_comp_succAbove (surjective_of_label ε' hε')
    (fun e => hne (by rw [e])) hπpq
  have hab : G'.comp (m (q.succAbove a)) = G'.comp (m q) :=
    ε'.injective (by rw [hε', hε', hm, hm, hπpq])
  refine ⟨(m ∘ q.succAbove) ∘ σ.symm, fun t => ?_, ?_⟩
  · simp only [Function.comp_apply, hm, ← hσ, Equiv.apply_symm_apply]
  · obtain ⟨Φ, hΦ⟩ := h.exists_familyMap_merge_clusters (cl := cl) a q hab hne
    obtain ⟨Ψ, hΨ⟩ := exists_familyMap_reindex G' (m ∘ q.succAbove)
      (fun t => if cl (q.succAbove t) = cl q then cl (q.succAbove a) else cl (q.succAbove t))
      σ.symm
    convert hP.map hΨ (hP.map hΦ hF) using 1
    swap
    · ring
    funext t
    have h1 := hcl (q.succAbove (σ.symm t))
    rwa [← hσ, Equiv.apply_symm_apply] at h1

/-- **A saddle that joins two components of one cluster**, for labelled diagrams with switched
`X`s. -/
theorem IsSwitch.merge_within_label (h : IsSwitch G G') (hP : IsFamilyKind P)
    {m : Fin (l + 1) → Fin n}
    (hm : ∀ t, lab (m t) = t) {cl : Fin l → ℕ} {L : ℤ}
    (hF : P G m (cl ∘ π) L) :
    ∃ m' : Fin l → Fin n, (∀ t, π (lab (m' t)) = t) ∧ P G' m' cl L := by
  obtain ⟨p, q, hpq, hπpq⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by simp)
  obtain ⟨a, σ, rfl, hσ⟩ := exists_equiv_comp_succAbove (surjective_of_label ε' hε') hpq hπpq
  refine ⟨(m ∘ q.succAbove) ∘ σ.symm, fun t => ?_, ?_⟩
  · simp only [Function.comp_apply, hm, ← hσ, Equiv.apply_symm_apply]
  · obtain ⟨Φ, hΦ⟩ :=
      h.exists_familyMap_merge_within (m := m) (cl := cl ∘ π) a q (congrArg cl hπpq)
    obtain ⟨Ψ, hΨ⟩ := exists_familyMap_reindex G' (m ∘ q.succAbove) ((cl ∘ π) ∘ q.succAbove) σ.symm
    convert hP.map hΨ (hP.map hΦ hF) using 1
    swap
    · ring
    funext t
    simp only [Function.comp_apply, ← hσ, Equiv.apply_symm_apply]

/-- **A saddle that splits a component**, for labelled diagrams with switched `X`s and every
marking of the second by the labels. -/
theorem IsSwitch.split_label (h : IsSwitch G G') (hP : IsFamilyKind P)
    {m : Fin (l + 1) → Fin n}
    (hm : ∀ t, lab (m t) = t) {cl : Fin l → ℕ} {L : ℤ}
    (hF : ∀ m' : Fin l → Fin n, (∀ t, π (lab (m' t)) = t) → P G' m' cl L) :
    P G m (cl ∘ π) (L + 1) := by
  obtain ⟨p, q, hpq, hπpq⟩ := Fintype.exists_ne_map_eq_of_card_lt π (by simp)
  obtain ⟨a, σ, rfl, hσ⟩ := exists_equiv_comp_succAbove (surjective_of_label ε' hε') hpq hπpq
  have hab : G'.comp (m (q.succAbove a)) = G'.comp (m q) :=
    ε'.injective (by rw [hε', hε', hm, hm, hπpq])
  obtain ⟨Ψ, hΨ⟩ := exists_familyMap_reindex G' ((m ∘ q.succAbove) ∘ σ.symm) cl σ
  have hF' := hP.map hΨ (hF ((m ∘ q.succAbove) ∘ σ.symm) fun t => by
    simp only [Function.comp_apply, hm, ← hσ, Equiv.apply_symm_apply])
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, add_zero] at hF'
  obtain ⟨Φ, hΦ⟩ := h.exists_familyMap_split (m := m) (cl := cl ∘ σ) a q hab
  convert hP.map hΦ hF' using 1
  funext t
  rcases eq_or_ne t q with rfl | ht
  · simp only [Fin.insertNth_apply_same, Function.comp_apply, hσ, hπpq]
  · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ht
    simp only [Fin.insertNth_apply_succAbove, Function.comp_apply, hσ]

end Label

/-- The labelled braids of the two labelled diagrams are, up to labelled Markov moves, two words
that differ by one letter in front, the labels of the first mapped by `π`. -/
def IsBraidSaddle (G : Diagram n) (lab : Fin n → Fin (l + 1)) (G' : Diagram n')
    (lab' : Fin n' → Fin l) (π : Fin (l + 1) → Fin l) : Prop :=
  ∃ (s : ℕ) (w w' : List (Fin (s - 1) × Bool)) (i : Fin (s - 1)) (b : Bool)
    (f : Fin s → Fin (l + 1)),
    (w' = (i, b) :: w ∨ w = (i, b) :: w') ∧ (∀ k, f (Braid.strandPerm w k) = f k) ∧
      (∀ k, π (f (Braid.strandPerm w' k)) = π (f k)) ∧
      Braid.LMarkovEquiv
        (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
          (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin (l + 1)))
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), f⟩ ∧
      Braid.LMarkovEquiv
        (⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord),
          G'.strandLabel lab'⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w'), π ∘ f⟩

/-- **The two diagrams of a saddle between labelled braids**: the same `O`s, the `X`s switched in
two adjacent columns, and in the first the segments between the `O` and the `X` of the two columns
apart from each other. -/
theorem IsBraidSaddle.exists_saddleDiagrams {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin l}
    {π : Fin (l + 1) → Fin l} (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c) :
    ∃ (N : ℕ) (H H' : Diagram N) (μ : Fin N → Fin (l + 1)) (j j' : Fin N)
      (ε : H.Component ≃ Fin (l + 1)) (ε' : H'.Component ≃ Fin l), (j : ℕ) + 1 = j' ∧
      H'.O = H.O ∧ H'.X = H.X * Equiv.swap j j' ∧
      ((H.O j < H.X j ∧ H.X j < H.X j' ∧ H.X j' < H.O j') ∨
        (H.O j' < H.X j' ∧ H.X j' < H.X j ∧ H.X j < H.O j)) ∧
      (∀ c, ε (H.comp c) = μ c) ∧ (∀ c, ε' (H'.comp c) = π (μ c)) ∧
      G.LMoveEquiv lab H μ ∧ G'.LMoveEquiv lab' H' (π ∘ μ) := by
  obtain ⟨s, w, w', i, b, f, hw, hf, hf', hG, hG'⟩ := h
  have hi : π (f ⟨i, by omega⟩) = π (f ⟨i + 1, by omega⟩) := by
    have hadj : Braid.BraidGroup.adjSwap s i ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ := by
      simp [Braid.BraidGroup.adjSwap]
    rcases hw with rfl | rfl
    · have h1 := hf' ⟨i + 1, by omega⟩
      rw [Braid.strandPerm_cons, Equiv.Perm.mul_apply, hf, hadj] at h1
      exact h1
    · have h1 := hf ⟨i + 1, by omega⟩
      rw [Braid.strandPerm_cons, Equiv.Perm.mul_apply, hadj] at h1
      rw [← hf' ⟨i, by omega⟩, h1]
  obtain ⟨b', hword⟩ : ∃ b', Braid.BraidGroup.mk s (FreeGroup.mk w') =
      Braid.BraidGroup.mk s (FreeGroup.mk ((i, b') :: w)) := by
    rcases hw with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨!b, congrArg _ (Quot.sound FreeGroup.Red.Step.cons_not_rev).symm⟩
  obtain ⟨N, H, H', μ, j, j', hj, hO, hX, hord, hμ, hμ', hσ, hσ'⟩ :=
    exists_saddleBlock π w f hf i b' hi
  have hlab : ∀ c, lab (G.next c) = lab c := fun c => by rw [← he, ← he, comp_next]
  have hlab' : ∀ c, lab' (G'.next c) = lab' c := fun c => by rw [← he', ← he', comp_next]
  have hm : G.LMoveEquiv lab H μ :=
    G.lMoveEquiv_of_lMarkovEquiv H lab μ hlab hμ (by rw [hσ]; exact hG)
  have hm' : G'.LMoveEquiv lab' H' (π ∘ μ) :=
    G'.lMoveEquiv_of_lMarkovEquiv H' lab' (π ∘ μ) hlab' hμ' (by rw [hσ', ← hword]; exact hG')
  obtain ⟨ε, hε⟩ := hm.exists_equiv e he
  obtain ⟨ε', hε'⟩ := hm'.exists_equiv e' he'
  refine ⟨N, H, H', μ, j, j', ε, ε', hj, hO, hX, ?_, hε, hε', hm, hm'⟩
  cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hord
  · exact Or.inr ⟨hord.1, Fin.lt_def.2 (by omega), hord.2.2⟩
  · exact Or.inl ⟨hord.1, Fin.lt_def.2 (by omega), hord.2.2⟩

/-- **The two diagrams with switched `X`s of a saddle between labelled braids.** -/
theorem IsBraidSaddle.exists_isSwitch {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin l}
    {π : Fin (l + 1) → Fin l} (h : IsBraidSaddle G lab G' lab' π)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c) :
    ∃ (N : ℕ) (H H' : Diagram N) (μ : Fin N → Fin (l + 1)) (ε : H.Component ≃ Fin (l + 1))
      (ε' : H'.Component ≃ Fin l), (∀ c, ε (H.comp c) = μ c) ∧
      (∀ c, ε' (H'.comp c) = π (μ c)) ∧ IsSwitch H H' ∧
      G.LMoveEquiv lab H μ ∧ G'.LMoveEquiv lab' H' (π ∘ μ) := by
  obtain ⟨N, H, H', μ, j, j', ε, ε', hj, hO, hX, -, hε, hε', hm, hm'⟩ :=
    h.exists_saddleDiagrams e he e' he'
  refine ⟨N, H, H', μ, ε, ε', hε, hε', ⟨hO, ⟨j, j', hj, hX⟩, ?_⟩, hm, hm'⟩
  rw [Fintype.card_congr ε, Fintype.card_congr ε', Fintype.card_fin, Fintype.card_fin]

section Steps

variable {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin l} {π : Fin (l + 1) → Fin l}

/-- **A saddle between labelled braids that joins two clusters** lowers the level by one. -/
theorem IsBraidSaddle.merge_clusters (h : IsBraidSaddle G lab G' lab' π) (hP : IsFamilyKind P)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin l → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 1) → ℕ} {cl' : Fin l → ℕ} {L : ℤ} {p q : Fin (l + 1)} (hπpq : π p = π q)
    (hne : cl p ≠ cl q) (hcl : ∀ t, cl' (π t) = if cl t = cl q then cl p else cl t)
    (hF : P G m cl L) : P G' m' cl' (L - 1) := by
  obtain ⟨N, H, H', μ, ε, ε', hε, hε', hsw, hG, hG'⟩ := h.exists_isSwitch e he e' he'
  obtain ⟨m₀, hm₀⟩ := H.exists_marking ε hε
  obtain ⟨m₁, hm₁, hF₁⟩ := hsw.merge_clusters_label ε' hε' hP hm₀ hπpq hne hcl
    ((hP.lMove hG e he hm hm₀ cl L).1 hF)
  exact (hP.lMove hG' e' he' hm' hm₁ cl' (L - 1)).2 hF₁

/-- **A saddle between labelled braids that joins two components of one cluster** keeps the
level. -/
theorem IsBraidSaddle.merge_within (h : IsBraidSaddle G lab G' lab' π) (hP : IsFamilyKind P)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin l → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin l → ℕ} {L : ℤ}
    (hF : P G m (cl ∘ π) L) : P G' m' cl L := by
  obtain ⟨N, H, H', μ, ε, ε', hε, hε', hsw, hG, hG'⟩ := h.exists_isSwitch e he e' he'
  obtain ⟨m₀, hm₀⟩ := H.exists_marking ε hε
  obtain ⟨m₁, hm₁, hF₁⟩ := hsw.merge_within_label ε' hε' hP hm₀
    ((hP.lMove hG e he hm hm₀ _ L).1 hF)
  exact (hP.lMove hG' e' he' hm' hm₁ cl L).2 hF₁

/-- **A saddle between labelled braids that splits a component** raises the level by one. -/
theorem IsBraidSaddle.split (h : IsBraidSaddle G lab G' lab' π) (hP : IsFamilyKind P)
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin l) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1) → Fin n} (hm : ∀ t, lab (m t) = t)
    {m' : Fin l → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin l → ℕ} {L : ℤ}
    (hF : P G' m' cl L) : P G m (cl ∘ π) (L + 1) := by
  obtain ⟨N, H, H', μ, ε, ε', hε, hε', hsw, hG, hG'⟩ := h.exists_isSwitch e he e' he'
  obtain ⟨m₀, hm₀⟩ := H.exists_marking ε hε
  exact (hP.lMove hG e he hm hm₀ _ (L + 1)).2 (hsw.split_label ε' hε' hP hm₀
    fun m₁ hm₁ => (hP.lMove hG' e' he' hm' hm₁ cl L).1 hF)

end Steps

end Diagram

end Grid
