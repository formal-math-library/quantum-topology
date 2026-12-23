import Canon.Lemmas.FurtherTheory.LinkAugmentation.Gauge

/-!
# Augmentations of conjugate braids

Whether a link has an augmentation with given variables depends only on the braid of the word, and
does not change when the word is turned.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv

variable {K : Type*} [Field K] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {lam μ : Fin n → Kˣ} {Q : Kˣ}

theorem IsConstant.comp_wordPerm (h : IsConstant w lam μ) :
    lam ∘ wordPerm w = lam ∧ μ ∘ wordPerm w = μ :=
  ⟨funext fun i => (h _ i (Perm.sameCycle_apply_left.2 (.refl _ _))).1,
    funext fun i => (h _ i (Perm.sameCycle_apply_left.2 (.refl _ _))).2⟩

/-- In the equations the longitudes of the strands can be any tuple with the longitudes of the
components as its products. -/
theorem exists_augments_iff (h : IsConstant w lam μ) {c : Fin n → Kˣ}
    (hc : ∀ x, ∏ i with SameComponent w x i, c i = componentLongitude w lam μ Q x) :
    (∃ a, Augments w lam μ Q a) ↔ ∃ a, Solves w c μ Q a := by
  have hl : ∀ x, ∏ i with SameComponent w x i, linkLongitude w lam μ Q i =
      ∏ i with SameComponent w x i, c i := fun x => by
    rw [hc, prod_linkLongitude h]
  simp only [augments_iff_solves h.comp_wordPerm.2]
  exact ⟨exists_solves_of_prod_eq hl, exists_solves_of_prod_eq fun x => (hl x).symm⟩

/-- The condition depends only on the braid of the word. -/
theorem exists_augments_of_mk_eq {w' : List (Fin (n - 1) × Bool)} (h : IsConstant w lam μ)
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (∃ a, Augments w lam μ Q a) ↔ ∃ a, Augments w' lam μ Q a := by
  have hs : ∀ i j, SameComponent w i j ↔ SameComponent w' i j := fun i j => by
    rw [SameComponent, hw]
  have hl : ∀ x, componentLongitude w' lam μ Q x = componentLongitude w lam μ Q x := fun x => by
    simp only [componentLongitude, componentWrithe, hs, Braid.weightedExponent_congr _ hw]
  have h' : IsConstant w' lam μ := fun i j hij => h i j ((hs i j).2 hij)
  have hS : ∀ c a, Solves w c μ Q a ↔ Solves w' c μ Q a := fun c a => by
    simp only [Solves, leftVal, rightVal, (homologyMatrices_eq_of_mk_eq hw).1,
      (homologyMatrices_eq_of_mk_eq hw).2]
  rw [exists_augments_iff h (prod_linkLongitude h Q),
    exists_augments_iff h' (c := linkLongitude w lam μ Q) fun x => ?_]
  · simp only [hS]
  · rw [hl, ← prod_linkLongitude h]
    simp only [hs]

/-- The components of the closures of `w₁ w₂` and `w₂ w₁`. -/
theorem sameComponent_append_comm (w₁ w₂ : List (Fin (n - 1) × Bool)) (x y : Fin n) :
    SameComponent (w₂ ++ w₁) x y ↔ SameComponent (w₁ ++ w₂) (wordPerm w₁ x) (wordPerm w₁ y) := by
  have h : wordPerm (w₁ ++ w₂) = wordPerm w₁ * wordPerm (w₂ ++ w₁) * (wordPerm w₁)⁻¹ := by
    rw [wordPerm_append, wordPerm_append]
    group
  rw [SameComponent, SameComponent, ← wordPerm, ← wordPerm, h, Perm.sameCycle_conj]
  simp

theorem componentLongitude_append_comm (w₁ w₂ : List (Fin (n - 1) × Bool)) (x : Fin n) :
    componentLongitude (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) Q x =
      componentLongitude (w₁ ++ w₂) lam μ Q (wordPerm w₁ x) := by
  have h : componentWrithe (w₂ ++ w₁) x = componentWrithe (w₁ ++ w₂) (wordPerm w₁ x) := by
    refine (Braid.weightedExponent_append_comm _ w₁ w₂ _ _ (fun k => ?_) fun k => ?_).symm
    · rw [strandPerm_eq]
      exact decide_eq_decide.2 Perm.sameCycle_symm_apply_right
    · rw [strandPerm_eq, decide_eq_decide, sameComponent_append_comm]
      simp
  have h' : Nat.card {j // SameComponent (w₂ ++ w₁) x j} =
      Nat.card {j // SameComponent (w₁ ++ w₂) (wordPerm w₁ x) j} :=
    Nat.card_congr ((wordPerm w₁).subtypeEquiv fun j => sameComponent_append_comm w₁ w₂ x j)
  simp only [componentLongitude, h, h', Function.comp_apply]

theorem exists_augments_turned {w₁ w₂ : List (Fin (n - 1) × Bool)}
    (h : IsConstant (w₁ ++ w₂) lam μ) (ha : ∃ a, Augments (w₁ ++ w₂) lam μ Q a) :
    IsConstant (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) ∧
      ∃ a, Augments (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) Q a := by
  have h' : IsConstant (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) := fun i j hij =>
    h _ _ ((sameComponent_append_comm _ _ _ _).1 hij)
  obtain ⟨a, ha⟩ := (exists_augments_iff h (prod_linkLongitude h Q)).1 ha
  refine ⟨h', (exists_augments_iff h' fun x => ?_).2 ⟨_, ha.rotate h.comp_wordPerm.2⟩⟩
  rw [componentLongitude_append_comm, ← prod_linkLongitude h]
  exact Finset.prod_equiv (wordPerm w₁) (fun i => by
    rw [Finset.mem_filter_univ, Finset.mem_filter_univ, sameComponent_append_comm]) fun _ _ => rfl

/-- The condition does not change when a word is turned. -/
theorem exists_augments_append_comm_iff {w₁ w₂ : List (Fin (n - 1) × Bool)}
    (h : IsConstant (w₁ ++ w₂) lam μ) : (∃ a, Augments (w₁ ++ w₂) lam μ Q a) ↔
      ∃ a, Augments (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) Q a := by
  have h' : IsConstant (w₂ ++ w₁) (lam ∘ wordPerm w₁) (μ ∘ wordPerm w₁) := fun i j hij =>
    h _ _ ((sameComponent_append_comm _ _ _ _).1 hij)
  refine ⟨fun ha => (exists_augments_turned h ha).2, fun ha => ?_⟩
  have := (exists_augments_turned h' ha).2
  rwa [Function.comp_assoc, Function.comp_assoc, ← Perm.coe_mul, ← wordPerm_append,
    h.comp_wordPerm.1, h.comp_wordPerm.2] at this

end FurtherTheory.LinkAugmentation
