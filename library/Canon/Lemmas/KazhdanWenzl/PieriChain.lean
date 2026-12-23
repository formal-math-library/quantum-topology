import Canon.Lemmas.KazhdanWenzl.PieriLadder

/-!
# The idempotent of a chain of labels and its absorption on the last two factors

Let `P` be a Pieri system for `X` and `lc` a chain of labels
(`Canon/Lemmas/KazhdanWenzl/PieriLadder.lean`), with its ladder and the idempotents `z j` of the
tensor powers.

* `PieriSystem.comp_whiskerLeft_of_pred`: a morphism from the next object of the chain to
  `X ⊗ lpow X m` factors through `X ◁ z m` (the rule for `X ⊗ T m i`, on the left, is used
  here).
* `PieriSystem.chainIdem`: the idempotent `e` of `X ⊗ X` with `lastTwo e (𝟙_ C) = z 2`.
* `PieriSystem.lastTwo_comp_z`: `e` on the last two factors of `lpow X (j + 2)` absorbs
  `z (j + 2)`, for every `j`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {I : ℕ → Type}
  [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

namespace PieriSystem

omit [MonoidalLinear k C] in
/-- Let `i` be the only predecessor of `j`, and `u`, `s` an inclusion and a projection of
`T m i` for `lpow X m` such that every morphism from `T m i` to `lpow X m` is a multiple of `u`.
Then every morphism from `T (m + 1) j` to `X ⊗ lpow X m` is fixed by `X ◁ (s ≫ u)`. -/
theorem comp_whiskerLeft_of_pred (P : PieriSystem k X I edge) {m : ℕ} {i : I m} {j : I (m + 1)}
    (hpred : ∀ i', edge m i' j → i' = i) (u : P.T m i ⟶ lpow X m) (s : lpow X m ⟶ P.T m i)
    (hus : u ≫ s = 𝟙 (P.T m i)) (hu : ∀ v : P.T m i ⟶ lpow X m, ∃ d : k, v = d • u)
    (v : P.T (m + 1) j ⟶ X ⊗ lpow X m) : v ≫ X ◁ (s ≫ u) = v := by
  obtain ⟨D⟩ := P.nonempty_decomposition m
  have key : ∀ (i' : I m) (w : P.T (m + 1) j ⟶ X ⊗ P.T m i') (u' : P.T m i' ⟶ lpow X m),
      (w ≫ X ◁ u') ≫ X ◁ (s ≫ u) = w ≫ X ◁ u' := by
    intro i' w u'
    by_cases h : i' = i
    · subst h
      obtain ⟨d, rfl⟩ := hu u'
      rw [Category.assoc, ← whiskerLeft_comp, Linear.smul_comp, ← Category.assoc u s u, hus,
        Category.id_comp]
    · rw [P.eq_zero_of_not_edge_inclL (fun he => h (hpred i' he)) w, Limits.zero_comp,
        Limits.zero_comp]
  have hv : v = ∑ j₁, (v ≫ X ◁ D.π j₁) ≫ X ◁ D.ι j₁ := by
    calc v = v ≫ X ◁ 𝟙 (lpow X m) := by rw [whiskerLeft_id, Category.comp_id]
      _ = _ := by
          rw [← D.total, whiskerLeft_sum, Preadditive.comp_sum]
          simp only [whiskerLeft_comp, Category.assoc]
  calc v ≫ X ◁ (s ≫ u) = ∑ j₁, ((v ≫ X ◁ D.π j₁) ≫ X ◁ D.ι j₁) ≫ X ◁ (s ≫ u) := by
        conv_lhs => rw [hv]
        rw [Preadditive.sum_comp]
    _ = ∑ j₁, (v ≫ X ◁ D.π j₁) ≫ X ◁ D.ι j₁ := Finset.sum_congr rfl fun j₁ _ => key _ _ _
    _ = v := hv.symm

omit [MonoidalLinear k C] in
/-- Let `i` be the only predecessor of `j`, and `u`, `s` an inclusion and a projection of
`T m i` for `lpow X m` such that every morphism from `lpow X m` to `T m i` is a multiple of `s`.
Then every morphism from `X ⊗ lpow X m` to `T (m + 1) j` is fixed by `X ◁ (s ≫ u)`. -/
theorem whiskerLeft_comp_of_pred (P : PieriSystem k X I edge) {m : ℕ} {i : I m} {j : I (m + 1)}
    (hpred : ∀ i', edge m i' j → i' = i) (u : P.T m i ⟶ lpow X m) (s : lpow X m ⟶ P.T m i)
    (hus : u ≫ s = 𝟙 (P.T m i)) (hs : ∀ t : lpow X m ⟶ P.T m i, ∃ d : k, t = d • s)
    (t : X ⊗ lpow X m ⟶ P.T (m + 1) j) : X ◁ (s ≫ u) ≫ t = t := by
  obtain ⟨D⟩ := P.nonempty_decomposition m
  have key : ∀ (i' : I m) (w : X ⊗ P.T m i' ⟶ P.T (m + 1) j) (s' : lpow X m ⟶ P.T m i'),
      X ◁ (s ≫ u) ≫ X ◁ s' ≫ w = X ◁ s' ≫ w := by
    intro i' w s'
    by_cases h : i' = i
    · subst h
      obtain ⟨d, rfl⟩ := hs s'
      rw [← Category.assoc, ← whiskerLeft_comp, Linear.comp_smul, Category.assoc, hus,
        Category.comp_id]
    · rw [P.eq_zero_of_not_edge_projL (fun he => h (hpred i' he)) w, Limits.comp_zero,
        Limits.comp_zero]
  have ht : t = ∑ j₁, X ◁ D.π j₁ ≫ X ◁ D.ι j₁ ≫ t := by
    calc t = X ◁ 𝟙 (lpow X m) ≫ t := by rw [whiskerLeft_id, Category.id_comp]
      _ = _ := by
          rw [← D.total, whiskerLeft_sum, Preadditive.sum_comp]
          simp only [whiskerLeft_comp, Category.assoc]
  calc X ◁ (s ≫ u) ≫ t = ∑ j₁, X ◁ (s ≫ u) ≫ X ◁ D.π j₁ ≫ X ◁ D.ι j₁ ≫ t := by
        conv_lhs => rw [ht]
        rw [Preadditive.comp_sum]
    _ = ∑ j₁, X ◁ D.π j₁ ≫ X ◁ D.ι j₁ ≫ t := Finset.sum_congr rfl fun j₁ _ => key _ _ _
    _ = t := ht.symm

variable {M : ℕ∞}

/-- The idempotent of `X ⊗ X` of a chain of labels: the idempotent `z 2` of `(𝟙_ C ⊗ X) ⊗ X`,
carried over along the unit isomorphism. -/
noncomputable def chainIdem (P : PieriSystem k X I edge) (lc : LabelChain edge M) :
    X ⊗ X ⟶ X ⊗ X :=
  (λ_ X).inv ▷ X ≫ (P.ladder lc).z 2 ≫ (λ_ X).hom ▷ X

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of a chain of labels, placed on the last two factors of `lpow X 2`, is
`z 2`. -/
theorem lastTwo_chainIdem (P : PieriSystem k X I edge) (lc : LabelChain edge M) :
    lastTwo (P.chainIdem lc) (lpow X 0) = (P.ladder lc).z 2 := by
  have h : ∀ f : (𝟙_ C ⊗ X) ⊗ X ⟶ (𝟙_ C ⊗ X) ⊗ X,
      (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ((λ_ X).inv ▷ X ≫ f ≫ (λ_ X).hom ▷ X) ≫
        (α_ (𝟙_ C) X X).inv = f := by
    intro f
    monoidal
  exact h _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of a chain of labels is idempotent. -/
theorem chainIdem_comp (P : PieriSystem k X I edge) (lc : LabelChain edge M) :
    P.chainIdem lc ≫ P.chainIdem lc = P.chainIdem lc := by
  have h := (P.ladder lc).z_comp_z 2
  simp only [chainIdem, Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    reassoc_of% h]

/-- **Absorption.** The idempotent of a chain of labels, placed on the last two factors of
`lpow X (j + 2)`, absorbs the idempotent `z (j + 2)` of the chain, for every `j`. -/
theorem lastTwo_comp_z (P : PieriSystem k X I edge) (lc : LabelChain edge M) :
    ∀ j, lastTwo (P.chainIdem lc) (lpow X j) ≫ (P.ladder lc).z (j + 2) = (P.ladder lc).z (j + 2) ∧
      (P.ladder lc).z (j + 2) ≫ lastTwo (P.chainIdem lc) (lpow X j) = (P.ladder lc).z (j + 2)
  | 0 => by
    rw [P.lastTwo_chainIdem lc]
    exact ⟨(P.ladder lc).z_comp_z 2, (P.ladder lc).z_comp_z 2⟩
  | j + 1 => by
    by_cases hM : ((j + 1 + 2 : ℕ) : ℕ∞) ≤ M
    · obtain ⟨ih1, ih2⟩ := lastTwo_comp_z P lc j
      have hM' : ((j + 2 : ℕ) : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ (j + 2)) hM
      obtain ⟨hu, hs⟩ := P.exists_eq_smul_incl lc (j + 2) hM'
      have hpred : ∀ i', edge (j + 2) i' (lc.c (j + 2 + 1)) → i' = lc.c (j + 2) :=
        fun i' he => (lc.pred (j + 2) hM i').mp he
      have hus := (P.ladder lc).incl_proj (j + 2) hM'
      have hz := (P.ladder lc).z_of_le hM'
      have hσ := lastTwo_lpowSuccIso (P.chainIdem lc) j
      -- the inclusion is fixed by `e` on the last two factors
      have h1 : (P.ladder lc).incl (j + 1 + 2) ≫ lastTwo (P.chainIdem lc) (lpow X (j + 1)) =
          (P.ladder lc).incl (j + 1 + 2) := by
        have hv := P.comp_whiskerLeft_of_pred hpred _ _ hus hu
          ((P.ladder lc).incl (j + 1 + 2) ≫ (lpowSuccIso X (j + 2)).hom)
        rw [← hz] at hv
        rw [← cancel_mono (lpowSuccIso X (j + 2)).hom, Category.assoc, hσ, ← Category.assoc,
          ← hv, Category.assoc, Category.assoc, ← whiskerLeft_comp, ih2]
        simp only [Category.assoc]
      -- the projection is fixed by `e` on the last two factors
      have h2 : lastTwo (P.chainIdem lc) (lpow X (j + 1)) ≫ (P.ladder lc).proj (j + 1 + 2) =
          (P.ladder lc).proj (j + 1 + 2) := by
        have ht := P.whiskerLeft_comp_of_pred hpred _ _ hus hs
          ((lpowSuccIso X (j + 2)).inv ≫ (P.ladder lc).proj (j + 1 + 2))
        rw [← hz] at ht
        have hσ' : (lpowSuccIso X (j + 2)).inv ≫ lastTwo (P.chainIdem lc) (lpow X (j + 1)) =
            X ◁ lastTwo (P.chainIdem lc) (lpow X j) ≫ (lpowSuccIso X (j + 2)).inv := by
          rw [← cancel_mono (lpowSuccIso X (j + 2)).hom, Category.assoc, hσ,
            Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← cancel_epi (lpowSuccIso X (j + 2)).inv, ← Category.assoc, hσ', Category.assoc,
          ← ht, ← Category.assoc, ← whiskerLeft_comp, ih1]
      rw [(P.ladder lc).z_of_le hM]
      exact ⟨by rw [← Category.assoc, h2], by rw [Category.assoc, h1]⟩
    · rw [(P.ladder lc).z_of_not_le hM, Limits.comp_zero, Limits.zero_comp]
      exact ⟨rfl, rfl⟩

end PieriSystem

end KazhdanWenzl
