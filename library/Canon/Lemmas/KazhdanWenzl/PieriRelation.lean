import Canon.Lemmas.KazhdanWenzl.PieriChain

/-!
# The relation on the threefold tensor power for the idempotent of a chain of labels

Let `P` be a Pieri system for `X` and `lc` a chain of labels that reaches the level `2`. The
idempotent `e = P.chainIdem lc` of `X ⊗ X` splits through `T 2 (c 2)`; the object
`T 3 (h 2)` is a direct summand of `T 2 (c 2) ⊗ X` and of `X ⊗ T 2 (c 2)`, and the complement is
`T 3 (c 3)` on both sides (or zero, if the chain stops at the level `2`), which occurs once in
the threefold tensor power. So the relation of `Canon/Lemmas/KazhdanWenzl/Relation.lean` holds:

* `PieriSystem.exists_scalar_chainIdem`: there is a scalar `τ` with `P Q P - τ P = Q P Q - τ Q`
  for `P = e ▷ X` and `Q = α (X ◁ e) α⁻¹`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {I : ℕ → Type}
  [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop} {M : ℕ∞}

namespace PieriSystem

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The complement of `T (j + 1) (h j)` in `X ⊗ T j (c j)` is `T (j + 1) (c (j + 1))`, if the chain
reaches the level `j + 1`. -/
theorem sub_projL_inclL (P : PieriSystem k X I edge) (lc : LabelChain edge M) {j : ℕ}
    (hj1 : 1 ≤ j) (hj' : ((j + 1 : ℕ) : ℕ∞) ≤ M) :
    𝟙 (X ⊗ P.T j (lc.c j)) - P.projL (lc.c j) (lc.h j) ≫ P.inclL (lc.c j) (lc.h j) =
      P.projL (lc.c j) (lc.c (j + 1)) ≫ P.inclL (lc.c j) (lc.c (j + 1)) := by
  classical
  have hj : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj'
  rw [sub_eq_iff_eq_add, ← P.sum_projL_inclL (lc.c j)]
  refine Finset.sum_eq_add (lc.c (j + 1)) (lc.h j) (lc.h_ne j hj1 hj').symm (fun i _ hi => ?_)
    (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h
  rw [P.projL_eq_zero _ _ fun he => ?_, Limits.zero_comp]
  rcases (lc.succ j hj1 hj i).mp he with h | h
  · exact hi.1 h.1
  · exact hi.2 h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- If the chain stops at the level `j`, then `X ⊗ T j (c j)` is `T (j + 1) (h j)`. -/
theorem projL_inclL_of_top (P : PieriSystem k X I edge) (lc : LabelChain edge M) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : (j : ℕ∞) = M) :
    P.projL (lc.c j) (lc.h j) ≫ P.inclL (lc.c j) (lc.h j) = 𝟙 (X ⊗ P.T j (lc.c j)) := by
  classical
  rw [← P.sum_projL_inclL (lc.c j)]
  symm
  refine Finset.sum_eq_single (lc.h j) (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h
  rw [P.projL_eq_zero _ _ fun he => ?_, Limits.zero_comp]
  rcases (lc.succ j hj1 hjM.le i).mp he with h | h
  · have h2 := h.2
    rw [← hjM] at h2
    exact absurd (by exact_mod_cast h2 : j + 1 ≤ j) (Nat.not_succ_le_self j)
  · exact hi h

/-- **The relation for the idempotent of a chain of labels.** If the chain reaches the level
`2`, the two copies `P = e ▷ X` and `Q = α (X ◁ e) α⁻¹` of its idempotent `e` on `(X ⊗ X) ⊗ X`
satisfy `P Q P - τ P = Q P Q - τ Q` for a scalar `τ`. -/
theorem exists_scalar_chainIdem (P : PieriSystem k X I edge) (lc : LabelChain edge M)
    (hM : 2 ≤ M) :
    ∃ τ : k,
      P.chainIdem lc ▷ X ≫ ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) ≫
          P.chainIdem lc ▷ X - τ • P.chainIdem lc ▷ X =
        ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) ≫ P.chainIdem lc ▷ X ≫
          ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) -
            τ • ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) := by
  have h2 : ((2 : ℕ) : ℕ∞) ≤ M := by exact_mod_cast hM
  -- the splitting of `e` through `T 2 (c 2)`
  let i : P.T 2 (lc.c 2) ⟶ X ⊗ X := (P.ladder lc).incl 2 ≫ (λ_ X).hom ▷ X
  let r : X ⊗ X ⟶ P.T 2 (lc.c 2) := (λ_ X).inv ▷ X ≫ (P.ladder lc).proj 2
  have hir : i ≫ r = 𝟙 (P.T 2 (lc.c 2)) := by
    have h := (P.ladder lc).incl_proj 2 h2
    change ((P.ladder lc).incl 2 ≫ (λ_ X).hom ▷ X) ≫ (λ_ X).inv ▷ X ≫ (P.ladder lc).proj 2 = _
    rw [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    exact h
  have he : P.chainIdem lc = r ≫ i := by
    change (λ_ X).inv ▷ X ≫ (P.ladder lc).z 2 ≫ (λ_ X).hom ▷ X =
      ((λ_ X).inv ▷ X ≫ (P.ladder lc).proj 2) ≫ (P.ladder lc).incl 2 ≫ (λ_ X).hom ▷ X
    rw [(P.ladder lc).z_of_le h2]
    simp only [Category.assoc]
  -- the summand `T 3 (h 2)` on both sides
  have hedge : edge 2 (lc.c 2) (lc.h 2) := (lc.succ 2 (by norm_num) h2 (lc.h 2)).mpr (Or.inr rfl)
  have hab := P.inclR_projR (lc.c 2) (lc.h 2) hedge
  have hcd := P.inclL_projL (lc.c 2) (lc.h 2) hedge
  -- the two complements give the same idempotent
  have hZ : r ▷ X ≫ (𝟙 _ - P.projR (lc.c 2) (lc.h 2) ≫ P.inclR (lc.c 2) (lc.h 2)) ≫ i ▷ X =
      (α_ X X X).hom ≫ X ◁ r ≫
        (𝟙 _ - P.projL (lc.c 2) (lc.h 2) ≫ P.inclL (lc.c 2) (lc.h 2)) ≫ X ◁ i ≫
          (α_ X X X).inv := by
    by_cases h3 : ((2 + 1 : ℕ) : ℕ∞) ≤ M
    · -- both are the idempotent through `T 3 (c 3)`, which occurs once
      have hR : 𝟙 _ - P.projR (lc.c 2) (lc.h 2) ≫ P.inclR (lc.c 2) (lc.h 2) =
          P.projR (lc.c 2) (lc.c 3) ≫ P.inclR (lc.c 2) (lc.c 3) := by
        rw [sub_eq_iff_eq_add]
        exact ((P.ladder lc).sum 2 (by norm_num) h3).symm
      rw [hR, P.sub_projL_inclL lc (by norm_num) h3]
      have hedge3 : edge 2 (lc.c 2) (lc.c 3) := (lc.pred 2 h3 (lc.c 2)).mpr rfl
      obtain ⟨hu, hs⟩ := P.exists_eq_smul_incl lc 3 h3
      -- the isomorphism between `lpow X 3` and `(X ⊗ X) ⊗ X`
      have hθ' : ((λ_ X).inv ▷ X) ▷ X ≫ ((λ_ X).hom ▷ X) ▷ X = 𝟙 ((X ⊗ X) ⊗ X) := by
        rw [← comp_whiskerRight, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
          id_whiskerRight]
      have hu₁ : P.inclR (lc.c 2) (lc.c 3) ≫ i ▷ X =
          (P.ladder lc).incl 3 ≫ ((λ_ X).hom ▷ X) ▷ X := by
        change _ = (P.inclR (lc.c 2) (lc.c 3) ≫ (P.ladder lc).incl 2 ▷ X) ≫ _
        rw [Category.assoc, ← comp_whiskerRight]
      have hs₁ : r ▷ X ≫ P.projR (lc.c 2) (lc.c 3) =
          ((λ_ X).inv ▷ X) ▷ X ≫ (P.ladder lc).proj 3 := by
        change _ = _ ≫ (P.ladder lc).proj 2 ▷ X ≫ P.projR (lc.c 2) (lc.c 3)
        rw [← Category.assoc, ← comp_whiskerRight]
      have e1 : r ▷ X ≫ (P.projR (lc.c 2) (lc.c 3) ≫ P.inclR (lc.c 2) (lc.c 3)) ≫ i ▷ X =
          (r ▷ X ≫ P.projR (lc.c 2) (lc.c 3)) ≫ (P.inclR (lc.c 2) (lc.c 3) ≫ i ▷ X) := by
        simp only [Category.assoc]
      have e2 : (α_ X X X).hom ≫ X ◁ r ≫
          (P.projL (lc.c 2) (lc.c 3) ≫ P.inclL (lc.c 2) (lc.c 3)) ≫ X ◁ i ≫ (α_ X X X).inv =
          ((α_ X X X).hom ≫ X ◁ r ≫ P.projL (lc.c 2) (lc.c 3)) ≫
            (P.inclL (lc.c 2) (lc.c 3) ≫ X ◁ i ≫ (α_ X X X).inv) := by
        simp only [Category.assoc]
      rw [e1, e2]
      refine comp_eq_comp_of_span (k := k) ?_ ?_ ?_ ?_
      · rw [Category.assoc, ← Category.assoc (i ▷ X), ← comp_whiskerRight, hir,
          id_whiskerRight, Category.id_comp, P.inclR_projR _ _ hedge3]
      · simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (X ◁ i), ← whiskerLeft_comp, hir, whiskerLeft_id,
          Category.id_comp, P.inclL_projL _ _ hedge3]
      · obtain ⟨d, hd⟩ := hu ((P.inclL (lc.c 2) (lc.c 3) ≫ X ◁ i ≫ (α_ X X X).inv) ≫
          ((λ_ X).inv ▷ X) ▷ X)
        refine ⟨d, ?_⟩
        rw [hu₁, ← Linear.smul_comp, ← hd, Category.assoc, hθ', Category.comp_id]
      · obtain ⟨d, hd⟩ := hs (((λ_ X).hom ▷ X) ▷ X ≫
          ((α_ X X X).hom ≫ X ◁ r ≫ P.projL (lc.c 2) (lc.c 3)))
        refine ⟨d, ?_⟩
        rw [hs₁, ← Linear.comp_smul, ← hd, ← Category.assoc (((λ_ X).inv ▷ X) ▷ X), hθ',
          Category.id_comp]
    · -- the chain stops at the level `2`: both complements are zero
      have hM2 : ((2 : ℕ) : ℕ∞) = M := by
        refine le_antisymm h2 ?_
        by_contra hlt
        exact h3 (Order.add_one_le_of_lt (lt_of_not_ge hlt))
      have hR : P.projR (lc.c 2) (lc.h 2) ≫ P.inclR (lc.c 2) (lc.h 2) = 𝟙 _ :=
        (P.ladder lc).top 2 (by norm_num) hM2
      rw [hR, P.projL_inclL_of_top lc (by norm_num) hM2, sub_self, sub_self]
      simp
  obtain ⟨τ, h1, h2'⟩ := exists_scalar_whisker_relation (k := k) i r hir
    (P.inclR (lc.c 2) (lc.h 2)) (P.projR (lc.c 2) (lc.h 2)) _ hab (add_sub_cancel _ _)
    (P.inclL (lc.c 2) (lc.h 2)) (P.projL (lc.c 2) (lc.h 2)) _ hcd (add_sub_cancel _ _)
    (P.scalar 3 (lc.h 2)) (P.ne_zero 3 (lc.h 2)) hZ
  exact ⟨τ, by rw [he, h1, h2']⟩

end PieriSystem

end KazhdanWenzl
