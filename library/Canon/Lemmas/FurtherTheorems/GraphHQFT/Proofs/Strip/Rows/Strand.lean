/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetFlip
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.RowWeight

/-!
# Combinations of rows

The vector of a strand that passes a row of triangles is linear in that of the rest of the row, and
so is the weight of a graph.

## Main definitions

* `FurtherTheory.GraphHQFT.labelWeight`: the weight of a graph with labels on its rows.

## Main results

* `FurtherTheory.GraphHQFT.rowStrand_append`: the vectors of a strand for rows with the same
  beginning.
* `FurtherTheory.GraphHQFT.rowArc_append`: the weights of such rows.
* `FurtherTheory.GraphHQFT.exists_rowArc_eq_zero`: there are finitely many states of an arc.
* `FurtherTheory.GraphHQFT.rowWeight_append`, `FurtherTheory.GraphHQFT.labelWeight_append`: the
  weights of graphs that differ in the end of one row.
-/

open Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum

universe w w' v v'' u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The object on the line after a triangle, on one of its sides. -/
def Step.exit {A : Type*} (t : Step A) (o : Bool) : A :=
  t.ob o (bif t.mark then 2 else 0)

/-- A triangle of a row with other objects. -/
def Step.map {A B : Type*} (f : A → B) (t : Step A) : Step B :=
  ⟨t.mark, fun o i => f (t.ob o i), t.state⟩

/-- The objects on the line after a row that begins at the line `L`. -/
def lineAfter {A : Type*} (L : Bool → A) (ts : List (Step A)) : Bool → A :=
  ts.getLast?.elim L Step.exit

theorem lineAfter_cons {A : Type*} (L : Bool → A) (t : Step A) (ts : List (Step A)) :
    lineAfter L (t :: ts) = lineAfter t.exit ts := by
  rw [lineAfter, List.getLast?_cons, lineAfter]
  cases ts.getLast? <;> rfl

theorem lineAfter_eq {A : Type*} {L M : Bool → A} {X : List (Step A)}
    (hX : ∀ t ∈ X.getLast?, t.exit = L) (h : X = [] → M = L) : lineAfter M X = L := by
  rw [lineAfter]
  cases e : X.getLast? with
  | none => exact h (List.getLast?_eq_none_iff.1 e)
  | some t => exact hX t e

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

section Strand

variable {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (ts : List (Step C))
  (A L R B : C)

theorem rowStrand_nil :
    rowStrand k y κ [] A L R B = A ◁ y L R ▷ B ⊗≫ κ A ▷ (R ⊗ B) ⊗≫ 𝟙 _ :=
  rfl

theorem rowStrand_cons_true (X : Bool → Fin 3 → C) (s : Bool → ℕ) :
    rowStrand k y κ (⟨true, X, s⟩ :: ts) A L R B =
      A ◁ vec k L (X true 0 ⊗ X true 2) (s true) ▷ B ⊗≫
        rowStrand k y κ ts (A ⊗ X true 0) (X true 2) (X false 2) B ⊗≫
          U ◁ A ◁ covec k R (X true 0 ⊗ X false 2) (s false) ▷ B :=
  rfl

theorem rowStrand_cons_false (X : Bool → Fin 3 → C) (s : Bool → ℕ) :
    rowStrand k y κ (⟨false, X, s⟩ :: ts) A L R B =
      A ◁ vec k L (X true 0 ⊗ X true 2) (s true) ▷ B ⊗≫
        rowStrand k y κ ts A (X true 0) (X false 0) (X true 2 ⊗ B) ⊗≫
          U ◁ A ◁ covec k R (X false 0 ⊗ X true 2) (s false) ▷ B :=
  rfl

/-- **Combinations of rows with the same beginning** `X`, if there is one for the rest behind the
objects with a property `Q`. -/
theorem rowStrand_append {ι : Type*} {S : Finset ι} {c : ι → k} {ts : List (Step C)}
    {ts' : ι → List (Step C)} (X : List (Step C)) {L : Bool → C} {Q : C → Prop}
    (hQ : ∀ t ∈ X, t.mark → ∀ A, Q A → Q (A ⊗ t.ob true 0)) (hA : Q A)
    (h : ∀ A B, Q A → rowStrand k y κ ts A (lineAfter L X true) (lineAfter L X false) B =
      ∑ i ∈ S, c i • rowStrand k y κ (ts' i) A (lineAfter L X true) (lineAfter L X false) B) :
    rowStrand k y κ (X ++ ts) A (L true) (L false) B =
      ∑ i ∈ S, c i • rowStrand k y κ (X ++ ts' i) A (L true) (L false) B := by
  induction X generalizing A L B with
  | nil => exact h A B hA
  | cons t X ih =>
    rw [lineAfter_cons] at h
    obtain ⟨hQ₀, hQ₁⟩ := List.forall_mem_cons.1 hQ
    obtain ⟨_ | _, ob, s⟩ := t
    · have key : rowStrand k y κ (X ++ ts) A (ob true 0) (ob false 0) (ob true 2 ⊗ B) =
        ∑ i ∈ S, c i • rowStrand k y κ (X ++ ts' i) A (ob true 0) (ob false 0) (ob true 2 ⊗ B) :=
        ih (L := (ob · 0)) _ _ hQ₁ hA h
      simp only [List.cons_append, rowStrand_cons_false, key, monoidalComp, Preadditive.sum_comp,
        Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    · have key : rowStrand k y κ (X ++ ts) (A ⊗ ob true 0) (ob true 2) (ob false 2) B =
        ∑ i ∈ S, c i • rowStrand k y κ (X ++ ts' i) (A ⊗ ob true 0) (ob true 2) (ob false 2) B :=
        ih (L := (ob · 2)) _ _ hQ₁ (hQ₀ rfl A hA) h
      simp only [List.cons_append, rowStrand_cons_true, key, monoidalComp, Preadditive.sum_comp,
        Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

end Strand

variable {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

section Arc

variable (e : Bool) {V U : D}
  (κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A)

/-- **Combinations of the weights of rows** with the same beginning. -/
theorem rowArc_append {ι : Type*} {S : Finset ι} {c : ι → k} {ts : List (Step C)}
    {ts' : ι → List (Step C)} {X : List (Step C)} {L : Bool → C}
    (hX : ∀ t ∈ X.getLast?, t.exit = L) (h₀ : firstObject ts = L)
    (h₁ : ∀ i ∈ S, firstObject (ts' i) = L) {Q : C → Prop}
    (hQ : ∀ t ∈ X, t.mark → ∀ A, Q A → Q (A ⊗ t.ob true 0)) (hQ' : Q (𝟙_ C)) {m : ℕ}
    (h : ∀ A B, Q A →
      rowStrand k (fun L R => fromMiddle k F V m L R e) κ ts A (L true) (L false) B = ∑ i ∈ S, c i •
        rowStrand k (fun L R => fromMiddle k F V m L R e) κ (ts' i) A (L true) (L false) B)
    (n : ℕ) : rowArc F e κ (X ++ ts) m n = ∑ i ∈ S, c i * rowArc F e κ (X ++ ts' i) m n := by
  obtain ⟨M, hM, hM', rfl⟩ : ∃ M, firstObject (X ++ ts) = M ∧
      (∀ i ∈ S, firstObject (X ++ ts' i) = M) ∧ lineAfter M X = L := by
    cases X with
    | nil => exact ⟨L, h₀, h₁, rfl⟩
    | cons t X => exact ⟨(t.ob · 1), rfl, fun _ _ => rfl, lineAfter_eq hX nofun⟩
  have key := rowStrand_append _ κ (𝟙_ C) (𝟙_ C) X hQ hQ' h
  rw [rowArc, hM, key]
  simp only [monoidalComp, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
    Linear.comp_smul, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rowArc, hM' i hi]
  rfl

/-- There are finitely many states of an arc. -/
theorem exists_rowArc_eq_zero (ts : List (Step C)) :
    ∃ N, ∀ m n, N ≤ m ∨ N ≤ n → rowArc F e κ ts m n = (0 : k) := by
  obtain ⟨L, hL⟩ : ∃ L, L = lineAfter (firstObject ts) ts := ⟨_, rfl⟩
  refine ⟨max (max (Module.finrank k (L true ⟶ F.obj V ⊗ L false))
    (Module.finrank k (L false ⟶ F.obj V ⊗ L true)))
    (Module.finrank k (firstObject ts true ⟶ F.obj (signed (e != false) U) ⊗ firstObject ts false)),
    fun m n h => ?_⟩
  rcases h with h | h
  · have hy : fromMiddle k F V m (L true) (L false) e = 0 := by
      cases e
      · have h' : F.obj (Vᘁ : D) ◁ covec k (L false) (F.obj V ⊗ L true) m = 0 := by
          rw [covec_eq_zero ((le_max_right _ _).trans ((le_max_left _ _).trans h)),
            MonoidalPreadditive.whiskerLeft_zero]
        exact (congrArg (fun z => _ ≫ _ ≫ _ ≫ z) h').trans (by simp only [Limits.comp_zero]; rfl)
      · exact vec_eq_zero ((le_max_left _ _).trans ((le_max_left _ _).trans h))
    have key := rowStrand_append (fun L R => fromMiddle k F V m L R e) κ (𝟙_ C) (𝟙_ C) ts
      (L := firstObject ts) (S := ∅) (c := fun _ : Unit => (0 : k)) (ts := []) (ts' := fun _ => [])
      (Q := fun _ => True) (fun _ _ _ _ _ => trivial) trivial ?_
    · rw [List.append_nil, Finset.sum_empty] at key
      rw [rowArc, key]
      simp only [monoidalComp, Limits.zero_comp, Limits.comp_zero, map_zero]
    · intro A B _
      rw [Finset.sum_empty, ← hL, rowStrand_nil, hy]
      simp only [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
        monoidalComp, Limits.zero_comp]
  · rw [rowArc, covec_eq_zero ((le_max_right _ _).trans h)]
    simp only [monoidalComp, Limits.comp_zero, map_zero]

end Arc

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (U : Γ.Leg → D) (V : Fin Γ.arcs → D)
  (κ : ∀ (l : Γ.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin Γ.coupons,
    tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
theorem rowsBeside_congr {ts ts' : Γ.Leg → List (Step C)}
    (h : ∀ l, firstObject (ts l) = firstObject (ts' l)) : rowsBeside ts = rowsBeside ts' := by
  funext c top
  simp only [rowsBeside, h]

open scoped Classical in
/-- **Combinations of the weights of graphs** that differ in the end of one row. -/
theorem rowWeight_append (hE : Surjective fun l : Γ.Leg => l.tip.1) {ι : Type*} {S : Finset ι}
    {c : ι → k} {r : Γ.Leg → List (Step C)} {h : Γ.Leg} {X : List (Step C)} {ts : List (Step C)}
    {ts' : ι → List (Step C)} {L : Bool → C} (hX : ∀ t ∈ X.getLast?, t.exit = L)
    (h₀ : firstObject ts = L) (h₁ : ∀ i ∈ S, firstObject (ts' i) = L) {Q : C → Prop}
    (hQ : ∀ t ∈ X, t.mark → ∀ A, Q A → Q (A ⊗ t.ob true 0)) (hQ' : Q (𝟙_ C))
    (hc : ∀ m A B, Q A →
      rowStrand k (fun L R => fromMiddle k F (V h.tip.1) m L R h.tip.2) (κ h) ts A (L true)
        (L false) B = ∑ i ∈ S, c i •
          rowStrand k (fun L R => fromMiddle k F (V h.tip.1) m L R h.tip.2) (κ h) (ts' i) A
            (L true) (L false) B) :
    rowWeight F U V κ f (update r h (X ++ ts)) =
      ∑ i ∈ S, c i * rowWeight F U V κ f (update r h (X ++ ts' i)) := by
  refine finsum_finsum_prod_combination (tip := fun l : Γ.Leg => l.tip.1) hE
    (F := fun l => rowArc F l.tip.2 (κ l) (update r h (X ++ ts) l))
    (G := fun i l => rowArc F l.tip.2 (κ l) (update r h (X ++ ts' i) l))
    (fun l => exists_rowArc_eq_zero F _ _ _) (fun i l => exists_rowArc_eq_zero F _ _ _) h
    (fun i _ l hl => ?_) (fun m n => ?_) fun i hi => ?_
  · rw [update_of_ne hl, update_of_ne hl]
  · simp only [update_self]
    exact rowArc_append F _ _ hX h₀ h₁ hQ hQ' (hc m) n
  · have e : rowsBeside (update r h (X ++ ts' i)) = rowsBeside (update r h (X ++ ts)) := by
      refine rowsBeside_congr fun l => ?_
      by_cases hl : l = h
      · subst hl
        rw [update_self, update_self]
        cases X with
        | nil => exact (h₁ i hi).trans h₀.symm
        | cons t X => rfl
      · rw [update_of_ne hl, update_of_ne hl]
    rw [e]

/-- **The weight of a graph with labels on its rows.** -/
def labelWeight (ts : Γ.Leg → List (Step R.Label)) : k :=
  rowWeight F U V κ f fun l => (ts l).map (Step.map R.obj)

variable {R}

open scoped Classical in
/-- **Combinations of the weights of graphs** with labels, which differ in the end of one row. -/
theorem labelWeight_append (hE : Surjective fun l : Γ.Leg => l.tip.1) {ι : Type*} {S : Finset ι}
    {c : ι → k} {r : Γ.Leg → List (Step R.Label)} {h : Γ.Leg} {X ts : List (Step R.Label)}
    {ts' : ι → List (Step R.Label)} {L : Bool → R.Label}
    (hX : ∀ t ∈ X.getLast?, ∀ o, t.exit o = L o)
    (h₀ : firstObject (ts.map (Step.map R.obj)) = fun o => R.obj (L o))
    (h₁ : ∀ i ∈ S, firstObject ((ts' i).map (Step.map R.obj)) = fun o => R.obj (L o))
    (hc : ∀ m d A B, γ.component d A →
      rowStrand k (fun L R => fromMiddle k F (V h.tip.1) m L R h.tip.2) (κ h)
        (ts.map (Step.map R.obj)) A (R.obj (L true)) (R.obj (L false)) B =
      ∑ i ∈ S, c i • rowStrand k (fun L R => fromMiddle k F (V h.tip.1) m L R h.tip.2) (κ h)
        ((ts' i).map (Step.map R.obj)) A (R.obj (L true)) (R.obj (L false)) B) :
    labelWeight R F U V κ f (update r h (X ++ ts)) =
      ∑ i ∈ S, c i * labelWeight R F U V κ f (update r h (X ++ ts' i)) := by
  have e (ts : List (Step R.Label)) : (fun l => (update r h (X ++ ts) l).map (Step.map R.obj)) =
      update (fun l => (r l).map (Step.map R.obj)) h
        (X.map (Step.map R.obj) ++ ts.map (Step.map R.obj)) := by
    rw [← List.map_append]
    exact funext fun l => apply_update (fun _ => List.map (Step.map R.obj)) r h _ l
  simp only [labelWeight, e]
  refine rowWeight_append F U V κ f hE (fun t ht => ?_) h₀ h₁ (Q := fun A => ∃ d, γ.component d A)
    (fun t ht _ A ⟨d, hA⟩ => ?_) ⟨1, γ.unit_mem⟩ fun m A B ⟨d, hA⟩ => hc m d A B hA
  · rw [List.getLast?_map, Option.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact funext fun o => congrArg R.obj (hX t ht o)
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨_, γ.tensor_mem hA (R.isLabelFamily.mem _)⟩

end FurtherTheory.GraphHQFT

end
