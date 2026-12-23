/-
Equivalences of categories labelled by the one-box rule keep the columns.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Shapes
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Pullback

/-!
# Equivalences and columns

Let `F` be a braided equivalence of two categories with the same label set that keeps the object of
one box.

* `TubaWenzl.eigenvalue_eq_of_braided`: `F` keeps the eigenvalues of the braiding.
* `TubaWenzl.IsBoxRuleLabelling.exists_iso_colDiagram`: if the eigenvalues on `[2]` and `[1, 1]`
  differ, `F` keeps the objects of the columns.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
  KazhdanWenzl Module TensorCat YoungDiagram

universe w v u v' u'

namespace TubaWenzl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- A braided functor keeps the eigenvalues of the braiding. -/
theorem eigenvalue_eq_of_braided [F.Additive] [F.Linear k] [F.Faithful] {X Y : C} {X' Y' : D}
    (e : F.obj X ≅ X') (i : F.obj Y ≅ Y') [Nontrivial (Y ⟶ X ⊗ X)] {a b : k}
    (h : rSymbol k X X Y = a • LinearMap.id) (h' : rSymbol k X' X' Y' = b • LinearMap.id) :
    a = b := by
  obtain ⟨f, hf⟩ := exists_ne (0 : Y ⟶ X ⊗ X)
  have h1 := LinearMap.congr_fun h f
  have h2 := LinearMap.congr_fun (rSymbol_eq_smul_id_of_iso e.symm i.symm h')
    (F.map f ≫ δ F X X)
  simp only [rSymbol, Linear.rightComp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
  have hne : F.map f ≫ δ F X X ≠ 0 := fun h0 => hf (F.map_injective (by
    rw [F.map_zero, ← cancel_mono (δ F X X), h0, Limits.zero_comp]))
  refine smul_left_injective k hne ?_
  show a • (F.map f ≫ δ F X X) = b • (F.map f ≫ δ F X X)
  rw [← h2, ← Linear.smul_comp, ← F.map_smul, ← h1, F.map_comp, Functor.map_braiding]
  simp only [Category.assoc, μ_δ, Category.comp_id]

variable [IsAlgClosed k] [IsTensor k C] [IsTensor k D] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {S : Set YoungDiagram} {X : YoungDiagram → C} {X' : YoungDiagram → D}

namespace IsBoxRuleLabelling

omit [BraidedCategory C] [BraidedCategory D] [F.Braided] in
include k in
/-- An equivalence that keeps the object of one box keeps the graph of the labels. -/
theorem adjacent_iff_of_iso [F.Monoidal] (hX : IsBoxRuleLabelling S X)
    (hX' : IsBoxRuleLabelling S X') (e : Nonempty (F.obj (X oneBox) ≅ X' oneBox))
    {μ ν μ' ν' : YoungDiagram} (hμ : μ ∈ S) (hν : ν ∈ S) (hμ' : μ' ∈ S) (hν' : ν' ∈ S)
    (i : Nonempty (F.obj (X μ) ≅ X' μ')) (j : Nonempty (F.obj (X ν) ≅ X' ν')) :
    Adjacent μ ν ↔ Adjacent μ' ν' := by
  classical
  have h1 := finrank_hom_box k hX hμ hν
  rw [← finrank_map_hom k F, (Linear.homCongr k j.some
    ((μIso F (X μ) (X oneBox)).symm ≪≫ tensorIso i.some e.some)).finrank_eq,
    finrank_hom_box k hX' hμ' hν'] at h1
  refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
  · rw [if_neg h', if_pos h] at h1
    exact zero_ne_one h1
  · rw [if_pos h, if_neg h'] at h1
    exact one_ne_zero h1

/-- **Columns.** A braided equivalence that keeps the object of one box keeps the objects of the
columns, if the eigenvalues of the braiding on the objects of `[2]` and `[1, 1]` differ. -/
theorem exists_iso_colDiagram (hX : IsBoxRuleLabelling S X) (hX' : IsBoxRuleLabelling S X')
    (e : Nonempty (F.obj (X oneBox) ≅ X' oneBox)) {N : ℕ} (hcol : ∀ j ≤ N, colDiagram j ∈ S)
    (hhook : ∀ j, j + 2 ≤ N → colHook j ∈ S) {a b c : k}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a b c) (hab : a ≠ b) {j : ℕ}
    (hj : j ≤ N) : Nonempty (F.obj (X (colDiagram j)) ≅ X' (colDiagram j)) := by
  have ex : ∀ μ ∈ S, ∃ ρ ∈ S, Nonempty (F.obj (X μ) ≅ X' ρ) := fun μ hμ => by
    obtain ⟨ρ, h, -⟩ := hX'.2.2.2.2.1 (F.obj (X μ))
      ((BraidRep.simple_map_iff F _).2 (hX.2.2.2.1 μ hμ))
    exact ⟨ρ, h⟩
  have inj : ∀ {μ ν ρ}, μ ∈ S → ν ∈ S → Nonempty (F.obj (X μ) ≅ X' ρ) →
      Nonempty (F.obj (X ν) ≅ X' ρ) → μ = ν := fun hμ hν ⟨i⟩ ⟨i'⟩ =>
    hX.label_eq hμ hν ⟨F.preimageIso (i ≪≫ i'.symm)⟩
  have adj := fun {μ ν μ' ν' : YoungDiagram} => hX.adjacent_iff_of_iso (k := k) F hX' e
    (μ := μ) (ν := ν) (μ' := μ') (ν' := ν')
  have h0 : Nonempty (F.obj (X ⊥) ≅ X' ⊥) :=
    ⟨F.mapIso hX.2.2.1.some.symm ≪≫ (εIso F).symm ≪≫ hX'.2.2.1.some⟩
  -- three diagrams at a time
  have key : ∀ j, j + 2 ≤ N → Nonempty (F.obj (X (colDiagram (j + 1))) ≅ X' (colDiagram (j + 1))) ∧
      Nonempty (F.obj (X (colHook j)) ≅ X' (colHook j)) ∧
      Nonempty (F.obj (X (colDiagram (j + 2))) ≅ X' (colDiagram (j + 2))) := fun j hj => by
    induction j with
    | zero =>
      have h1 := hX.2.1
      have h2 : twoRow ∈ S := colHook_zero ▸ hhook 0 hj
      have h11 : twoCol ∈ S := colDiagram_two ▸ hcol 2 hj
      have i2 : Nonempty (F.obj (X twoRow) ≅ X' twoRow) := by
        obtain ⟨ρ, hρ, i⟩ := ex _ h2
        have h3 := (adj h1 h2 h1 hρ e i).1 ((oneBox_box_iff _).2 (Or.inr (Or.inl rfl)))
        rcases (oneBox_box_iff ρ).1 h3 with rfl | rfl | rfl
        · exact absurd (inj h2 hX.1 i h0) (ne_of_cells_ne (by decide))
        · exact i
        · have := he.1.1
          exact absurd (eigenvalue_eq_of_braided F e.some i.some he.1.2 he'.2.1.2) hab
      rw [colHook_zero, zero_add, zero_add, colDiagram_one, colDiagram_two]
      refine ⟨e, i2, ?_⟩
      obtain ⟨ρ, hρ, i⟩ := ex _ h11
      have h3 := (adj h1 h11 h1 hρ e i).1 ((oneBox_box_iff _).2 (Or.inr (Or.inr rfl)))
      rcases (oneBox_box_iff ρ).1 h3 with rfl | rfl | rfl
      · exact absurd (inj h11 hX.1 i h0) (ne_of_cells_ne (by decide))
      · exact absurd (inj h11 h2 i i2) (ne_of_cells_ne (by decide))
      · exact i
    | succ j ih =>
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have c2 := hcol (j + 2) (by omega)
      have h1 := hhook (j + 1) hj
      have hk : Nonempty (F.obj (X (colHook (j + 1))) ≅ X' (colHook (j + 1))) := by
        obtain ⟨ρ, hρ, i⟩ := ex _ h1
        rcases (adjacent_colDiagram_iff (j + 1) ρ).1
          ((adj c2 h1 c2 hρ i3 i).1 (adjacent_colHook (j + 1))) with rfl | rfl | rfl
        · exact absurd (inj h1 (hcol (j + 1) (by omega)) i i1) (colHook_ne_colDiagram _ _)
        · have h0 := hhook j (by omega)
          exact absurd ((adj h0 h1 h0 hρ i2 i).1 (adjacent_colHook_succ j))
            (not_adjacent_colHook_colDiagram j)
        · exact i
      refine ⟨i3, hk, ?_⟩
      have c3 := hcol (j + 3) hj
      obtain ⟨ρ, hρ, i⟩ := ex _ c3
      rcases (adjacent_colDiagram_iff (j + 1) ρ).1
        ((adj c2 c3 c2 hρ i3 i).1 (adjacent_colDiagram_succ (j + 2))) with rfl | rfl | rfl
      · have := colDiagram_injective (inj c3 (hcol (j + 1) (by omega)) i i1)
        omega
      · exact i
      · exact absurd (inj c3 h1 i hk).symm (colHook_ne_colDiagram _ _)
  rcases j with _ | _ | j
  · rwa [colDiagram_zero]
  · rwa [zero_add, colDiagram_one]
  · exact (key j hj).2.2

end IsBoxRuleLabelling

end TubaWenzl
