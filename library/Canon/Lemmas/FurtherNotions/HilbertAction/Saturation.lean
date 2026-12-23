/-
Extension of subsheaves from a chart of the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartIntersections
import Canon.Lemmas.FurtherNotions.HilbertAction.Subsheaves

/-!
# Extension of subsheaves from a chart

The sections of a coherent sheaf that are multiples of a given section on the intersection with its
chart are a subsheaf.

## Main definitions and results

* `Supplements.HilbertKTheory.saturation`: these sections.
* `Supplements.HilbertKTheory.isSubsheaf_saturation`: they are a subsheaf.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ} {A B X : Site s}

/-- The intersection with a chart. -/
abbrev Site.inter (A X : Site s) : Site s :=
  Site.mk (A.chart ∪ X.chart)
    (by rw [Finset.image_union, A.image_card, X.image_card, Finset.union_self]) A.weight

theorem inter_subset (A B X : Site s) :
    B.chart ∪ X.chart ⊆ A.chart ∪ X.chart ∪ B.chart :=
  Finset.union_subset Finset.subset_union_right
    (Finset.subset_union_right.trans Finset.subset_union_left)

/-- The restriction to the intersection with a chart. -/
def interHom (A X : Site s) : A ⟶ A.inter X :=
  homOf (B := A.inter X) Finset.subset_union_left one_mem_piece (sub_self _)

/-- Maps to smaller charts factor through the intersection. -/
theorem exists_interHom_comp (k : A ⟶ B) (h : X.chart ⊆ B.chart) :
    ∃ l : A.inter X ⟶ B, interHom A X ≫ l = k ∧ Hom.fn l = Hom.fn k :=
  ⟨homOf (A := A.inter X) (Finset.union_subset (Hom.le k) h) (Hom.mem k) rfl, hom_ext (by
    rw [comp_fn, homOf_fn, interHom, homOf_fn, map_one, one_mul]), rfl⟩

/-- A restriction to a smaller chart, seen on the intersection with a third one. -/
theorem exists_interHom_square {ρ : A ⟶ B} (hρ : Hom.fn ρ = 1) (X : Site s) :
    ∃ ρ' : A.inter X ⟶ B.inter X, Hom.fn ρ' = 1 ∧
      interHom A X ≫ ρ' = ρ ≫ interHom B X := by
  obtain ⟨l, hl, hl'⟩ := exists_interHom_comp (X := X) (ρ ≫ interHom B X)
    Finset.subset_union_right
  refine ⟨l, hl'.trans ?_, hl⟩
  rw [comp_fn, hρ, map_one, one_mul]
  rfl

/-- Sections on the intersection with a third chart that vanish on a smaller chart. -/
theorem IsCoherent.exists_inter_eq_zero (hF : IsCoherent F) (hAB : A.chart ⊆ B.chart)
    {ρ' : A.inter X ⟶ B.inter X} (hρ' : Hom.fn ρ' = 1) {d : F.obj (A.inter X)}
    (hd : F.map ρ' d = 0) :
    ∃ (A' : Site s) (k : A ⟶ A'), InvertibleOn k B ∧
      ∀ {C : Site s} (f : A' ⟶ C) (g : A.inter X ⟶ C), k ≫ f = interHom A X ≫ g →
        F.map g d = 0 := by
  obtain ⟨D, l, ⟨hD, hDB, hl⟩, h0⟩ := hF.exists_map_eq_zero hρ' hd
  obtain ⟨v, Δ, z, hΔ, hu, hz, hmul⟩ := exists_mul_eq hAB (B.image_card.trans A.image_card.symm)
    Finset.subset_union_left (Finset.union_subset_union_left hAB) Finset.subset_union_left
    (inter_subset A B X) (res_mem_piece hD (Hom.mem l)) (by rw [res_res]; exact hl)
  refine ⟨A.up v, mulHom A hΔ, ⟨subset_refl _, hAB, hu⟩, fun {C} f g hfg => ?_⟩
  have hg : A.chart ∪ X.chart ⊆ C.chart := Hom.le g
  have h1 : l ≫ homOf (hD.trans hg) (mul_mem_piece (res_mem_piece hg hz) (Hom.mem f)) (by
      show C.weight - D.weight = v - (D.weight - A.weight) + (C.weight - (A.weight + v))
      abel) = g := by
    refine hom_ext ?_
    have h2 := congrArg Hom.fn hfg
    rw [comp_fn, comp_fn, interHom, homOf_fn, map_one, one_mul] at h2
    rw [comp_fn, homOf_fn, ← h2, ← mul_assoc]
    congr 1
    have h3 := congrArg (res hg) hmul
    rw [map_mul, res_res, res_res] at h3
    exact h3.symm
  rw [← h1, ← map_map, h0, map_zero]

/-- The sections that are multiples of `x` on the intersection with the chart of `x`. -/
def saturation (hF : IsCoherent F) (x : F.obj X) (A : Site s) : Submodule ℂ (F.obj A) where
  carrier := {a | ∀ (B : Site s) (k : A ⟶ B), X.chart ⊆ B.chart →
    ∃ h : X ⟶ B, F.map k a = F.map h x}
  add_mem' ha hb B k hB := by
    obtain ⟨f, hf⟩ := ha B k hB
    obtain ⟨g, hg⟩ := hb B k hB
    let l : X ⟶ B := homOf hB (add_mem (Hom.mem f) (Hom.mem g)) rfl
    refine ⟨l, ?_⟩
    have h1 := hF.linear 1 f g l (by rw [one_smul]; rfl)
    rw [h1, one_smul, map_add, hf, hg]
    rfl
  zero_mem' B k hB := by
    let l : X ⟶ B := homOf hB (zero_mem _) rfl
    refine ⟨l, ?_⟩
    rw [map_zero, hF.isLinear.map_zero (h := l) rfl]
  smul_mem' c a ha B k hB := by
    obtain ⟨f, hf⟩ := ha B k hB
    let l : X ⟶ B := homOf hB (Submodule.smul_mem _ c (Hom.mem f)) rfl
    let z : X ⟶ B := homOf hB (zero_mem _) rfl
    refine ⟨l, ?_⟩
    have h1 := hF.linear c f z l (by rw [homOf_fn, homOf_fn, add_zero])
    rw [h1, map_smul, hf]
    show _ = c • F.map f x + F.map z x
    rw [hF.isLinear.map_zero (h := z) rfl, add_zero]

/-- The intersection with the chart of `x` decides. -/
theorem mem_saturation_iff (hF : IsCoherent F) {x : F.obj X} {a : F.obj A} :
    a ∈ saturation hF x A ↔ ∃ h : X ⟶ A.inter X, F.map (interHom A X) a = F.map h x := by
  refine ⟨fun ha => ha _ _ Finset.subset_union_right, fun ⟨h, ha⟩ B k hB => ?_⟩
  obtain ⟨l, rfl, -⟩ := exists_interHom_comp k hB
  exact ⟨h ≫ l, by rw [← map_map, ha, map_map]⟩

/-- The sections that are multiples of `x` are a subsheaf. -/
theorem isSubsheaf_saturation (hF : IsCoherent F) (x : F.obj X) :
    IsSubsheaf F (saturation hF x) where
  map_mem f a ha B k hB := by
    rw [map_map]
    exact ha B _ hB
  exists_map_mem {A B} ρ hρ a ha := by
    obtain ⟨h, hh⟩ := (mem_saturation_iff hF).1 ha
    have hAB : A.chart ⊆ B.chart := Hom.le ρ
    have hone : (1 : Functions (B.chart ∪ X.chart)) ∈
        piece (B.chart ∪ X.chart) (B.weight - A.weight) := by
      have h1 := Hom.mem ρ
      rw [hρ] at h1
      simpa using res_mem_piece Finset.subset_union_left h1
    have hmem := mul_mem_piece (Hom.mem h) (one_mem_piece_neg hone)
    rw [mul_one, show (B.inter X).weight - X.weight + -(B.weight - A.weight) =
      A.weight - X.weight by show B.weight - X.weight + _ = _; abel] at hmem
    obtain ⟨v, Δ, y, hΔ, hu, hy, hmul⟩ := exists_eq_mul hAB
      (B.image_card.trans A.image_card.symm) Finset.subset_union_left
      (Finset.union_subset_union_left hAB) Finset.subset_union_left (inter_subset A B X) hmem
    let h₁ : X ⟶ (A.up v).inter X := homOf (B := (A.up v).inter X) Finset.subset_union_right hy (by
      show A.weight + v - X.weight = _
      abel)
    let m : B.inter X ⟶ (B.up v).inter X := homOf (B := (B.up v).inter X) (subset_refl _)
      (res_mem_piece (hAB.trans Finset.subset_union_left) hΔ) (by
        show B.weight + v - B.weight = _
        abel)
    obtain ⟨ρ', hρ', hsq⟩ := exists_interHom_square (ρ := Hom.up ρ v) hρ X
    have hd : F.map ρ' (F.map (interHom (A.up v) X) (F.map (mulHom A hΔ) a) - F.map h₁ x) = 0 := by
      have e1 : mulHom A hΔ ≫ interHom (A.up v) X ≫ ρ' = (ρ ≫ interHom B X) ≫ m := hom_ext (by
        simp only [comp_fn, hρ', hρ, interHom, homOf_fn, map_one, mul_one, one_mul, m]
        rfl)
      have e2 : h₁ ≫ ρ' = h ≫ m := hom_ext (by
        rw [comp_fn, comp_fn, hρ', mul_one, homOf_fn, homOf_fn]
        refine hmul.trans ((mul_comm _ _).trans ?_)
        exact congrArg (· * _) (res_self _ _).symm)
      rw [map_sub, sub_eq_zero, map_map, map_map, map_map, e1, e2, ← map_map, ← map_map, hh,
        map_map]
    obtain ⟨A₂, k₂, hk₂, h2⟩ := hF.exists_inter_eq_zero (A := A.up v) (B := B.up v) hAB hρ' hd
    refine ⟨A₂, mulHom A hΔ ≫ k₂, InvertibleOn.comp ⟨subset_refl _, hAB, hu⟩ hk₂, fun C k hC => ?_⟩
    obtain ⟨g, hg, -⟩ := exists_interHom_comp (k₂ ≫ k) hC
    have h3 := h2 k g hg.symm
    rw [map_sub, sub_eq_zero, map_map, map_map, map_map, hg] at h3
    exact ⟨h₁ ≫ g, by rw [map_map, Category.assoc, h3]⟩

end Supplements.HilbertKTheory

end
