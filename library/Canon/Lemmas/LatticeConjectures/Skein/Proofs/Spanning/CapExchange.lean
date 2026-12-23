/-
The middle of single lanes replaced by two coupons joined by a ribbon.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Fused

/-!
# Caps on the middle of the lanes

Data with single lanes are valued like the graph in which the middle of every lane is replaced by
two coupons of identities joined by a ribbon. The figure of that graph is the part of the data
outside the middle of the lanes joined with the caps.

## Main definitions

* `LatticeConjectures.Skein.outerFigure`: the part of data outside the middle of the edges.
* `LatticeConjectures.Skein.capFigure`: the coupons and their ribbon in the band boxes.

## Main results

* `LatticeConjectures.Skein.exists_capExchange`: the exchange.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB RibbonSkein
open scoped ContDiff Manifold Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) {C : Type w} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The part of data outside the middle lines between the levels `7 / 128` and `121 / 128`. -/
def outerFigure (S : Shape C) : Figure C :=
  ({z ∈ (shapeFigure S).1 |
      ∀ e, z.1 ∉ (fun t => G.bandMap e (t, 0, 0)) '' Ioo (7 / 128 : ℝ) (121 / 128)},
    (shapeFigure S).2)

/-- The squares of two coupons of identities and the ribbon joining them, along every edge. -/
def capFigure (P : BandProfile) (c : E → C × Bool) : Figure C :=
  ⨆ e, Figure.map (P.bandBox G e)
    ({z ∈ (laneExpr (c e) (X := FreeMonoidalCategory.of (c e)) (Y := FreeMonoidalCategory.of (c e))
        (𝟙 (signedObj (c e))) (𝟙 (signedObj (c e)))).figure.1 | z.1.2.2 ∈ Icc (1 / 3 : ℝ) (5 / 6)},
      (laneExpr (c e) (X := FreeMonoidalCategory.of (c e)) (Y := FreeMonoidalCategory.of (c e))
        (𝟙 (signedObj (c e))) (𝟙 (signedObj (c e)))).figure.2)

omit [DecidableEq D] in
/-- Two coupons joined by a ribbon over the centre consist of three pieces of the column. -/
theorem mem_figure_laneExpr_single_iff {a : C × Bool}
    (p : obj (FreeMonoidalCategory.of a) ⟶ signedObj a)
    (q : signedObj a ⟶ obj (FreeMonoidalCategory.of a))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (laneExpr a p q).figure.1 ↔ z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
      (z.1.2.2 ∈ Icc (0 : ℝ) (1 / 6) ∨ z.1.2.2 ∈ Icc (1 / 3 : ℝ) (5 / 6) ∨
        z.1.2.2 ∈ Icc (11 / 12 : ℝ) 1) := by
  simp only [laneExpr, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    mem_legs_single_iff, Boundary.relevel_mem_column _ two_pos, relevel_height, level,
    Bool.false_eq_true, if_false, if_true, sub_zero, mem_Icc]
  constructor
  · rintro ((⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) | ⟨⟨h0, h1⟩, h⟩ | ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) <;>
      refine ⟨h, ?_⟩
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; right; constructor <;> linarith
  · rintro ⟨h, ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · exact Or.inl (Or.inl ⟨h, by constructor <;> linarith⟩)
    · rcases le_total z.1.2.2 (1 / 2) with h2 | h2
      · exact Or.inl (Or.inr ⟨h, by constructor <;> linarith⟩)
      rcases le_total z.1.2.2 (3 / 4) with h3 | h3
      · exact Or.inr (Or.inl ⟨by constructor <;> linarith, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by constructor <;> linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by constructor <;> linarith⟩))

omit [DecidableEq D] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the column over the centre has the first two coordinates of the centre. -/
theorem fst_eq_of_mem_column_single {a : C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (boundary (FreeMonoidalCategory.of a)).column) :
    z.1 = (1 / 2, 1 / 2, z.1.2.2) := by
  obtain ⟨b, hb, x, -, y, -, e1, e2, -⟩ := hz
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb
  simp only [(rowY_single j).1] at e1 e2
  exact Prod.ext e1 (Prod.ext e2 rfl)

/-- Cut data with two coupons of identities in every box are the data outside the middle lines
with the caps. -/
theorem cut_sup_laneExpr_eq {c : E → C × Bool} {P : BandProfile} (h0 : P.across (1 / 2) = 0)
    (hlo : P.along (1 / 6) = 7 / 128) (hhi : P.along (11 / 12) = 121 / 128) {η : ℝ} (hη : 0 < η)
    {ι : Type} {f : ι → E} (hf : Function.Bijective f) {S P₀ : Shape C}
    (hstr : ∀ j, IsStraightThrough (P.bandBox G (f j))
      (boundary (FreeMonoidalCategory.of (c (f j)))) η (shapeFigure S))
    (hfig₀ : shapeFigure P₀ = ({z ∈ (shapeFigure S).1 | ∀ j,
      z.1 ∉ P.bandBox G (f j) '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))},
      (shapeFigure S).2)) :
    shapeFigure P₀ ⊔ ⨆ j, (laneExpr (c (f j)) (X := FreeMonoidalCategory.of (c (f j)))
        (Y := FreeMonoidalCategory.of (c (f j))) (𝟙 (signedObj (c (f j))))
        (𝟙 (signedObj (c (f j))))).figure.map (P.bandBox G (f j)) =
      outerFigure G S ⊔ capFigure G P c := by
  rw [hfig₀]
  let σ := fun j => P.bandBox G (f j)
  have hinj : ∀ j, InjOn (σ j) (collaredCube η) := fun j =>
    (P.isPositiveMap_bandBox G _).injOn.mono (subset_univ _)
  have hlev : ∀ {e : E} {t : ℝ} {p : ℝ × ℝ × ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      P.bandBox G e p = G.bandMap e (t, 0, 0) → P.along p.2.2 = t := by
    intro e t p ht hp
    have hq : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom := ⟨ht, by norm_num, by norm_num⟩
    exact congrArg Prod.fst (G.bandMap_inj (bandCoreDom_subset (P.coords_mem p))
      (bandCoreDom_subset hq) hp).2
  have hmono := strictMono_of_deriv_pos P.deriv_along_pos
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [outerFigure, capFigure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
      mem_union, mem_iUnion, Figure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro (⟨hz, hout⟩ | ⟨j, w, hw, rfl⟩)
      · refine Or.inl ⟨hz, fun e ⟨t, ht, htz⟩ => ?_⟩
        obtain ⟨j, rfl⟩ := hf.2 e
        obtain ⟨h, hh, hht⟩ := intermediate_value_Ioo (show (1 / 6 : ℝ) ≤ 11 / 12 by norm_num)
          P.contDiff_along.continuous.continuousOn (by rwa [hlo, hhi])
        refine hout j ⟨(1 / 2, 1 / 2, h), ⟨by norm_num, by norm_num,
          ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩, ?_⟩
        show P.bandBox G (f j) _ = z.1
        rw [BandProfile.bandBox, Function.comp_apply, P.coords_middle h0, hht]
        exact htz
      · rcases (mem_figure_laneExpr_single_iff _ _).1 hw with ⟨hcol, hh⟩
        rcases hh with hh | hh | hh
        rotate_left
        · exact Or.inr ⟨f j, w, ⟨hw, hh⟩, rfl⟩
        all_goals
          refine Or.inl ⟨((hstr j).line.symm.subset ⟨w, ⟨hcol, ?_⟩, rfl⟩).1, ?_⟩
          · rw [fst_eq_of_mem_column_single hcol]
            exact ⟨by norm_num, by norm_num, by linarith [hh.1], by linarith [hh.2]⟩
          · rintro e ⟨t, ht, htz⟩
            have hq : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom :=
              ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num, by norm_num⟩
            obtain rfl : f j = e := (G.bandMap_inj (bandCoreDom_subset (P.coords_mem w.1))
              (bandCoreDom_subset hq) htz.symm).1
            have := hlev ⟨by linarith [ht.1], by linarith [ht.2]⟩ htz.symm
            rw [← this, ← hlo, ← hhi] at ht
            have h1 := hmono.lt_iff_lt.1 ht.1
            have h2 := hmono.lt_iff_lt.1 ht.2
            linarith [hh.1, hh.2]
    · rintro (⟨hz, hout⟩ | ⟨e, w, ⟨hw, -⟩, rfl⟩)
      · by_cases hb : ∀ j, z.1 ∉ σ j '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
        · exact Or.inl ⟨hz, hb⟩
        push Not at hb
        obtain ⟨j, p, ⟨hp1, hp2, hp3⟩, hpe⟩ := hb
        obtain ⟨w, ⟨hw, hwQ⟩, rfl⟩ := (hstr j).line.subset ⟨hz, p, ⟨hp1, hp2,
          ⟨by linarith [hp3.1], by linarith [hp3.2]⟩⟩, hpe⟩
        obtain rfl := hinj j ⟨hp1, hp2, ⟨by linarith [hp3.1], by linarith [hp3.2]⟩⟩ hwQ hpe
        refine Or.inr ⟨j, w, (mem_figure_laneExpr_single_iff _ _).2 ⟨hw, ?_⟩, rfl⟩
        by_contra hne
        simp only [mem_Icc, not_or, not_and, not_le] at hne
        obtain ⟨n1, n2, n3⟩ := hne
        refine hout (f j) ⟨P.along w.1.2.2, ⟨?_, ?_⟩, ?_⟩
        · rw [← hlo]; exact hmono (n1 hp3.1.le)
        · rw [← hhi]; exact hmono (by
            by_contra h
            linarith [n3 (not_lt.1 h), hp3.2])
        · change _ = P.bandBox G (f j) w.1
          rw [fst_eq_of_mem_column_single hw, BandProfile.bandBox, Function.comp_apply,
            P.coords_middle h0]
      · obtain ⟨j, rfl⟩ := hf.2 e
        exact Or.inr ⟨j, w, hw, rfl⟩
  · simp only [outerFigure, capFigure, Prod.snd_sup, Prod.snd_iSup, Figure.map]
    congr 1
    exact hf.2.iSup_comp fun e => (fun w => (P.bandBox G e ∘ w.1, w.2)) ''
      (laneExpr (c e) (X := FreeMonoidalCategory.of (c e)) (Y := FreeMonoidalCategory.of (c e))
        (𝟙 (signedObj (c e))) (𝟙 (signedObj (c e)))).figure.2

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The exchange of the middle of the lanes for caps**: the values of the invariants agree. -/
theorem exists_capExchange (hθ : TensorCat.IsRibbon θ) {c : E → C × Bool} {P : BandProfile}
    (h0 : P.across (1 / 2) = 0) (hlo : P.along (1 / 6) = 7 / 128)
    (hhi : P.along (11 / 12) = 121 / 128) {η : ℝ} (hη : 0 < η)
    {T : InManifold C spaceManifoldOrientation} {S : Shape C} (hS : IsSpaceShape G.core T S)
    (hthrough : ∀ e, IsStraightThrough (P.bandBox G e)
      (boundary (FreeMonoidalCategory.of (c e))) η (shapeFigure S)) :
    ∃ T₂ S₂, IsSpaceShape G.core T₂ S₂ ∧
      shapeFigure S₂ = outerFigure G S ⊔ capFigure G P c ∧
      invariantValue θ G.core T₂ = invariantValue θ G.core T := by
  classical
  have : Finite E := Finite.of_surjective _ Γ.edge_surjective
  have := Fintype.ofFinite E
  let f : Fin (Fintype.card E) → E := (Fintype.equivFin E).symm
  have hf : Function.Bijective f := (Fintype.equivFin E).symm.bijective
  let σ := fun j => P.bandBox G (f j)
  let X : Fin (Fintype.card E) → FreeMonoidalCategory (C × Bool) :=
    fun j => FreeMonoidalCategory.of (c (f j))
  have hσ : IsBoxes σ := BandProfile.isBoxes_bandBox G hf.1 fun _ => P
  have hinj : ∀ j, InjOn (σ j) (collaredCube η) := fun j =>
    (P.isPositiveMap_bandBox G _).injOn.mono (subset_univ _)
  have hstr : ∀ j, IsStraightThrough (σ j) (boundary (X j)) η (shapeFigure S) :=
    fun j => hthrough (f j)
  obtain ⟨P₀, hP₀, hfig₀⟩ := exists_cut (A := fun j => boundary (X j)) hσ hη hinj
    (fun j j' h => (P.disjoint_range_bandBox G (hf.1.ne h) P).mono (image_subset_range _ _)
      (image_subset_range _ _)) hS.isLoose hstr
  have hsum := shapeFigure_eq_sup_cylinders hη.le hinj hstr hfig₀
  have hpts : shapePoints P₀ ⊆ shapePoints S := by
    rw [shapePoints_eq_figure, shapePoints_eq_figure, hfig₀]
    exact union_subset_union (image_mono fun z hz => hz.1) Subset.rfl
  have hN : shapePoints P₀ ⊆ (univ : Set (ℝ × ℝ × ℝ)) := subset_univ _
  have hσN : ∀ j, range (σ j) ⊆ (univ : Set (ℝ × ℝ × ℝ)) := fun j => subset_univ _
  have hSU : id '' shapePoints P₀ ⊆ G.core := by
    rw [image_id]
    exact hpts.trans hS.subset
  have hσU : ∀ j, (id ∘ σ j) '' Icc 0 1 ⊆ G.core := fun j =>
    (image_subset_range _ _).trans (P.range_bandBox_subset_core G (f j))
  let B := fun Dj : ∀ j, RibbonDiagramB C (X j) (X j) =>
    boxGraph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) isSpaceChart_id hσ hσN hP₀ hN Dj
  let cc : ∀ j, RibbonDiagramB C (X j) (X j) := fun j =>
    laneExpr (c (f j)) (𝟙 (signedObj (c (f j)))) (𝟙 (signedObj (c (f j))))
  have hB : (B fun j => RibbonDiagramB.id (X j)) = T := by
    refine InManifold.ext_figure ?_
    rw [figure_boxGraph, hS.figure_eq, hsum]
    rfl
  obtain ⟨hloose, hfig, -⟩ := (exists_boxShape hσ hσN hP₀ hN cc).choose_spec
  refine ⟨B cc, _, ⟨hloose, ?_, figure_looseGraph _ _ _⟩, ?_, ?_⟩
  · rw [← image_id (shapePoints _)]
    have := (support_boxGraph_subset (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN) (hS := hP₀)
      (hN := hN) (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) cc).trans (union_subset hSU (iUnion_subset hσU))
    rwa [boxGraph, support_of_figure_eq (figure_looseGraph _ _ _)] at this
  · rw [hfig]
    exact cut_sup_laneExpr_eq G h0 hlo hhi hη hf hstr hfig₀
  · funext φ
    obtain ⟨φ, hφ⟩ := φ
    obtain ⟨Φ, hΦ⟩ := hφ.exists_multilinearMap (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN)
      (hS := hP₀) (hN := hN) hθ hSU hσU
    simp only [invariantValue]
    rw [← hB]
    simp only [B, hΦ]
    exact congrArg Φ (funext fun j =>
      ((eval_laneExpr θ _ _).trans (Category.id_comp _)).trans (eval_id θ _).symm)

end LatticeConjectures.Skein
