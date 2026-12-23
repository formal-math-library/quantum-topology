import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows

/-!
# A fibre of the arrows between two sections as a mapping space

If a subobject `N` of the total space is the fibre of `q` over the image of a point `v` and
contains the values of the two sections there, then the fibre of the arrows between the sections
over `v` is the mapping space of `N` between the two values.

## Main results

* `InfinityCat.MapSpace.family_hom_ext`: a map into a mapping space is given by its family.
* `InfinityCat.sectionArrows.exists_mapSpace_iso_fibre`: the isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

noncomputable section

namespace InfinityCat

/-- Maps into a mapping space with the same family are equal. -/
theorem MapSpace.family_hom_ext {C M : SSet.{u}} {a b : C _⦋0⦌}
    {φ ψ : M ⟶ SSet.mapSpace C a b} (h : MapSpace.family φ = MapSpace.family ψ) : φ = ψ := by
  refine pullback.hom_ext (uncurry_injective ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [MapSpace.family_eq, MapSpace.family_eq, ← Category.assoc, ← Category.assoc] at h
  have key (χ : M ⟶ (ihom Δ[1]).obj C) :
      (χ ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) = lift (snd M Δ[1]) (fst M Δ[1]) ≫ (Δ[1] ◁ χ) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [key, key, Category.assoc, Category.assoc, ← uncurry_eq, ← uncurry_eq] at h
  exact (cancel_epi (β_ M Δ[1]).hom).1 h

namespace sectionArrows

variable {E S K N : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E}

/-- **The fibre over a point is the mapping space in the fibre of `q`.** -/
theorem exists_mapSpace_iso_fibre (j : N ⟶ E) [Mono j] (x y : N _⦋0⦌) (v : K _⦋0⦌)
    (ha : a.app _ v = j.app _ x) (hb : b.app _ v = j.app _ y)
    (hj : j ≫ q = SSet.const (q.app _ (a.app _ v)))
    (hfac : ∀ {L : SSet.{u}} (g : L ⟶ E), g ≫ q = SSet.const (q.app _ (a.app _ v)) →
      ∃ h, h ≫ j = g) :
    ∃ κ : SSet.mapSpace N x y ⟶ pullback (proj q a b) (SSet.const (X := Δ[0]) v), IsIso κ ∧
      ∀ {L : SSet.{u}} (φ : L ⟶ SSet.mapSpace N x y),
        arrow (φ ≫ κ ≫ pullback.fst _ _) = (β_ _ _).hom ≫ MapSpace.family φ ≫ j := by
  have hends (L : SSet.{u}) : (endIncl 0 L ≫ (β_ _ _).hom = SSet.ι₀) ∧
      (endIncl 1 L ≫ (β_ _ _).hom = SSet.ι₁) := ⟨rfl, rfl⟩
  obtain ⟨κ₀, hκ₀, hκ₀'⟩ := exists_lift (q := q) (a := a) (b := b)
    (SSet.const v : SSet.mapSpace N x y ⟶ K) ((β_ _ _).hom ≫ mapSpaceEval N x y ≫ j)
    (by rw [← Category.assoc, (hends _).1, MapSpace.ι₀_eval_assoc, const_comp, const_comp, ha])
    (by rw [← Category.assoc, (hends _).2, MapSpace.ι₁_eval_assoc, const_comp, const_comp, hb])
    (by simp only [Category.assoc, hj, comp_const, const_comp]; rfl)
  let κ : SSet.mapSpace N x y ⟶ pullback (proj q a b) (SSet.const (X := Δ[0]) v) :=
    pullback.lift κ₀ (stdSimplex.isTerminalObj₀.from _) (hκ₀.trans (comp_const _ _).symm)
  have harrow {L : SSet.{u}} (φ : L ⟶ SSet.mapSpace N x y) :
      arrow (φ ≫ κ ≫ pullback.fst _ _) = (β_ _ _).hom ≫ MapSpace.family φ ≫ j := by
    rw [pullback.lift_fst, arrow_comp, hκ₀', MapSpace.family]
    simp only [← Category.assoc, BraidedCategory.braiding_naturality_right]
  refine ⟨κ, ?_, harrow⟩
  let f : pullback (proj q a b) (SSet.const (X := Δ[0]) v) ⟶ sectionArrows q a b :=
    pullback.fst _ _
  have hf : f ≫ proj q a b = SSet.const v := pullback.condition.trans (comp_const _ _)
  obtain ⟨h, hh⟩ := hfac ((β_ _ _).hom ≫ arrow f) (by
    rw [Category.assoc, arrow_comp_proj, reassoc_of% hf]
    simp only [const_comp, comp_const]
    rfl)
  obtain ⟨l, hl⟩ := MapSpace.exists_family_eq (a := x) (b := y) h
    (by
      rw [← cancel_mono j, Category.assoc, hh, const_comp, ← ha]
      exact (Category.assoc _ _ _).symm.trans ((endIncl_zero_arrow f).trans
        (by rw [reassoc_of% hf, const_comp])))
    (by
      rw [← cancel_mono j, Category.assoc, hh, const_comp, ← hb]
      exact (Category.assoc _ _ _).symm.trans ((endIncl_one_arrow f).trans
        (by rw [reassoc_of% hf, const_comp])))
  refine ⟨l, ?_, ?_⟩
  · refine MapSpace.family_hom_ext ?_
    rw [← cancel_mono j, MapSpace.family_comp, hl, Category.assoc, hh,
      BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp,
      ← Category.id_comp (κ ≫ f), harrow, SymmetricCategory.symmetry_assoc]
  · refine pullback.hom_ext (hom_ext ?_ ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.id_comp, Category.assoc, κ, pullback.lift_fst, hκ₀]
      exact (comp_const _ _).trans hf.symm
    · rw [Category.id_comp, Category.assoc, harrow, hl, hh, SymmetricCategory.symmetry_assoc]

end sectionArrows

end InfinityCat
