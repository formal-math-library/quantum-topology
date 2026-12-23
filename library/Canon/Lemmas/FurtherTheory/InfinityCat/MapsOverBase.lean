import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# The infinity-category of maps over a base

For an inner fibration `q : D ⟶ S` the maps over `S` from `C` to `D` form an infinity-category,
the fibre of `Fun(C, D) ⟶ Fun(C, S)` over the structure map of `C`.  Two maps over `S` are
naturally equivalent over `S` exactly when they are joined by an invertible edge of it.

## Main results

* `FurtherTheory.quasicategory_mapOver`
* `FurtherTheory.areNaturallyEquivalentOver_iff_exists_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {C D S : SSet.{u}}

/-- The constant family at a map is a constant map to the maps. -/
theorem curry_fst_comp (Z : SSet.{u}) (p : C ⟶ S) :
    curry (fst C Z ≫ p) = SSet.const (yonedaEquiv (curry (fst C Δ[0] ≫ p))) := by
  have h : fst C Z ≫ p = C ◁ SSet.stdSimplex.isTerminalObj₀.from Z ≫ fst C Δ[0] ≫ p := by
    rw [whiskerLeft_fst_assoc]
  rw [h, curry_natural_left, ← yonedaEquiv.symm_apply_apply (curry (fst C Δ[0] ≫ p)),
    yonedaEquiv_symm_zero, comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The maps over the base are the fibre of composition with the map to the base. -/
def mapOverIso (p : C ⟶ S) (q : D ⟶ S) :
    mapOver p q ≅ (fibre ((ihom C).map q) (yonedaEquiv (curry (fst C Δ[0] ≫ p))) : SSet.{u}) where
  hom := Subcomplex.lift (curry (mapOver.ev p q)) (range_le_fibre _ _ _ (by
    rw [← curry_natural_right, mapOver.ev_comp, curry_fst_comp]))
  inv := mapOver.curry p q (uncurry (fibre ((ihom C).map q) _).ι) (by
    rw [← uncurry_natural_right, fibre_ι_comp, ← curry_fst_comp, uncurry_curry])
  hom_inv_id := mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  inv_hom_id := by
    rw [← cancel_mono (fibre ((ihom C).map q) _).ι, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, mapOver.whiskerLeft_curry_ev, curry_uncurry, Category.id_comp]

/-- For an inner fibration the maps over the base form an infinity-category. -/
theorem quasicategory_mapOver (p : C ⟶ S) (q : D ⟶ S) [InnerFibration q] :
    Quasicategory (mapOver p q) :=
  @quasicategory_of_iso _ _ (mapOverIso p q).symm (quasicategory_fibre _ _)

/-- The end `0` of the cylinder, on the product with the point. -/
theorem whiskerLeft_δ_one (C : SSet.{u}) :
    C ◁ stdSimplex.δ (1 : Fin 2) = fst C Δ[0] ≫ (ι₀ : C ⟶ C ⊗ Δ[1]) := by
  rw [stdSimplex.δ_one_eq_const]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₀]) (by simp [SSet.ι₀, comp_const])

/-- The end `1` of the cylinder, on the product with the point. -/
theorem whiskerLeft_δ_zero (C : SSet.{u}) :
    C ◁ stdSimplex.δ (0 : Fin 2) = fst C Δ[0] ≫ (ι₁ : C ⟶ C ⊗ Δ[1]) := by
  rw [stdSimplex.δ_zero_eq_const]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.ι₁]) (by simp [SSet.ι₁, comp_const])

/-- The two ends of a path of maps over the base. -/
theorem ι_comp_edge {p : C ⟶ S} {q : D ⟶ S} {F G : C ⟶ D} {hF : F ≫ q = p} {hG : G ≫ q = p}
    (e : Edge (vertexOfMap F hF) (vertexOfMap G hG)) :
    ι₀ ≫ e.edge.1 = F ∧ ι₁ ≫ e.edge.1 = G := by
  have h₀ : (C ◁ stdSimplex.δ 1) ≫ e.edge.1 = fst _ _ ≫ F := congrArg Subtype.val e.src_eq
  have h₁ : (C ◁ stdSimplex.δ 0) ≫ e.edge.1 = fst _ _ ≫ G := congrArg Subtype.val e.tgt_eq
  rw [whiskerLeft_δ_one, Category.assoc] at h₀
  rw [whiskerLeft_δ_zero, Category.assoc] at h₁
  have : Epi (fst C Δ[0]) :=
    epi_of_epi_fac (lift_fst (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C))
  exact ⟨(cancel_epi _).1 h₀, (cancel_epi _).1 h₁⟩

/-- Two maps over the base of an inner fibration are naturally equivalent over the base exactly
when they are joined by an invertible edge of the infinity-category of maps over the base. -/
theorem areNaturallyEquivalentOver_iff_exists_edge [Quasicategory D] {p : C ⟶ S} {q : D ⟶ S}
    [InnerFibration q] {F G : C ⟶ D} (hF : F ≫ q = p) (hG : G ≫ q = p) :
    AreNaturallyEquivalentOver q F G ↔
      ∃ e : Edge (vertexOfMap F hF) (vertexOfMap G hG), InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_mapOver p q
  have hev : ∀ e : (mapOver p q) _⦋1⦌,
      yonedaEquiv (curry e.1) = (curry (mapOver.ev p q)).app _ e := fun e => by
    rw [← mapOver.whiskerLeft_yonedaEquiv_symm_ev p q e, curry_natural_left, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨h, h₀, h₁, hq, hh⟩ := h.exists_invertibleTransformation
    rw [hF] at hq
    let e : (mapOver p q) _⦋1⦌ := ⟨h, hq⟩
    refine ⟨Edge.mk e (Subtype.ext ?_) (Subtype.ext ?_), (isInvertibleEdge_iff_edge _).2 ?_⟩
    · change (C ◁ stdSimplex.δ 1) ≫ h = fst _ _ ≫ F
      rw [whiskerLeft_δ_one, Category.assoc, h₀]
    · change (C ◁ stdSimplex.δ 0) ≫ h = fst _ _ ≫ G
      rw [whiskerLeft_δ_zero, Category.assoc, h₁]
    have hc := (isInvertibleEdge_iff_edge (Edge.mk' (yonedaEquiv (curry h)))).2
      hh.isInvertibleEdge_curry
    obtain ⟨x, hx, hi⟩ := exists_invertible_fibre_edge (q := (ihom C).map q)
      (s := yonedaEquiv (curry (fst C Δ[0] ≫ p))) hc (by
        change ((ihom C).map q).app _ (yonedaEquiv (curry h)) = _
        rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, hq, curry_fst_comp]
        exact congrArg (fun θ => ((ihom C).obj S).map θ (yonedaEquiv (curry (fst C Δ[0] ≫ p))))
          (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)))
    have := quasicategory_fibre ((ihom C).map q) (yonedaEquiv (curry (fst C Δ[0] ≫ p)))
    have key := LocalizationExistence.isInvertibleEdge_app (mapOverIso p q).inv
      ((isInvertibleEdge_iff_edge _).1 hi)
    have hxe : x = (mapOverIso p q).hom.app _ e := Subtype.ext (hx.trans (hev e))
    refine cast (congrArg (mapOver p q).IsInvertibleEdge ?_) key
    change (mapOverIso p q).inv.app _ x = e
    rw [hxe]
    exact congrArg (fun f => f.app _ e) (mapOverIso p q).hom_inv_id
  · refine areNaturallyEquivalentOver_of_transformation e.edge.1 (ι_comp_edge e).1
      (ι_comp_edge e).2 (e.edge.2.trans (by rw [hF])) fun k => (isInvertibleEdge_iff_edge _).2 ?_
    have key := LocalizationExistence.isInvertibleEdge_app
      (lift (SSet.const k) (𝟙 _) ≫ mapOver.ev p q) ((isInvertibleEdge_iff_edge _).1 he)
    refine cast (congrArg D.IsInvertibleEdge ?_) key
    have h : lift (SSet.const k) (yonedaEquiv.symm e.edge) =
        yonedaEquiv.symm e.edge ≫ lift (SSet.const k) (𝟙 (mapOver p q)) := by
      rw [comp_lift, comp_const, Category.comp_id]
    rw [← mapOver.whiskerLeft_yonedaEquiv_symm_ev p q e.edge, lift_whiskerLeft_assoc,
      Category.id_comp, h, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Edge.mk'_edge]

end FurtherTheory
