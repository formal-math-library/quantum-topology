import Canon.InfinityCat.TStructure
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.IndPreservation.StronglyFinalCriterion
import Canon.Lemmas.InfinityCat.Stable.RelativeArrows
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersInduction
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Left orthogonals are closed under colimits

In a stable infinity-category let `N` be a class of objects closed under loops.  If all maps from
an object `v` to the members of `N` agree in the homotopy category, the spaces of maps from `v` to
the members of `N` are contractible, so the objects with this property are closed under small
colimits.

See more: Lurie, *Higher algebra*, Lemma 1.2.1.5 and Proposition 1.4.4.11.

## Main results

* `InfinityCat.arrowsFill_of_orthogonal`: contractibility of the spaces of maps.
* `InfinityCat.subsingleton_hom_of_isColimitCocone`: maps from the apex of a colimit cocone.
* `InfinityCat.isClosedUnderSmallColimits_leftOrthogonal`: the closure.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {N : Set (C _⦋0⦌)}

/-- If all maps from `v` to the members of a class closed under loops agree in the homotopy
category, spheres of maps from `v` to them fill. -/
theorem arrowsFill_of_orthogonal (hC : IsStableCategory C)
    (hN : ∀ y ∈ N, ∀ w, IsSuspension C w y → w ∈ N)
    (hex : ∀ y : C _⦋0⦌, ∃ w, IsSuspension C w y)
    {v : C _⦋0⦌} (hv : ∀ y ∈ N, Subsingleton (hoObj v ⟶ hoObj y))
    {y : C _⦋0⦌} (hy : y ∈ N) (n : ℕ) : ArrowsFill v y n := by
  have := hC.quasicategory
  refine arrowsFill_of_loops N (fun y hy a b => (hv y hy).elim _ _) (fun y hy => ?_) n y hy
  obtain ⟨w, hw⟩ := hex y
  obtain ⟨F, hF, h₀₀, h₁₁⟩ := hw
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at hF
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hF
  let z := homOfVertex F
  have hpb := (hC.pullback_iff_pushout _ _ h₀₁).2 hpo
  refine ⟨cospanCollapse ≫ z, z.app _ (unitSquareVertex 0 0), ι₀_cospanCollapse_comp z,
    (isPullbackSquare_iff_isFinalCone z).1 hpb, hN y hy _ ⟨F, ?_, rfl, h₁₁⟩, ?_, ?_, ?_⟩
  · rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred]
    exact ⟨⟨h₀₁, hpo⟩, h₁₀⟩
  · rw [cospanFirst, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inl_desc]
    exact (yonedaEquiv_symm_app_one _).trans
      (((unitSquareEdge 1 0 1 1).map z).tgt_eq.trans h₁₁)
  · rw [cospanFirst, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inl_desc]
    refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
    rw [(yonedaEquiv_symm_app_zero _).trans ((unitSquareEdge 1 0 1 1).map z).src_eq]
    exact h₁₀.2
  · rw [cospanSecond, ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inr_desc]
    refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
    rw [(yonedaEquiv_symm_app_zero _).trans ((unitSquareEdge 0 1 1 1).map z).src_eq]
    exact h₀₁.2

/-- When pairs of arrows from `v` to `y` fill, they agree in the homotopy category. -/
theorem subsingleton_hom_of_arrowsFill_one [Quasicategory C] {v y : C _⦋0⦌}
    (h : ArrowsFill v y 1) : Subsingleton (hoObj v ⟶ hoObj y) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨ea, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨eb, rfl⟩ := TwoCells.exists_homMk_eq b
  let R := SSet.HomSpaceKan.ends (Z := Δ[1]) (SSet.yonedaEquiv.symm ea.edge)
    (SSet.yonedaEquiv.symm eb.edge)
  have hR : ∀ (i : Fin 2) (z : C _⦋0⦌),
      (∀ e : Edge v y, (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i) = z) →
        lift (𝟙 (∂Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ R =
          SSet.const z := by
    intro i z hz
    ext d t
    have he : ∀ e : Edge v y, (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫
        SSet.yonedaEquiv.symm e.edge : (∂Δ[1] : SSet.{u}) ⟶ C) = SSet.const z := fun e => by
      rw [const_comp, hz e]
    change (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _) = _
    split_ifs
    · exact congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ C => φ.app d t) (he ea)
    · exact congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ C => φ.app d t) (he eb)
  obtain ⟨F, F₀, F₁, hF⟩ := h R (hR 0 v fun e => (yonedaEquiv_symm_edge_app e).1)
    (hR 1 y fun e => (yonedaEquiv_symm_edge_app e).2)
  have hside : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ F =
      if i = 0 then SSet.yonedaEquiv.symm ea.edge else SSet.yonedaEquiv.symm eb.edge := by
    intro i
    have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) =
        lift (SSet.const (boundaryVertex.{u} 0 i)) (𝟙 Δ[1]) ≫ ∂Δ[1].ι ▷ Δ[1] := by
      rw [lift_whiskerRight, const_comp]
      rfl
    rw [e, Category.assoc, hF]
    fin_cases i <;> (ext d t; rfl)
  refine CobordismGeneral.Localisation.homMk_eq_of_square (lift (snd _ _) (fst _ _) ≫ F) ea eb
    ?_ ?_ ?_ ?_
  · rw [← Category.assoc, comp_lift, lift_fst, lift_snd, hside 0, if_pos rfl,
      Equiv.apply_symm_apply]
  · rw [← Category.assoc, comp_lift, lift_fst, lift_snd, hside 1, if_neg (by decide),
      Equiv.apply_symm_apply]
  · rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
    exact F₀
  · rw [← Category.assoc, comp_lift, lift_fst, lift_snd]
    exact F₁

/-- If all maps from the terms of a colimit cocone to the members of a class closed under loops
agree in the homotopy category, so do all maps from its apex. -/
theorem subsingleton_hom_of_isColimitCocone (hC : IsStableCategory C)
    (hN : ∀ y ∈ N, ∀ w, IsSuspension C w y → w ∈ N)
    (hex : ∀ y : C _⦋0⦌, ∃ w, IsSuspension C w y)
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x)
    (hK : ∀ v, ∀ y ∈ N, Subsingleton (hoObj ((ι₀ ≫ h).app _ v) ⟶ hoObj y)) {y : C _⦋0⦌}
    (hy : y ∈ N) : Subsingleton (hoObj x ⟶ hoObj y) := by
  have := hC.quasicategory
  let P : Set (C _⦋0⦌) := {v | ∀ y ∈ N, Subsingleton (hoObj v ⟶ hoObj y)}
  have htriv := trivialFibrations_base_of_arrowsFill (P := P) (y := y)
    fun v hv n => arrowsFill_of_orthogonal hC hN hex hv hy n
  have hfill : ∀ g ∈ P, ∀ (m : ℕ)
      (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y)),
      f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm y) = SSet.const g →
        ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm y), ∂Δ[m].ι ≫ F = f ∧
          F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm y) = SSet.const g := by
    intro g hg m f hf
    let g' : (InfinityCat.fullSubcomplex C P : SSet.{u}) _⦋0⦌ :=
      ⟨g, (vertex_mem_fullSubcomplex_iff g).2 hg⟩
    have hg' : ∀ X : SSet.{u}, (SSet.const g' : X ⟶ _) ≫ (InfinityCat.fullSubcomplex C P).ι =
        SSet.const g := fun X => const_comp _ _
    have sq : CommSq
        (pullback.lift (SSet.const g') f (by rw [hg', hf]) :
          (∂Δ[m] : SSet.{u}) ⟶ overObjects (InfinityCat.fullSubcomplex C P).ι y)
        ∂Δ[m].ι (overObjects.base (InfinityCat.fullSubcomplex C P).ι y) (SSet.const g') :=
      ⟨(pullback.lift_fst _ _ _).trans (comp_const _ _).symm⟩
    have := htriv ∂Δ[m].ι (MorphismProperty.monomorphisms.infer_property _)
    refine ⟨sq.lift ≫ pullback.snd _ _, by rw [sq.fac_left_assoc, pullback.lift_snd], ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ (InfinityCat.fullSubcomplex C P).ι) sq.fac_right).trans (hg' _)
  have hx := exists_filler_of_isColimitCocone P hfill hh hK
  refine subsingleton_hom_of_arrowsFill_one fun R R₀ R₁ => ?_
  let f := overObjects.mk (F := 𝟙 C) (SSet.const x) R
    (by rw [R₀, Category.comp_id]) R₁
  obtain ⟨F, hF, hFx⟩ := hx 1 (f ≫ pullback.snd _ _) (by
    rw [Category.assoc, ← pullback.condition, Category.comp_id]
    exact overObjects.mk_base _ _ _ _)
  let g : (Δ[1] : SSet.{u}) ⟶ overObjects (𝟙 C) y :=
    pullback.lift (SSet.const x) F (by rw [hFx, Category.comp_id])
  refine ⟨overObjects.homotopy g, ?_, overObjects.ι₁_homotopy g, ?_⟩
  · rw [overObjects.ι₀_homotopy, Category.comp_id]
    exact pullback.lift_fst _ _ _
  · rw [← overObjects.homotopy_comp, ← overObjects.homotopy_mk (F := 𝟙 C)
      (SSet.const x) R (by rw [R₀, Category.comp_id]) R₁]
    refine congrArg overObjects.homotopy (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, comp_const]
      exact (overObjects.mk_base _ _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact hF

/-- **Left orthogonals of classes closed under loops are closed under small colimits.** -/
theorem isClosedUnderSmallColimits_leftOrthogonal (hC : IsStableCategory C)
    (hN : ∀ y ∈ N, ∀ w, IsSuspension C w y → w ∈ N)
    (hex : ∀ y : C _⦋0⦌, ∃ w, IsSuspension C w y) :
    IsClosedUnderSmallColimits.{w} C {v | ∀ y ∈ N, Subsingleton (hoObj v ⟶ hoObj y)} := by
  have := hC.quasicategory
  intro K _ p c hp hc y hy
  exact subsingleton_hom_of_isColimitCocone hC hN hex (isColimitCocone_of_sset hc)
    (fun v => by rw [ι₀_coconeCylinder]; exact hp v) hy

end InfinityCat
