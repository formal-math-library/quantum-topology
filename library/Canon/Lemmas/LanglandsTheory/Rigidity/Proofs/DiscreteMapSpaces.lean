import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Quasicategories with discrete mapping spaces

If in a quasicategory every sphere of dimension at least one in every mapping space fills, the
map to the nerve of the homotopy category is a trivial fibration.

## Main results

* `LanglandsTheory.exists_trivialFibration_toNerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  MorphismProperty InfinityCat

namespace LanglandsTheory

variable {P : SSet.{u}} [Quasicategory P]

omit [Quasicategory P] in
/-- The edge of the image of a vertex of a mapping space is the image of its edge. -/
theorem edge_comp_mapSpaceMap {D : SSet.{u}} (F : P ⟶ D) {x y : P _⦋0⦌}
    (g : (Δ[0] : SSet.{u}) ⟶ P.mapSpace x y) :
    mapSpace.edge (g ≫ mapSpaceMap F x y) = (mapSpace.edge g).map F := by
  refine Edge.ext ?_
  change yonedaEquiv (lift (𝟙 Δ[1]) _ ≫ mapSpace.arrows (g ≫ mapSpaceMap F x y)) = _
  rw [arrows_comp_mapSpaceMap, ← Category.assoc, yonedaEquiv_comp]
  rfl

/-- Vertices of a mapping space whose edges have one class are joined by a homotopy. -/
theorem nonempty_homotopy_of_homMk_edge_eq {x y : P _⦋0⦌}
    {a b : (Δ[0] : SSet.{u}) ⟶ P.mapSpace x y}
    (h : Truncated.HomotopyCategory.homMk (mapSpace.edge a).toTruncated =
      Truncated.HomotopyCategory.homMk (mapSpace.edge b).toTruncated) :
    Nonempty (SSet.Homotopy a b) := by
  have key : ∀ g : (Δ[0] : SSet.{u}) ⟶ P.mapSpace x y,
      MappingClass.cls g = constCls Δ[0] (mapSpace.edge g) := fun g => by
    unfold MappingClass.cls constCls
    congr 1
    unfold MappingClass.cylinder constEdge
    refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.symm_apply_apply
      (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ mapSpace.arrows g)).symm)
    refine (congrArg (· ≫ mapSpace.arrows g) ?_).trans (Category.assoc _ _ _)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact MappingClass.cls_eq_cls_iff.1
    ((key a).trans ((constCls_eq_of_homMk_eq _ h).trans (key b).symm))

/-- A map of mapping spaces that lifts against monomorphisms is a homotopy equivalence. -/
theorem isHomotopyEquivalence_mapSpaceMap {D : SSet.{u}} (F : P ⟶ D) (x y : P _⦋0⦌)
    [Quasicategory D] (hF : (monomorphisms SSet.{u}).rlp (mapSpaceMap F x y)) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y) := by
  obtain ⟨g, H, hg, h₀, h₁, -⟩ := exists_section_homotopy_over (mapSpaceMap F x y)
    fun n => hF _ (monomorphisms.infer_property _)
  have e : MappingClass.cls (mapSpaceMap F x y ≫ g) = MappingClass.cls (𝟙 _) :=
    (MappingClass.cls_eq_cls_of_homotopy (C := P)
      { h := H, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }).symm
  exact ⟨g, MappingClass.nonempty_homotopy_of_cls_eq e,
    by rw [hg]; exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩⟩

/-- If the spheres of positive dimension in the mapping spaces of a quasicategory fill, then its
map to the nerve of its homotopy category is a trivial fibration. -/
theorem exists_trivialFibration_toNerve
    (hfill : ∀ (x y : P _⦋0⦌) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ P.mapSpace x y),
      ∃ σ : Δ[n + 2] ⟶ P.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β) :
    ∃ η : P ⟶ nerve ((truncation 2).obj P).HomotopyCategory,
      (∀ {x y : P _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated)) ∧
      (monomorphisms SSet.{u}).rlp η := by
  obtain ⟨η, hη⟩ := exists_toNerve_homotopyCategory P
  refine ⟨η, hη, ?_⟩
  have hobj : ∀ x : P _⦋0⦌, nerveEquiv (η.app _ x) = Truncated.HomotopyCategory.mk x :=
    fun x => congrArg Arrow.leftFunc.obj (hη (Edge.id x))
  have hsurj : Function.Surjective (η.app (op ⦋0⦌)) := fun a => by
    obtain ⟨x, hx⟩ : ∃ x : P _⦋0⦌, Truncated.HomotopyCategory.mk x = nerveEquiv a :=
      ⟨(nerveEquiv a).as.as, rfl⟩
    exact ⟨x, nerveEquiv.injective ((hobj x).trans hx)⟩
  have hhom : ∀ {x y : P _⦋0⦌} (e e' : Edge x y), e.map η = e'.map η ↔
      Truncated.HomotopyCategory.homMk e.toTruncated =
        Truncated.HomotopyCategory.homMk e'.toTruncated := fun e e' => by
    refine ⟨fun h => ?_, fun h => nerve.homEquiv.injective ?_⟩
    · exact Arrow.mk_injective _ _ ((hη e).symm.trans ((congrArg (fun t => Arrow.mk
        (nerve.homEquiv t)) h).trans (hη e')))
    · exact Arrow.mk_injective _ _ ((hη e).trans ((congrArg Arrow.mk h).trans (hη e').symm))
  have hfull : ∀ {x y : P _⦋0⦌} (f : Edge (η.app _ x) (η.app _ y)),
      ∃ e : Edge x y, e.map η = f := fun {x y} f => by
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := P)
      (eqToHom (hobj x).symm ≫ nerve.homEquiv f ≫ eqToHom (hobj y))
    refine ⟨e, nerve.homEquiv.injective (Arrow.mk_injective _ _ ((hη e).trans ?_))⟩
    rw [he]
    refine Arrow.ext (hobj x).symm (hobj y).symm ?_
    simp
  have hff : IsFullyFaithful η := isFullyFaithful_iff.2 fun x y => by
    refine isHomotopyEquivalence_mapSpaceMap η x y ?_
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {β τ} sq => ?_⟩
    suffices ∃ σ : Δ[m] ⟶ P.mapSpace x y, ∂Δ[m].ι ≫ σ = β ∧
        ∃ v, SSet.const v ≫ σ ≫ mapSpaceMap η x y = (SSet.const v : Δ[0] ⟶ Δ[m]) ≫ τ by
      obtain ⟨σ, h₁, v, h₂⟩ := this
      exact ⟨⟨⟨σ, h₁, (mapSpace.nerve_eq_from_comp (σ ≫ mapSpaceMap η x y) v).trans
        ((congrArg (_ ≫ ·) h₂).trans (mapSpace.nerve_eq_from_comp τ v).symm)⟩⟩⟩
    match m, β, τ, sq with
    | 0, β, τ, _ =>
      obtain ⟨e, he⟩ := hfull (mapSpace.edge τ)
      obtain ⟨g, hg⟩ := mapSpace.edge_bijective.2 e
      refine ⟨g, boundary.hom_ext₀, stdSimplex.obj₀Equiv.symm 0, congrArg (_ ≫ ·) ?_⟩
      exact mapSpace.edge_bijective.1 ((edge_comp_mapSpaceMap η g).trans (hg ▸ he))
    | 1, β, τ, sq =>
      let v : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ P.mapSpace x y) := fun i =>
        boundary.ι i ≫ β
      have hv : ∀ i, v i ≫ mapSpaceMap η x y = stdSimplex.δ i ≫ τ := fun i => by
        rw [Category.assoc, sq.w, ← Category.assoc, boundary.ι_ι]
      have hvv : v 1 ≫ mapSpaceMap η x y = v 0 ≫ mapSpaceMap η x y := by
        refine (hv 1).trans (Eq.trans ?_ (hv 0).symm)
        rw [mapSpace.nerve_eq_from_comp τ (stdSimplex.obj₀Equiv.symm 0)]
        simp only [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from _)
          (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from _)]
      obtain ⟨H⟩ := nonempty_homotopy_of_homMk_edge_eq ((hhom _ _).1
        (((edge_comp_mapSpaceMap η (v 1)).symm.trans
          (congrArg mapSpace.edge hvv)).trans (edge_comp_mapSpaceMap η (v 0))))
      have e₁ : stdSimplex.δ (1 : Fin 2) ≫
          lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) = ι₀ := by
        rw [stdSimplex.δ_one_eq_const, comp_lift, Category.comp_id]
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      have e₀ : stdSimplex.δ (0 : Fin 2) ≫
          lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) = ι₁ := by
        rw [stdSimplex.δ_zero_eq_const, comp_lift, Category.comp_id]
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      refine ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H.h, ?_,
        stdSimplex.obj₀Equiv.symm 1, ?_⟩
      · refine boundary.hom_ext fun i => ?_
        rw [← Category.assoc, boundary.ι_ι]
        fin_cases i
        · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.h) e₀).trans H.h₁)
        · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.h) e₁).trans H.h₀)
      · rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, ← Category.assoc, e₀, H.h₁, hv]
    | n + 2, β, τ, sq =>
      obtain ⟨σ, hσ⟩ := hfill x y n β
      refine ⟨σ, hσ, stdSimplex.obj₀Equiv.symm 0, ?_⟩
      have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n + 2]) =
          SSet.const (boundaryVertex (n + 1) 0) ≫ ∂Δ[n + 2].ι := by
        refine (congrArg SSet.const ?_).trans (const_comp _ _).symm
        rfl
      rw [hc, Category.assoc, Category.assoc, ← sq.w, reassoc_of% hσ]
  have := innerFibration_of_quasicategory_nerve η
  exact rlp_of_isHomEquivalence (isFullyFaithful_iff_isHomEquivalence.1 hff) hsurj

end LanglandsTheory
