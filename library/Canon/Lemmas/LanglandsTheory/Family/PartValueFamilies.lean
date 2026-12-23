import Canon.Lemmas.LanglandsTheory.Family.PartPointsGlue
import Canon.Lemmas.LanglandsTheory.Family.SectionEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# The families of the values at parts

The value of a section at a part has as family the section on the points from the space of the part
and as pointed set the positions of the part; the edge of a transport has as family the section on
the path.  An arrow over a map of pointed sets is the class of an edge over it.

## Main results

* `LanglandsTheory.familyAt_partValue`, `LanglandsTheory.edgeFamily_valueEdge`
* `LanglandsTheory.exists_edge_of_isHomLift`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The positions of a part as a vertex. -/
abbrev positionsVertex (x : SubOperation π σ) : NFin.{w} _⦋0⦌ :=
  (nerveMap (SubOperation.toFinPtd σ) : _ ⟶ NFin.{w}).app _ (nerveEquiv.symm x)

/-- The points from the space of a part lie over its base and its positions. -/
theorem toPoints_base (x : SubOperation π σ) :
    toPoints ω σ x ≫ partPoints.base ω β σ =
      lift (partSpace.base ω β x) (SSet.const (positionsVertex x)) := by
  rw [partPoints.base, comp_lift]
  refine congrArg₂ lift ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (toPoints_snd x))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap (SubOperation.toFinPtd σ)) (pullback.lift_fst _ _ _)).trans
        (SSet.const_comp _ _))

/-- The positions of a part, as the object of their pointed set. -/
theorem positionsVertex_eq (x : SubOperation π σ) :
    positionsVertex x = nerveEquiv.symm ((SubOperation.toFinPtd σ).obj x) :=
  ComposableArrows.ext₀ rfl

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- The family of the value at a part is the section on its space. -/
theorem familyAt_partValue (x : SubOperation π σ) :
    familyAt (SSet.yonedaEquiv (partValue x hs)) = toPoints ω σ x ≫ s := by
  have h := uncurry_partsValue (partVertex x) (fst _ _ ≫ pullback.snd _ _)
    (partVertex_toOperation x) _ (Category.assoc _ _ _) hs
  rw [uncurry_eq_familiesMap] at h
  have e : fst (partSpace ω x) (Δ[0] : SSet.{w}) ≫ familyAt (SSet.yonedaEquiv (partValue x hs)) =
      fst _ _ ≫ toPoints ω σ x ≫ s := by
    rw [← whiskerLeft_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine h.trans ((congrArg (· ≫ s) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _))
    · exact (pullback.lift_fst _ _ _).trans ((SSet.comp_const _ _).trans (Eq.symm
        ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (SSet.comp_const _ _)))))
    · rw [pullback.lift_snd, Category.assoc, toPoints, pullback.lift_snd]
  simpa using lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫= e

/-- Its pointed set is the positions of the part. -/
theorem pointedSetAt_partValue (x : SubOperation π σ) :
    pointedSetAt p (partSpace.base ω β x) (SSet.yonedaEquiv (partValue x hs)) =
      positionsVertex x := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv
    (partsValue_proj (partVertex x) _ (partVertex_toOperation x) _ (Category.assoc _ _ _) hs)).trans
    ?_
  exact (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)

variable {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)

/-- The family of the edge of a transport is the section on its path. -/
theorem edgeFamily_valueEdge :
    edgeFamily (h.valueEdge hs).edge =
      partsPoints (partEdge f) h.path h.path_toOperation ≫ s := by
  have e := uncurry_partsValue (partEdge f) h.path h.path_toOperation _ h.path_base hs
  rw [uncurry_eq_familiesMap] at e
  refine Eq.trans ?_ e
  exact congrArg (fun k => partSpace ω x ◁ k ≫ familiesMap p _) (Equiv.symm_apply_apply _ _)

/-- Its map of pointed sets is the map of positions. -/
theorem proj_valueEdge :
    (coCartesianSectionsProj p (partSpace.base ω β x ▷ NFin.{w})).app _ (h.valueEdge hs).edge =
      SSet.yonedaEquiv (partsPositions (partEdge f)) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (partsValue_proj (partEdge f) h.path h.path_toOperation _ h.path_base hs))

/-- The map of positions along a map of parts. -/
theorem yonedaEquiv_partsPositions {a b : SubOperation π σ} (g : a ⟶ b) :
    SSet.yonedaEquiv (partsPositions (partEdge g)) =
      ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map g) := by
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Quasicategory B]

/-- An arrow of sections over a map of pointed sets is the class of an edge over it. -/
theorem exists_edge_of_isHomLift (hp : InnerFibration p) {K : SSet.{w}} {a : K ⟶ B}
    {u v : (sectionsOn p a) _⦋0⦌} {R S : FinPtd.{w}} (g : R ⟶ S)
    (θ : HomotopyCategory.mk u ⟶ (HomotopyCategory.mk v : SectionsHo p a))
    (hθ : (sectionsIndex p a).IsHomLift g θ) :
    ∃ e : Edge u v, HomotopyCategory.homMk e.toTruncated = θ ∧
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge = ComposableArrows.mk₁ g := by
  have := hp
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := quasicategory_coCartesianSections_of_innerFibration p (a ▷ NFin.{w})
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq θ
  refine ⟨e, rfl, (mk₁_arrowBelow _ e).symm.trans ?_⟩
  have hm := indexFunctor_map (D := FinPtd.{w}) (coCartesianSectionsProj p (a ▷ NFin.{w})) e
  subst_hom_lift (sectionsIndex p a) g (HomotopyCategory.homMk e.toTruncated)
  exact congrArg ComposableArrows.mk₁ hm.symm

omit [Quasicategory B] in
/-- An edge of sections over the constant map of pointed sets lifts the identity. -/
theorem isHomLift_id_of_proj_eq {K : SSet.{w}} {a : K ⟶ B} {u v : (sectionsOn p a) _⦋0⦌}
    (e : Edge u v) {R : FinPtd.{w}}
    (he : (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge =
      SSet.yonedaEquiv (SSet.const (nerveEquiv.symm R) : (Δ[1] : SSet.{w}) ⟶ NFin.{w})) :
    (sectionsIndex p a).IsHomLift (𝟙 R) (HomotopyCategory.homMk e.toTruncated) := by
  refine isHomLift_homMk _ e _ (he.trans ?_)
  refine (const_app_one (A := (Δ[1] : SSet.{w})) (K := NFin.{w}) (nerveEquiv.symm R)
    (SSet.yonedaEquiv (𝟙 _))).trans ?_
  exact nerve.σ₀_mk₀_eq R

/-- An arrow over a map of pointed sets followed by one over an identity is that of an edge over
the map followed by any invertible arrow over the identity. -/
theorem exists_edge_comp_eq (hp : InnerFibration p) {K : SSet.{w}} {a : K ⟶ B}
    {u v v' v'' : (sectionsOn p a) _⦋0⦌} {R S : FinPtd.{w}} (g : R ⟶ S)
    (θ : HomotopyCategory.mk u ⟶ (HomotopyCategory.mk v : SectionsHo p a))
    (k : HomotopyCategory.mk v ⟶ (HomotopyCategory.mk v' : SectionsHo p a))
    (j : HomotopyCategory.mk v'' ⟶ (HomotopyCategory.mk v' : SectionsHo p a))
    [(sectionsIndex p a).IsHomLift g θ] [(sectionsIndex p a).IsHomLift (𝟙 S) k]
    [(sectionsIndex p a).IsHomLift (𝟙 S) j] [IsIso j] :
    ∃ e : Edge u v'', HomotopyCategory.homMk e.toTruncated ≫ j = θ ≫ k ∧
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge = ComposableArrows.mk₁ g := by
  have : (sectionsIndex p a).IsHomLift (g ≫ inv (𝟙 S)) ((θ ≫ k) ≫ inv j) := inferInstance
  rw [IsIso.inv_id, Category.comp_id] at this
  obtain ⟨e, he, hn⟩ := exists_edge_of_isHomLift hp g _ this
  exact ⟨e, by rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id], hn⟩

end LanglandsTheory
