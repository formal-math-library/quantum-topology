import Canon.Lemmas.CategoryTheory.FiberedCategory.SectionArrows
import Canon.Lemmas.InfinityCat.CoreflectionSectionsFinal
import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.StableSections.Values

/-!
# The arrows between the values of sections

The values of the sections of an inner fibration `p : X ⟶ N(C)` at the objects of `C` are objects
of the homotopy category of `X` over these objects, and an arrow of `C` gives natural arrows
between them, the images of its edge.

## Main definitions and results

* `InfinityCat.FreeSections.value`, `InfinityCat.FreeSections.valueArrows`.
* `InfinityCat.FreeSections.arrow_app`: the arrow is the image of the edge.
* `InfinityCat.FreeSections.isStronglyCocartesian_valueArrows`: coCartesian sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)

noncomputable section

namespace InfinityCat.FreeSections

variable {C : Type u} [Category.{0} C] {X : SSet.{u}} (p : X ⟶ nerve C)
  (P : Set (((ihom (nerve C)).obj X) _⦋0⦌))

/-- The sections of `p` with values in `P`. -/
abbrev sectionsIn : ((ihom (nerve C)).obj X).Subcomplex :=
  fullSections p (𝟙 (nerve C)) P

/-- The value of a section at an object. -/
abbrev value (c : C) : (sectionsIn p P : SSet.{u}) ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u}) :=
  fullSectionsValue p (𝟙 (nerve C)) P (nerveEquiv.symm c)

/-- The value, in `X`, is the evaluation. -/
theorem value_ι (c : C) : value p P c ≫ (fibre p (nerveEquiv.symm c)).ι =
    (sectionsIn p P).ι ≫ SSet.evalAt X (nerveEquiv.symm c) := by
  ext d a
  rfl

/-- The values along the edge of an arrow. -/
def valueHomotopy {c d : C} (θ : c ⟶ d) : (sectionsIn p P : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  (sectionsIn p P).ι ▷ Δ[1] ≫ evalAtEdge X (nerve.edgeMk θ)

/-- It starts at the value at the source. -/
theorem ι₀_valueHomotopy {c d : C} (θ : c ⟶ d) :
    ι₀ ≫ valueHomotopy p P θ = value p P c ≫ (fibre p (nerveEquiv.symm c)).ι := by
  rw [value_ι, valueHomotopy, ← Category.assoc, show ι₀ ≫ (sectionsIn p P).ι ▷ Δ[1] =
    (sectionsIn p P).ι ≫ ι₀ from CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc]
  exact congrArg ((sectionsIn p P).ι ≫ ·) (ι₀_evalAtEdge X _)

/-- It ends at the value at the target. -/
theorem ι₁_valueHomotopy {c d : C} (θ : c ⟶ d) :
    ι₁ ≫ valueHomotopy p P θ = value p P d ≫ (fibre p (nerveEquiv.symm d)).ι := by
  rw [value_ι, valueHomotopy, ← Category.assoc, show ι₁ ≫ (sectionsIn p P).ι ▷ Δ[1] =
    (sectionsIn p P).ι ≫ ι₁ from CartesianMonoidalCategory.hom_ext _ _ rfl rfl, Category.assoc]
  exact congrArg ((sectionsIn p P).ι ≫ ·) (ι₁_evalAtEdge X _)

/-- The component of the values along an edge at a section is the image of the edge. -/
theorem component_valueHomotopy {c d : C} (θ : c ⟶ d) (M : (sectionsIn p P : SSet.{u}) _⦋0⦌) :
    (MapEdge.component (valueHomotopy p P θ) (ι₀_valueHomotopy p P θ) (ι₁_valueHomotopy p P θ)
      M).edge = ((homVertexEquiv _ X).symm M.1).app _ (nerve.edgeMk θ).edge := by
  change SSet.yonedaEquiv (lift (SSet.const M) (𝟙 Δ[1]) ≫ valueHomotopy p P θ) = _
  rw [valueHomotopy, lift_whiskerRight_assoc, const_comp]
  exact component_evalAtEdge X (nerve.edgeMk θ) M.1

/-- The homotopy category of a fibre, in that of `X`. -/
abbrev fibreι (c : C) : ((truncation 2).obj (fibre p (nerveEquiv.symm c) : SSet.{u})).HomotopyCategory ⥤
    ((truncation 2).obj X).HomotopyCategory :=
  mapHo (fibre p (nerveEquiv.symm c)).ι

variable [InnerFibration p]

/-- The homotopy category of a fibre is the fibre of that of `X`. -/
theorem isFibreModel_fibreι (c : C) : (indexFunctor p).IsFibreModel c (fibreι p c) :=
  isFibreModel_fibreHo (p := p) c

/-- The arrows between the values along an arrow of `C`. -/
def arrow {c d : C} (θ : c ⟶ d) :
    mapHo (value p P c) ⋙ fibreι p c ⟶ mapHo (value p P d) ⋙ fibreι p d :=
  haveI := quasicategory_of_innerFibration p
  eqToHom (mapHo_comp _ _).symm ≫
    homotopyHo (valueHomotopy p P θ) (ι₀_valueHomotopy p P θ) (ι₁_valueHomotopy p P θ) ≫
      eqToHom (mapHo_comp _ _)

/-- **The arrow at a section is the image of the edge of `θ`.** -/
theorem arrow_app {c d : C} (θ : c ⟶ d) (M : (sectionsIn p P : SSet.{u}) _⦋0⦌) :
    (arrow p P θ).app (HomotopyCategory.mk M) =
      HomotopyCategory.homMk (MapEdge.component (valueHomotopy p P θ) (ι₀_valueHomotopy p P θ)
        (ι₁_valueHomotopy p P θ) M).toTruncated := by
  rw [arrow, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The arrows lie over the arrows of `C`. -/
theorem isHomLift_arrow {c d : C} (θ : c ⟶ d)
    (M : ((truncation 2).obj (sectionsIn p P : SSet.{u})).HomotopyCategory) :
    (indexFunctor p).IsHomLift θ ((arrow p P θ).app M) := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
  rw [show (arrow p P θ).app _ = _ from arrow_app p P θ M]
  refine isHomLift_homMk p _ θ ((congrArg (p.app _) (component_valueHomotopy p P θ M)).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ M)) (op ⦋1⦌))
    (nerve.edgeMk θ).edge

/-- The values at the objects, with the arrows between them. -/
def valueArrows : SectionArrows (indexFunctor p) (fun c => fibreι p c)
    (fun c => mapHo (value p P c)) where
  arrow θ := arrow p P θ
  isHomLift θ M := isHomLift_arrow p P θ M
  arrow_id c M := by
    obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
    refine (arrow_app p P _ M).trans ?_
    refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
    refine congrArg HomotopyCategory.homMk (congrArg Edge.toTruncated (Edge.ext ?_))
    refine (component_valueHomotopy p P (𝟙 c) M).trans ?_
    refine (congrArg (((homVertexEquiv _ X).symm M.1).app (op ⦋1⦌)) ?_).trans
      ((σ_naturality_apply ((homVertexEquiv _ X).symm M.1) 0 (nerveEquiv.symm c)).trans ?_)
    · exact (mk₁_id_eq (nerveEquiv.symm c)).trans rfl
    · exact congrArg (X.σ 0) (fullSectionsValue_app_val (nerveEquiv.symm c) M).symm
  arrow_comp {c d e} θ θ' M := by
    obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
    refine ((congrArg₂ (· ≫ ·) (arrow_app p P θ M) (arrow_app p P θ' M)).trans ?_).trans
      (arrow_app p P (θ ≫ θ') M).symm
    let g := (homVertexEquiv _ X).symm M.1
    have := quasicategory_of_innerFibration p
    refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
      (g.app _ (ComposableArrows.mk₂ θ θ')) ?_ ?_ ?_).toTruncated
    · exact ((δ_naturality_apply g 2 _).symm.trans
        (congrArg (g.app _) (nerve.δ₂_mk₂_eq θ θ'))).trans (component_valueHomotopy p P θ M).symm
    · exact ((δ_naturality_apply g 0 _).symm.trans
        (congrArg (g.app _) (nerve.δ₀_mk₂_eq θ θ'))).trans (component_valueHomotopy p P θ' M).symm
    · exact ((δ_naturality_apply g 1 _).symm.trans
        (congrArg (g.app _) (nerve.δ₁_mk₂_eq θ θ'))).trans
          (component_valueHomotopy p P (θ ≫ θ') M).symm

/-- A section with coCartesian edges has strongly cocartesian arrows. -/
theorem isStronglyCocartesian_valueArrows {x : (sectionsIn p P : SSet.{u}) _⦋0⦌}
    (hx : ∀ {c d : C} (θ : c ⟶ d),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm x.1).app _ (nerve.edgeMk θ).edge))
    {c d : C} (θ : c ⟶ d) :
    (indexFunctor p).IsStronglyCocartesian θ
      (((valueArrows p P).arrow θ).app (HomotopyCategory.mk x)) := by
  have := quasicategory_of_innerFibration p
  change (indexFunctor p).IsStronglyCocartesian θ ((arrow p P θ).app _)
  rw [arrow_app]
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk ?_ θ ?_
  · rw [component_valueHomotopy]
    exact hx θ
  · rw [component_valueHomotopy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ x)) (op ⦋1⦌))
      (nerve.edgeMk θ).edge

end InfinityCat.FreeSections
