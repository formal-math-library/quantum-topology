import Canon.Lemmas.InfinityCat.ColimitRetract
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Strict transformations of diagrams in the homotopy category of maps

Let `Φ` be a map from the nerve of a category `A` to a quasicategory `C`.  A transformation of
functors `J ⥤ A` gives a homotopy of maps out of the nerve of `J`, and its class is functorial.
So a strict retract of a cocone that goes to a colimit cocone goes to a colimit cocone, when its
diagram has a colimit.

## Main results

* `InfinityCat.transformationHomotopy`, `InfinityCat.cls_transformationHomotopy_comp`
* `InfinityCat.isColimitCocone_of_strict_retract`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {J : Type (u + 1)} [Category.{0} J] {A : Type (u + 1)} [Category.{u} A]

/-- The value of chains of functors at chains of objects. -/
def evalChains (J : Type (u + 1)) [Category.{0} J] (A : Type (u + 1)) [Category.{u} A] :
    (nerve J : SSet.{u + 1}) ⊗ (nerve (J ⥤ A) : SSet.{u + 1}) ⟶ (nerve A : SSet.{u + 1}) where
  app d := ↾fun (p : ComposableArrows J d.unop.len × ComposableArrows (J ⥤ A) d.unop.len) =>
    (Functor.prod' p.2 p.1 ⋙ Functor.uncurry.obj (𝟭 (J ⥤ A)) : ComposableArrows A d.unop.len)
  naturality _ _ _ := rfl

/-- The map of nerves of a diagram. -/
def diagramChains (F : J ⥤ A) : (nerve J : SSet.{u + 1}) ⟶ (nerve A : SSet.{u + 1}) where
  app d := ↾fun (x : ComposableArrows J d.unop.len) =>
    (x ⋙ F : ComposableArrows A d.unop.len)
  naturality _ _ _ := rfl

/-- The chains of a constant diagram are constant. -/
theorem diagramChains_const (Y : A) :
    diagramChains ((Functor.const J).obj Y) = SSet.const (nerveEquiv.symm Y) := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- A transformation of constant functors has the same ends everywhere. -/
theorem mk₁_const_obj {Y Z : A} (g : Y ⟶ Z) (a : Fin 2) (X : J) :
    ((ComposableArrows.mk₁ ((Functor.const J).map g)).obj a).obj X =
      (ComposableArrows.mk₁ g).obj a := by
  fin_cases a <;> rfl

/-- A transformation of constant functors has the same components everywhere. -/
theorem mk₁_const_map_app {Y Z : A} (g : Y ⟶ Z) {a b : Fin 2} (h : a ⟶ b) {X X' : J}
    (φ : X ⟶ X') :
    HEq (((ComposableArrows.mk₁ ((Functor.const J).map g)).map h).app X ≫
        ((ComposableArrows.mk₁ ((Functor.const J).map g)).obj b).map φ)
      ((ComposableArrows.mk₁ g).map h) := by
  fin_cases a <;> fin_cases b
  · exact heq_of_eq (Category.comp_id _)
  · exact heq_of_eq (Category.comp_id _)
  · exact absurd (leOfHom h) (by decide)
  · exact heq_of_eq (Category.comp_id _)

variable {C : SSet.{u + 1}} (Φ : (nerve A : SSet.{u + 1}) ⟶ C)

/-- The homotopy of a transformation. -/
def transformationHomotopy {F G : J ⥤ A} (α : F ⟶ G) :
    (nerve J : SSet.{u + 1}) ⊗ Δ[1] ⟶ C :=
  (nerve J ◁ SSet.yonedaEquiv.symm (nerve.edgeMk α).edge) ≫ evalChains J A ≫ Φ

/-- Evaluation at a functor. -/
theorem lift_const_evalChains (F : J ⥤ A) :
    lift (𝟙 (nerve J : SSet.{u + 1})) (SSet.const (nerveEquiv.symm F)) ≫ evalChains J A =
      diagramChains F := by
  ext d x
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (Category.id_comp _)

theorem ι₀_transformationHomotopy {F G : J ⥤ A} (α : F ⟶ G) :
    ι₀ ≫ transformationHomotopy Φ α = diagramChains F ≫ Φ := by
  have e : ι₀ ≫ (nerve J ◁ SSet.yonedaEquiv.symm (nerve.edgeMk α).edge) =
      lift (𝟙 (nerve J : SSet.{u + 1})) (SSet.const (nerveEquiv.symm F)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc,
      show ι₀ ≫ snd (nerve J : SSet.{u + 1}) Δ[1] =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) from lift_snd _ _, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  rw [transformationHomotopy, ← Category.assoc, e, ← Category.assoc, lift_const_evalChains]

theorem ι₁_transformationHomotopy {F G : J ⥤ A} (α : F ⟶ G) :
    ι₁ ≫ transformationHomotopy Φ α = diagramChains G ≫ Φ := by
  have e : ι₁ ≫ (nerve J ◁ SSet.yonedaEquiv.symm (nerve.edgeMk α).edge) =
      lift (𝟙 (nerve J : SSet.{u + 1})) (SSet.const (nerveEquiv.symm G)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc,
      show ι₁ ≫ snd (nerve J : SSet.{u + 1}) Δ[1] =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) from lift_snd _ _, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  rw [transformationHomotopy, ← Category.assoc, e, ← Category.assoc, lift_const_evalChains]

/-- The homotopy of the identity is constant. -/
theorem transformationHomotopy_id (F : J ⥤ A) :
    transformationHomotopy Φ (𝟙 F) = fst _ _ ≫ diagramChains F ≫ Φ := by
  have e : SSet.yonedaEquiv.symm (nerve.edgeMk (𝟙 F)).edge =
      (SSet.const (nerveEquiv.symm F) : Δ[1] ⟶ nerve (J ⥤ A)) := by
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((congrArg SSet.Edge.edge (nerve.edgeMk_id F)).trans (Eq.trans rfl
        (@const_app_edge (nerve (J ⥤ A) : SSet.{u + 1}) _ (nerveEquiv.symm F)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).symm)))
  have e' : (nerve J : SSet.{u + 1}) ◁ (SSet.const (nerveEquiv.symm F) : Δ[1] ⟶ nerve (J ⥤ A)) =
      fst _ _ ≫ lift (𝟙 _) (SSet.const (nerveEquiv.symm F)) := by
    ext d ⟨x, t⟩ <;> rfl
  rw [transformationHomotopy, e, e', Category.assoc, ← Category.assoc _ (evalChains J A),
    lift_const_evalChains]

/-- The homotopy of a transformation of constant functors is that of its edge. -/
theorem transformationHomotopy_const {Y Z : A} (g : Y ⟶ Z) :
    transformationHomotopy (J := J) Φ ((Functor.const J).map g) =
      constEdge (nerve J) ((nerve.edgeMk g).map Φ) := by
  have e : (nerve J ◁ SSet.yonedaEquiv.symm (nerve.edgeMk ((Functor.const J).map g)).edge) ≫
      evalChains J A = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk g).edge := by
    ext d ⟨x, t⟩
    refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
    · exact mk₁_const_obj g ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.obj i)
        ((x : ComposableArrows J d.unop.len).obj i)
    · exact mk₁_const_map_app g
        ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.map f)
        ((x : ComposableArrows J d.unop.len).map f)
  rw [transformationHomotopy, ← Category.assoc, e, Category.assoc, constEdge]
  exact congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp _ _)

variable [Quasicategory C]

/-- The class of the homotopy of a composite is the composite of the classes. -/
theorem cls_transformationHomotopy_comp {F G H : J ⥤ A} (α : F ⟶ G) (β : G ⟶ H)
    {f g h : (nerve J : SSet.{u + 1}) ⟶ C}
    (a₀ : ι₀ ≫ transformationHomotopy Φ α = f) (a₁ : ι₁ ≫ transformationHomotopy Φ α = g)
    (b₀ : ι₀ ≫ transformationHomotopy Φ β = g) (b₁ : ι₁ ≫ transformationHomotopy Φ β = h)
    (c₀ : ι₀ ≫ transformationHomotopy Φ (α ≫ β) = f)
    (c₁ : ι₁ ≫ transformationHomotopy Φ (α ≫ β) = h) :
    cls _ a₀ a₁ ≫ cls _ b₀ b₁ = cls _ c₀ c₁ := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff α β (α ≫ β)).2 rfl
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
    ⟨(nerve J ◁ SSet.yonedaEquiv.symm s.simplex) ≫ evalChains J A ≫ Φ, ?_, ?_, ?_⟩
  all_goals rw [← whiskerLeft_comp_assoc, SSet.δ_comp_yonedaEquiv_symm, transformationHomotopy]
  · rw [s.d₂]
  · rw [s.d₀]
  · rw [s.d₁]

/-- **A strict retract of a colimit cocone is one**, when its diagram has a colimit. -/
theorem isColimitCocone_of_strict_retract {D D' : J ⥤ A} {Q Q' : A}
    (c : D ⟶ (Functor.const J).obj Q) (c' : D' ⟶ (Functor.const J).obj Q')
    (i : D ⟶ D') (r : D' ⟶ D) (s : Q ⟶ Q') (π : Q' ⟶ Q) (hir : i ≫ r = 𝟙 D)
    (hi : i ≫ c' = c ≫ (Functor.const J).map s) (hr : r ≫ c = c' ≫ (Functor.const J).map π)
    (hsπ : s ≫ π = 𝟙 Q)
    (hcol : ∃ h z, ι₀ ≫ h = diagramChains D ≫ Φ ∧ IsColimitCocone h z)
    (hc' : IsColimitCocone (transformationHomotopy Φ c') (Φ.app _ (nerveEquiv.symm Q'))) :
    IsColimitCocone (transformationHomotopy Φ c) (Φ.app _ (nerveEquiv.symm Q)) := by
  have hconst : ∀ Y : A, diagramChains ((Functor.const J).obj Y) ≫ Φ =
      SSet.const (Φ.app _ (nerveEquiv.symm Y)) := fun Y => by
    exact (congrArg (· ≫ Φ) (diagramChains_const Y)).trans (const_comp _ _)
  obtain ⟨h, z, h₀, hh⟩ := hcol
  refine IsColimitCocone.of_retract hh h₀ hh.1 hc' (ι₀_transformationHomotopy Φ c')
    ((ι₁_transformationHomotopy Φ c').trans (hconst Q')) (ι₀_transformationHomotopy Φ c)
    ((ι₁_transformationHomotopy Φ c).trans (hconst Q))
    (cls _ (ι₀_transformationHomotopy Φ i) (ι₁_transformationHomotopy Φ i))
    (cls _ (ι₀_transformationHomotopy Φ r) (ι₁_transformationHomotopy Φ r)) ?_
    ((nerve.edgeMk s).map Φ) ((nerve.edgeMk π).map Φ) ?_ ?_ ?_
  · rw [cls_transformationHomotopy_comp Φ i r _ _ _ _
      (by rw [hir]; exact ι₀_transformationHomotopy Φ _)
      (by rw [hir]; exact ι₁_transformationHomotopy Φ _)]
    simp only [hir, transformationHomotopy_id]
    exact MapEdge.cls_fst _ _ _
  · have hs : constCls (nerve J) ((nerve.edgeMk s).map Φ) =
        cls (transformationHomotopy Φ ((Functor.const J).map s))
          ((ι₀_transformationHomotopy Φ _).trans (hconst Q))
          ((ι₁_transformationHomotopy Φ _).trans (hconst Q')) := by
      simp only [transformationHomotopy_const]
      rfl
    rw [hs, cls_transformationHomotopy_comp Φ i c' _ _ _ _ (ι₀_transformationHomotopy Φ _)
        ((ι₁_transformationHomotopy Φ _).trans (hconst Q')),
      cls_transformationHomotopy_comp Φ c _ _ _ _ _ (ι₀_transformationHomotopy Φ _)
        ((ι₁_transformationHomotopy Φ _).trans (hconst Q'))]
    simp only [hi]
  · have hs : constCls (nerve J) ((nerve.edgeMk π).map Φ) =
        cls (transformationHomotopy Φ ((Functor.const J).map π))
          ((ι₀_transformationHomotopy Φ _).trans (hconst Q'))
          ((ι₁_transformationHomotopy Φ _).trans (hconst Q)) := by
      simp only [transformationHomotopy_const]
      rfl
    rw [hs, cls_transformationHomotopy_comp Φ r c _ _ _ _ (ι₀_transformationHomotopy Φ _)
        ((ι₁_transformationHomotopy Φ _).trans (hconst Q)),
      cls_transformationHomotopy_comp Φ c' _ _ _ _ _ (ι₀_transformationHomotopy Φ _)
        ((ι₁_transformationHomotopy Φ _).trans (hconst Q))]
    simp only [hr]
  · obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff s π (𝟙 Q)).2 hsπ
    refine (Truncated.HomotopyCategory.homMk_comp_homMk (t.map Φ).toTruncated).trans ?_
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _)
    exact congrArg (fun e : Edge (Φ.app _ (nerveEquiv.symm Q)) (Φ.app _ (nerveEquiv.symm Q)) =>
      Truncated.HomotopyCategory.homMk e.toTruncated)
      ((congrArg (fun e => Edge.map e Φ) (nerve.edgeMk_id Q)).trans (Edge.map_id _ _))

end InfinityCat
