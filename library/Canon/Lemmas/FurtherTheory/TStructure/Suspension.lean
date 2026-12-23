import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Suspensions up to equivalence

A diagram in a quasicategory can be moved to one that has an equivalent object at one vertex and
the same object at a second one.  So suspensions only depend on the equivalence classes of the two
objects, and a first shift is the same as a suspension.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `FurtherTheory.exists_diagram_vertex_eq`: moving one of two vertices.
* `FurtherTheory.isSuspension_of_iso`, `FurtherTheory.isShift_one_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FurtherTheory

variable {C : SSet.{u}}

/-- The simplicial set with two points. -/
private abbrev twoPoints : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The map from two points that takes two given values. -/
private def pairMap {X : SSet.{u}} (x y : X _⦋0⦌) : twoPoints.{u} ⟶ X where
  app n := ↾fun b => X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (if b.down then y else x)
  naturality m n f := by
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    have h : (SimplexCategory.const n.unop ⦋0⦌ 0).op =
        (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ f :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact (congrArg (fun g => X.map g (if b.down then y else x)) h).trans
      (Functor.map_comp_apply _ _ _ _)

private theorem pairMap_comp {X Y : SSet.{u}} (x y : X _⦋0⦌) (f : X ⟶ Y) :
    pairMap x y ≫ f = pairMap (f.app _ x) (f.app _ y) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨b⟩ => ?_
  cases b <;> exact NatTrans.naturality_apply f _ _

private theorem pairMap_app {X : SSet.{u}} (x y : X _⦋0⦌) (b : ULift.{u} Bool) :
    (pairMap x y).app (op ⦋0⦌) b = if b.down then y else x :=
  (congrArg (fun g => X.map g (if b.down then y else x))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _) : _ = 𝟙 _)).trans
      (Functor.map_id_apply _ _ _)

private theorem mono_pairMap {X : SSet.{u}} {x y : X _⦋0⦌} (h : x ≠ y) : Mono (pairMap x y) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((pairMap x y).app n) := by
    refine (mono_iff_injective _).2 fun ⟨b⟩ ⟨c⟩ hbc => ?_
    let v : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ 0
    have e := congrArg (X.map v.op) hbc
    have key : ∀ a : ULift.{u} Bool, X.map v.op ((pairMap x y).app n a) =
        if a.down then y else x := fun a =>
      (NatTrans.naturality_apply (pairMap x y) v.op a).symm.trans (pairMap_app x y _)
    rw [key, key] at e
    cases b <;> cases c
    exacts [rfl, absurd e h, absurd e.symm h, rfl]
  exact NatTrans.mono_of_mono_app _

/-- The map that puts an object of `C` before a fixed one. -/
private def beside (y : C _⦋0⦌) : C ⟶ (ihom twoPoints).obj C :=
  curry
    { app := fun n => ↾fun p => if p.1.down then
        C.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y else p.2
      naturality := fun m n f => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, c⟩ => ?_
        cases b
        · rfl
        · have h : (SimplexCategory.const n.unop ⦋0⦌ 0).op =
              (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ f :=
            Quiver.Hom.unop_inj (Subsingleton.elim _ _)
          exact (congrArg (fun g => C.map g y) h).trans (Functor.map_comp_apply _ _ _ _) }

private theorem beside_app (x y : C _⦋0⦌) : (beside y).app _ x = diagramVertex (pairMap x y) := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [diagramVertex, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, beside,
    ← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨b⟩, t⟩ => ?_)
  cases b
  · exact congrArg (fun g : op ⦋0⦌ ⟶ n => C.map g x)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := n.unop ⟶ ⦋0⦌) _ _))
  · rfl

variable [Quasicategory C]

/-- A diagram in a quasicategory can be moved to one that has an equivalent object at one vertex
and the same object at a second vertex. -/
theorem exists_diagram_vertex_eq {K : SSet.{u}} (z : K ⟶ C) {k k' : K _⦋0⦌} (hk : k ≠ k')
    {x : C _⦋0⦌} (i : hoObj (z.app _ k) ≅ hoObj x) :
    ∃ z' : K ⟶ C, z'.app _ k = x ∧ z'.app _ k' = z.app _ k' ∧
      ∃ E : Edge (diagramVertex z) (diagramVertex z'), Nonempty E.InvStruct := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_hom)
  have := mono_pairMap hk
  let j := pairMap k k'
  let κ := beside (z.app _ k')
  have hsrc : κ.app _ (z.app _ k) = ((pre j).app C).app _ (diagramVertex z) := by
    rw [pre_app_diagramVertex, beside_app, pairMap_comp]
  obtain ⟨w, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := C) j).2.2.2 (diagramVertex z) _
    ((e.map κ).ofEq hsrc rfl) ⟨(I.map κ).ofEq rfl⟩
  have h : j ≫ homOfVertex w = pairMap x (z.app _ k') := by
    refine (homOfVertex_pre_app_vertex j w).symm.trans
      ((congrArg homOfVertex ?_).trans (homOfVertex_diagramVertex_eq _))
    exact (E.map ((pre j).app C)).tgt_eq.symm.trans
      ((congrArg (((ihom twoPoints).obj C).δ 0) hE).trans ((e.map κ).tgt_eq.trans (beside_app x _)))
  have hw (b : ULift.{u} Bool) : (homOfVertex w).app _ (if b.down then k' else k) =
      if b.down then z.app _ k' else x := by
    rw [← pairMap_app, ← pairMap_app]
    exact congrArg (fun f => f.app (op ⦋0⦌) b) h
  exact ⟨homOfVertex w, hw ⟨false⟩, hw ⟨true⟩, E.ofEq rfl (diagramVertex_homOfVertex_eq w).symm,
    ⟨J.ofEq rfl⟩⟩

/-- An object equivalent to one corner of a square can replace it, a second corner staying the
same.  Pushout squares stay pushout squares. -/
private theorem exists_square_corners (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {k k' : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌} (hk : k ≠ k') {x : C _⦋0⦌}
    (i : hoObj (z.app _ k) ≅ hoObj x) :
    ∃ z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z'.app _ k = x ∧ z'.app _ k' = z.app _ k' ∧
      (∀ l, Nonempty (hoObj (z.app _ l) ≅ hoObj (z'.app _ l))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) := by
  obtain ⟨z', h, h', E, ⟨J⟩⟩ := exists_diagram_vertex_eq z hk i
  refine ⟨z', h, h', fun l => ?_, fun hpo => isPushoutSquare_of_invertible J.inv
    ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩ hpo⟩
  have : IsIso (Truncated.HomotopyCategory.homMk (E.map (evalAt C l)).toTruncated) :=
    isIso_homMk_of_invStruct (J.map _)
  exact ⟨eqToIso (congrArg hoObj (evalAt_app_diagramVertex z l).symm) ≪≫ @asIso _ _ _ _ _ this ≪≫
    eqToIso (congrArg hoObj (evalAt_app_diagramVertex z' l))⟩

variable {x x' y y' : C _⦋0⦌}

/-- **Objects equivalent to an object and to its suspension are again an object and its
suspension.** -/
theorem isSuspension_of_iso (h : InfinityCat.IsSuspension C x y) (i : hoObj x ≅ hoObj x')
    (j : hoObj y ≅ hoObj y') : InfinityCat.IsSuspension C x' y' := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ G).1 hG
  have hne : (unitSquareVertex 0 0 : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) ≠ unitSquareVertex 1 1 :=
    fun h => zero_ne_one (stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst h))
  obtain ⟨z, rfl, hy, hz, hzpo⟩ := exists_square_corners (homOfVertex G) hne i
  obtain ⟨w, rfl, hx, hw, hwpo⟩ := exists_square_corners z hne.symm
    (eqToIso (congrArg hoObj hy) ≪≫ j)
  rw [← hx]
  exact isSuspension_of_square w (isZeroVertex_of_iso ((hz _).some ≪≫ (hw _).some) h₀₁)
    (isZeroVertex_of_iso ((hz _).some ≪≫ (hw _).some) h₁₀) (hwpo (hzpo hpo))

/-- A first shift is a suspension. -/
theorem isShift_one_iff : IsShift C 1 x y ↔ InfinityCat.IsSuspension C x y :=
  ⟨fun ⟨_, h, ⟨e⟩⟩ => isSuspension_of_iso h (Iso.refl _) e, fun h => ⟨y, h, ⟨Iso.refl _⟩⟩⟩

end FurtherTheory
