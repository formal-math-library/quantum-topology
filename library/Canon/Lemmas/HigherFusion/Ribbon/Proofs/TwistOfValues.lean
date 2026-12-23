import Canon.HigherFusion.Ribbon.Proofs.EquivalentDelooping
import Canon.HigherFusion.Ribbon.Proofs.TwistNatural
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.TwistedReadings

/-!
# The twist of other values on pictures

The full turn of the values on pictures of a ribbon (∞,1)-category gives the twist of its
truncation.  The values matter only up to homotopy: other values over the same delooping, whose
comparison with it is homotopic to the given one, have the same twist.

## Main results

* `HigherFusion.RotatedPictureExtension.twist_eq_withValues`
* `HigherFusion.RotatedPictureExtension.twist_eq_replace`: the twist over another delooping.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet
open CobordismGeneral.NerveFamily

noncomputable section

namespace HigherFusion

section Turns

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : PictureCell} {φ ψ : PseudoSection (pictureSet X) (cellGroupoids E)}
  {x : (pictureSet X).obj (op (squareBox 1))} {y : (pictureSet X).obj (op (squareBox 0))}
  {h : ∀ v, (pictureSet X).map (turnEnd v) x = y}

/-- A section to which one that turns by `θ` maps turns by `θ`. -/
theorem TurnsBy.of_hom (f : φ ⟶ ψ) (hφ : TurnsBy θ φ x y h) : TurnsBy θ ψ x y h := by
  let S := squareValue E
  let p := S.map (((cellGroupoids E).map (turnEnd 0)).toFunctor.map (f.app x))
  have hv (v : Fin 2) : S.map (φ.step (turnEnd v) (h v)) ≫ S.map (f.app y) =
      p ≫ S.map (ψ.step (turnEnd v) (h v)) :=
    (S.map_comp _ _).symm.trans ((congrArg S.map (PseudoSection.step_naturality f (turnEnd v)
      (h v))).trans (S.map_comp _ _))
  have : IsIso (f.app x) := IsGroupoid.all_isIso _
  have : IsIso p := inferInstance
  refine (cancel_epi p).1 ?_
  have hn := θ.hom.naturality (S.map (f.app y))
  simp only [Functor.id_obj, Functor.id_map] at hn
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hv 0).symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hφ).trans (hv 1))

/-- If its two steps are, up to their ends, two morphisms, then these differ by `θ`. -/
theorem TurnsBy.comp_app_eq (hφ : TurnsBy θ φ x y h) {y₀ y₁ : E} {f₀ f₁ : y₀ ⟶ y₁}
    (e₀ : (squareValue E).obj (((cellGroupoids E).map (turnEnd 0)).toFunctor.obj (φ.obj x)) = y₀)
    (e : (squareValue E).obj (φ.obj y) = y₁)
    (h₀ : HEq ((squareValue E).map (φ.step (turnEnd 0) (h 0))) f₀)
    (h₁ : HEq ((squareValue E).map (φ.step (turnEnd 1) (h 1))) f₁) :
    f₀ ≫ θ.hom.app y₁ = f₁ := by
  subst e₀ e h₀
  exact hφ.trans (eq_of_heq h₁)

end Turns

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- The values on pictures as coherent transformations out of the pictures. -/
def transformations : C.G ⟶ coherentRan BoxCell.toPicture.op (BoxCell.toIndex.op ⋙ C.Y) :=
  lift (𝟙 C.G) { app := fun _ => stdSimplex.isTerminalObj₀.from _
                 naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ } ≫
    coherentRan.ofFamily C.comparison.2

/-- At a vertex it is the comparison on the restrictions of the vertex. -/
theorem transformations_vertex {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    (C.transformations.app (op X)).app (op ⦋0⦌) a =
      (coherentNat.precomp (picturePullback a) _).app (op ⦋0⦌) C.comparison := by
  refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_)
  refine congrArg (fun y => (C.comparisonFamily n τ).app Δ y)
    (Prod.ext ?_ (Prod.ext rfl
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))))
  exact (congrArg (fun e => (C.G.map h.down).app Δ ((C.G.obj (op X)).map (Quiver.Hom.op e) a))
    (SimplexCategory.isTerminalZero.hom_ext (stdSimplex.objEquiv v)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0))).trans
    (NatTrans.naturality_apply (C.G.map h.down) (SimplexCategory.const Δ.unop ⦋0⦌ 0).op a)

variable [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]

/-- The other values on pictures over the same delooping. -/
abbrev withValues {G : PictureCellᵒᵖ ⥤ SSet.{0}} (hG : ∀ X, SSet.KanComplex (G.obj X))
    (c : (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌)
    (hc : ∀ J, HigherCat.IsWeakEquivalence (coherentNat.component c J)) :
    RotatedPictureExtension :=
  { C with
    G := G
    kanComplex := hG
    comparison := c
    isWeakEquivalence_comparison := hc }

variable {C}

omit [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)] in
/-- The restrictions of an image are the images of the restrictions. -/
theorem picturePullback_withValues {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ X, SSet.KanComplex (G.obj X))
    (c : (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌)
    (hc : ∀ J, HigherCat.IsWeakEquivalence (coherentNat.component c J)) (w : C.G ⟶ G)
    {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    picturePullback (C := C.withValues hG c hc) ((w.app (op X)).app (op ⦋0⦌) a) =
      picturePullback a ≫ Functor.whiskerLeft BoxCell.toPicture.op w := by
  refine NatTrans.ext (funext fun J => discrete_source_hom_ext fun g => ?_)
  refine (discreteVertexMap_app_zero _ g).trans (Eq.trans ?_ (congrArg ((w.app _).app (op ⦋0⦌))
    (discreteVertexMap_app_zero (fun g => (C.G.map g.down).app (op ⦋0⦌) a) g)).symm)
  exact (congrArg (fun u => u.app (op ⦋0⦌) a) (w.naturality g.down)).symm

omit [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)] in
/-- If a map of the values carries one comparison to another, up to homotopy, it does so with their
transformations. -/
theorem mk_transformations_app {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ X, SSet.KanComplex (G.obj X))
    (c : (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌)
    (hc : ∀ J, HigherCat.IsWeakEquivalence (coherentNat.component c J)) (w : C.G ⟶ G)
    (h : SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op w) _).app
      (op ⦋0⦌) c) = SSet.π₀.mk C.comparison) {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    SSet.π₀.mk (((C.withValues hG c hc).transformations.app (op X)).app (op ⦋0⦌)
        ((w.app (op X)).app (op ⦋0⦌) a)) =
      SSet.π₀.mk ((C.transformations.app (op X)).app (op ⦋0⦌) a) := by
  rw [transformations_vertex, transformations_vertex, picturePullback_withValues]
  have := congrArg (SSet.mapπ₀ (coherentNat.precomp (picturePullback a) _)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  exact this

section

omit [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]

/-- If the section of a value turns by `θ`, then `θ` compares the ends of its full turns. -/
theorem map_endHom_of_turnsBy {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
    {θ : 𝟭 E ≅ 𝟭 E} {F : BraidedTruncation C.Y ⥤ E} (A : AlongComparisons F) {X : PictureCell}
    (a : (C.G.obj (op X)) _⦋0⦌) (g : PictureCell.mk (squareCell 0) ⟶ X)
    (h : TurnsBy θ (readingSection A a) (ULift.up (fullTurnPicture ≫ g).op) (ULift.up g.op)
      (map_turnEnd g)) :
    F.map (C.endHom ((C.G.map g.op).app (op ⦋0⦌) a) 0) ≫
        θ.hom.app (F.obj (C.objectClass ((C.G.map g.op).app (op ⦋0⦌) a))) =
      F.map (C.endHom ((C.G.map g.op).app (op ⦋0⦌) a) 1) :=
  TurnsBy.comp_app_eq h (squareValue_readingSection_source A a g 0)
    (squareValue_readingSection_obj A a g) (squareValue_readingSection_step A a g 0)
    (squareValue_readingSection_step A a g 1)

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} {E : Type} [SmallCategory E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The sections of transformations from the pictures to a double delooping. -/
def transformationSections {F : BraidedTruncation Y ⥤ E} (A : AlongComparisons F)
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y) (X : PictureCell) :
    coherentNat (pictureSet X ⋙ discrete) (BoxCell.toIndex.op ⋙ Y) ⟶
      nerve (PseudoSection (pictureSet X) (cellGroupoids E)) :=
  coherentNat.postcomp (pictureSet X ⋙ discrete)
      (Functor.whiskerLeft BoxCell.toIndex.op (readingMap A hY hc)) ≫
    PseudoSection.toSections (pictureSet X) (cellGroupoids E)

/-- The section of the restriction of the comparison is that of the value. -/
theorem left_transformationSections {F : BraidedTruncation C.Y ⥤ E} (A : AlongComparisons F)
    {X : PictureCell} (a : (C.G.obj (op X)) _⦋0⦌) :
    ComposableArrows.left ((transformationSections A C.isPresentation.1 C.isPresentation.2.1 X).app
      (op ⦋0⦌) ((C.transformations.app (op X)).app (op ⦋0⦌) a)) = readingSection A a :=
  (congrArg (fun s => ComposableArrows.left ((transformationSections A C.isPresentation.1
    C.isPresentation.2.1 X).app (op ⦋0⦌) s)) (C.transformations_vertex a)).trans rfl

end

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- **The twist of other values on pictures.**  Where the transformations of two values over one
delooping are homotopic, the same twist compares the ends of the full turn. -/
theorem isTwisted_withValues {η : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    (thC : C.FullTurnTwistComparisons η) {θ : 𝟭 E ≅ 𝟭 E} (F : BraidedTruncation C.Y ⥤ E)
    [F.Braided] (hF : TensorCat.PreservesTwist F η θ) {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ X, SSet.KanComplex (G.obj X))
    (c : (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌)
    (hc : ∀ J, HigherCat.IsWeakEquivalence (coherentNat.component c J)) {X : PictureCell}
    {a' : (G.obj (op X)) _⦋0⦌} {a : (C.G.obj (op X)) _⦋0⦌}
    (h : SSet.π₀.mk (((C.withValues hG c hc).transformations.app (op X)).app (op ⦋0⦌) a') =
      SSet.π₀.mk ((C.transformations.app (op X)).app (op ⦋0⦌) a)) :
    IsTwisted θ (readingSection (C := C.withValues hG c hc) (thC.braided.push F) a') := by
  obtain ⟨i⟩ := nonempty_iso_left_of_π₀_eq (transformationSections (thC.braided.push F)
    C.isPresentation.1 C.isPresentation.2.1 X) h
  exact fun g => TurnsBy.of_hom (eqToHom (left_transformationSections _ a).symm ≫ i.inv ≫
    eqToHom (left_transformationSections (C := C.withValues hG c hc) (thC.braided.push F) a'))
      (isTwisted_readingSection thC F hF a g)

/-- **The twist of other values on pictures.** -/
theorem twist_eq_withValues {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    (thC : C.FullTurnTwistComparisons θ) {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ X, SSet.KanComplex (G.obj X))
    (c : (coherentNat (BoxCell.toPicture.op ⋙ G) (BoxCell.toIndex.op ⋙ C.Y)) _⦋0⦌)
    (hc : ∀ J, HigherCat.IsWeakEquivalence (coherentNat.component c J))
    {b : (G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}
    {a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌}
    (h : SSet.π₀.mk (((C.withValues hG c hc).transformations.app _).app (op ⦋0⦌) b) =
      SSet.π₀.mk ((C.transformations.app _).app (op ⦋0⦌) a)) :
    (C.withValues hG c hc).endHom b 0 ≫ θ.hom.app ((C.withValues hG c hc).objectClass b) =
      (C.withValues hG c hc).endHom b 1 := by
  have key := map_endHom_of_turnsBy (C := C.withValues hG c hc) (thC.braided.push (𝟭 _)) b (𝟙 _)
    (isTwisted_withValues thC (𝟭 _) (fun _ => rfl) hG c hc h (𝟙 _))
  have e : ((C.withValues hG c hc).G.map (𝟙 (PictureCell.mk (squareCell 0))).op).app (op ⦋0⦌) b =
      b := congrArg (fun u => u.app (op ⦋0⦌) b) (G.map_id _)
  rw [e] at key
  exact key

section Replace

variable {T : NUpleSimplicialSpace.{0} 3} (φ : C.Y ⟶ T)
  (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (hT : IsKMonoidal 2 0 T) (hA : HasAdjoints T)

omit [MonoidalCategory (BraidedTruncation C.Y)] [BraidedCategory (BraidedTruncation C.Y)]

/-- Over an equivalent delooping the twist is the one that corresponds under the equivalence of the
truncations. -/
theorem twist_eq_replace {θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    {θ' : 𝟭 (BraidedTruncation T) ≅ 𝟭 (BraidedTruncation T)}
    (h : ∀ x, (truncationMap φ).map (θ.hom.app x) = θ'.hom.app ((truncationMap φ).obj x))
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    (ha : C.endHom a 0 ≫ θ.hom.app (C.objectClass a) = C.endHom a 1) :
    (C.replace φ hφ hT hA).endHom a 0 ≫ θ'.hom.app ((C.replace φ hφ hT hA).objectClass a) =
      (C.replace φ hφ hT hA).endHom a 1 := by
  have aux : ∀ {x x' y y' : BraidedTruncation T} (_ : x' = x) (_ : y' = y) {f g : x ⟶ y}
      {f' g' : x' ⟶ y'}, HEq f f' → HEq g g' → f ≫ θ'.hom.app y = g → f' ≫ θ'.hom.app y' = g' := by
    rintro _ _ _ _ rfl rfl f g _ _ ⟨⟩ ⟨⟩ h
    exact h
  exact aux (congrArg hoCat.mk (C.squareObjects_replace φ hφ hT hA _))
    (C.objectClass_replace φ hφ hT hA a) (C.map_endHom_heq φ hφ hT hA a 0)
    (C.map_endHom_heq φ hφ hT hA a 1) ((congrArg (_ ≫ ·) (h _).symm).trans
      (((truncationMap φ).map_comp _ _).symm.trans (congrArg (truncationMap φ).map ha)))

end Replace

end RotatedPictureExtension

end HigherFusion
