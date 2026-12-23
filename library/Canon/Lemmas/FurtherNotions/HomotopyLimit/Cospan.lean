import Canon.HigherCat.HomotopyRightKan
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Homotopy limits of cospans

The homotopy right Kan extension of a cospan of simplicial sets along the functor to the point is
its homotopy limit.  A cone exhibits it exactly when its square is a homotopy pullback square: the
point is the union of two representable diagrams along a third one, so the coherent transformations
out of it form a pullback along a fibration, and the coherent Yoneda lemma gives its corners.

## Main results

* `FurtherNotions.Cospan.isHomotopyRightKanExtension_star_iff`: homotopy limits of cospans are homotopy
  pullbacks.
* `FurtherNotions.Cospan.not_isHomotopyRightKanExtension_of_ne`: the limit of a cospan need not be its
  homotopy limit.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FurtherNotions.Cospan

open HigherCat

universe u

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

section UniversalElement

variable {P : D ⥤ Type u} {c : D} (w : UniversalElement P c) {G : D ⥤ SSet.{u}}

/-- The strict families form a weak homotopy equivalence onto the coherent transformations. -/
theorem isWeakEquivalence_coherentNatSection (G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (w.coherentNatSection G) := by
  refine (w.isWeakEquivalence_evalAt G).of_comp_right ?_
  rw [w.coherentNatSection_evalAt]
  exact isWeakEquivalence_id _

/-- Strict families are carried to strict families by restriction along a functor of shapes,
composition with a transformation of the targets and restriction to a diagram with a universal
element of its own. -/
theorem coherentNatSection_reindex (Φ : D' ⥤ D) {Q : D' ⥤ Type u} {c' : D'}
    (w' : UniversalElement Q c') (α : Q ⟶ Φ ⋙ P) {F : D' ⥤ SSet.{u}} (β : Φ ⋙ G ⟶ F) :
    w.coherentNatSection G ≫ coherentNat.reindex Φ (P ⋙ discrete) G ≫
        coherentNat.postcomp ((Φ ⋙ P) ⋙ discrete) β ≫ coherentNat.res α F =
      (G.map (w.arrow (α.app c' w'.elt)) ≫ β.app c') ≫ w'.coherentNatSection F := by
  ext Δ y
  refine Subtype.ext (funext fun n => funext fun σ => discrete_tensor_hom_ext fun p => ?_)
  have hL : lift (SSet.const (Y := discrete.obj (Q.obj σ.left)) p) (𝟙 (Δ[n] ⊗ _)) ≫
      (Functor.whiskerRight α discrete).app σ.left ▷ _ ≫
        w.sect (SSet.yonedaEquiv.symm y) n (σ ⋙ Φ) ≫ β.app σ.right =
      (snd Δ[n] _ ≫ SSet.yonedaEquiv.symm y ≫
        G.map (w.arrow (α.app _ p) ≫ Φ.map σ.hom)) ≫ β.app σ.right := by
    refine (lift_const_whiskerRight (A := discrete.obj (Q.obj σ.left))
      (A' := discrete.obj (P.obj (Φ.obj σ.left))) p _
      ((Functor.whiskerRight α discrete).app σ.left) _).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β.app σ.right) ?_)
    exact w.lift_const_sect (SSet.yonedaEquiv.symm y) n (σ ⋙ Φ) (α.app _ p)
  have hR := w'.lift_const_sect (SSet.yonedaEquiv.symm
    ((G.map (w.arrow (α.app c' w'.elt)) ≫ β.app c').app Δ y)) n σ p
  refine hL.trans (Eq.trans ?_ hR.symm)
  have e : w.arrow (α.app _ p) ≫ Φ.map σ.hom =
      w.arrow (α.app c' w'.elt) ≫ Φ.map (w'.arrow p ≫ σ.hom) := by
    rw [Φ.map_comp, ← Category.assoc, ← w.arrow_map_apply (Φ.map (w'.arrow p))]
    refine congrArg (fun x => w.arrow x ≫ Φ.map σ.hom) ?_
    exact (congrArg (α.app σ.left) (w'.map_arrow p)).symm.trans
      (NatTrans.naturality_apply α (w'.arrow p) w'.elt)
  have hy : SSet.yonedaEquiv.symm ((G.map (w.arrow (α.app c' w'.elt)) ≫ β.app c').app Δ y) =
      SSet.yonedaEquiv.symm y ≫ G.map (w.arrow (α.app c' w'.elt)) ≫ β.app c' := by
    rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [e, hy, G.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun x => snd _ _ ≫ SSet.yonedaEquiv.symm y ≫ G.map _ ≫ x)
    (β.naturality (w'.arrow p ≫ σ.hom))

/-- Strict families are carried to strict families by restriction to a diagram with a universal
element of its own. -/
theorem coherentNatSection_res {Q : D ⥤ Type u} {c' : D} (w' : UniversalElement Q c') (α : Q ⟶ P)
    (G : D ⥤ SSet.{u}) : w.coherentNatSection G ≫ coherentNat.res α G =
      G.map (w.arrow (α.app c' w'.elt)) ≫ w'.coherentNatSection G :=
  (coherentNatSection_reindex w (𝟭 D) w' α (𝟙 G)).trans
    (congrArg (· ≫ w'.coherentNatSection G) (Category.comp_id _))

end UniversalElement

/-- The functor that the point represents on the shape of a cospan. -/
abbrev point : WalkingSpanᵒᵖ ⥤ Type :=
  (Functor.star.{0} WalkingSpan).op ⋙ yoneda.obj ⟨PUnit.unit⟩

instance (e : WalkingSpanᵒᵖ) : Subsingleton (point.obj e) :=
  inferInstanceAs (Subsingleton ((Functor.star.{0} WalkingSpan).obj e.unop ⟶ ⟨PUnit.unit⟩))

/-- The part of the point that lies behind the object `a` of the cospan. -/
def behind (a : WalkingSpan) : Subfunctor point where
  obj e := {_x | Nonempty (op a ⟶ e)}
  map f _ h := Nonempty.map (· ≫ f) h

/-- What lies behind both ends lies behind the base. -/
theorem nonempty_base_hom {e : WalkingSpanᵒᵖ} (h : Nonempty (op WalkingSpan.left ⟶ e))
    (h' : Nonempty (op WalkingSpan.right ⟶ e)) : Nonempty (op WalkingSpan.zero ⟶ e) := by
  obtain ⟨_ | _ | _⟩ := e
  · exact ⟨𝟙 _⟩
  · exact nomatch h'.some.unop
  · exact nomatch h.some.unop

/-- The part behind an object is represented by it. -/
def behindElement (a : WalkingSpan) : UniversalElement (behind a).toFunctor (op a) where
  elt := ⟨𝟙 _, (⟨𝟙 _⟩ : Nonempty _)⟩
  arrow p := Nonempty.some p.2
  map_arrow _ := Subtype.ext (Subsingleton.elim _ _)
  arrow_map _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The intersection of the two legs is represented by the base. -/
def baseElement :
    UniversalElement (behind .left ⊓ behind .right).toFunctor (op WalkingSpan.zero) where
  elt := ⟨𝟙 _, (⟨WalkingSpan.Hom.fst.op⟩ : Nonempty _), (⟨WalkingSpan.Hom.snd.op⟩ : Nonempty _)⟩
  arrow p := (nonempty_base_hom p.2.1 p.2.2).some
  map_arrow _ := Subtype.ext (Subsingleton.elim _ _)
  arrow_map _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The two legs make up the point. -/
theorem sup_eq_top : behind .left ⊔ behind .right = ⊤ := by
  refine Subfunctor.ext (funext fun e => Set.eq_univ_of_forall fun x => ?_)
  obtain ⟨_ | _ | _⟩ := e
  · exact Or.inl (⟨WalkingSpan.Hom.fst.op⟩ : Nonempty _)
  · exact Or.inl (⟨𝟙 _⟩ : Nonempty _)
  · exact Or.inr (⟨𝟙 _⟩ : Nonempty _)

/-- Composition with an isomorphism of the sources is an isomorphism. -/
theorem isIso_precomp {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) [IsIso α]
    (G : D ⥤ SSet.{u}) : IsIso (coherentNat.precomp α G) :=
  ⟨coherentNat.precomp (inv α) G, by
    rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id], by
    rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

/-- For a cospan of Kan complexes, restricting and composing with a cone is a weak equivalence of
the coherent transformations exactly when the square of the cone is a homotopy pullback square. -/
theorem forall_isWeakEquivalence_reindex_star_iff
    {G : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}} {F : WalkingSpanᵒᵖ ⥤ SSet.{0}}
    (hF : ∀ c, SSet.KanComplex (F.obj c)) (η : (Functor.star.{0} WalkingSpan).op ⋙ G ⟶ F) :
    (∀ d, IsWeakEquivalence (coherentNat.reindex (Functor.star.{0} WalkingSpan).op
        (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫ coherentNat.postcomp _ η)) ↔
      IsHomotopyPullback (W := G.obj (op ⟨PUnit.unit⟩)) (η.app (op .left)) (η.app (op .right))
        (F.map WalkingSpan.Hom.fst.op) (F.map WalkingSpan.Hom.snd.op) := by
  let p : ∀ a : WalkingSpan, G.obj (op ⟨PUnit.unit⟩) ⟶ F.obj (op a) := fun a => η.app (op a)
  have hw : p .left ≫ F.map WalkingSpan.Hom.fst.op = p .right ≫ F.map WalkingSpan.Hom.snd.op :=
    (η.naturality _).symm.trans (η.naturality WalkingSpan.Hom.snd.op)
  change _ ↔ IsHomotopyPullback (p .left) (p .right) _ _
  have := hF (op .left)
  have := hF (op .right)
  have := hF (op .zero)
  let y : UniversalElement (yoneda.obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})) (op ⟨PUnit.unit⟩) :=
    { elt := 𝟙 _
      arrow := fun p => p.op
      map_arrow := fun p => Category.comp_id p
      arrow_map := fun _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _) }
  let m := coherentNat.reindex (Functor.star.{0} WalkingSpan).op
    (yoneda.obj ⟨PUnit.unit⟩ ⋙ discrete) G ≫ coherentNat.postcomp (point ⋙ discrete) η
  have hm : (∀ d, IsWeakEquivalence (coherentNat.reindex (Functor.star.{0} WalkingSpan).op
      (yoneda.obj d ⋙ discrete) G ≫ coherentNat.postcomp _ η)) ↔ IsWeakEquivalence m :=
    ⟨fun h => h ⟨PUnit.unit⟩, fun h d => by obtain ⟨⟨⟩⟩ := d; exact h⟩
  rw [hm, isHomotopyPullback_iff hw]
  let U := behind .left
  let V := behind .right
  have : IsIso (U ⊔ V).ι := (Subfunctor.eq_top_iff_isIso _).1 sup_eq_top
  have sq := coherentNat.isPullback_res_sup (G := F) U V
  have hmono : ∀ {A B : Subfunctor point} (h : A ≤ B) (e : WalkingSpanᵒᵖ),
      Mono ((Functor.whiskerRight (Subfunctor.homOfLe h) discrete).app e) := fun h =>
    coherentNat.mono_whiskerRight_discrete (Subfunctor.homOfLe h) fun e x x' hx => by
      have hx' := congrArg Subtype.val hx
      exact Subtype.ext hx'
  have := hmono (inf_le_left : U ⊓ V ≤ U)
  have := coherentNat.fibration_precomp_of_mono (Functor.whiskerRight
    (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) discrete) hF
  have hκ := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hf : F.map WalkingSpan.Hom.fst.op ≫ baseElement.coherentNatSection F =
      (behindElement .left).coherentNatSection F ≫
        coherentNat.res (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) F :=
    Eq.trans (congrArg (fun x => F.map x ≫ baseElement.coherentNatSection F)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
      (coherentNatSection_res (behindElement .left) baseElement _ F).symm
  have hg : F.map WalkingSpan.Hom.snd.op ≫ baseElement.coherentNatSection F =
      (behindElement .right).coherentNatSection F ≫
        coherentNat.res (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) F :=
    Eq.trans (congrArg (fun x => F.map x ≫ baseElement.coherentNatSection F)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
      (coherentNatSection_res (behindElement .right) baseElement _ F).symm
  let t := y.coherentNatSection G ≫ m ≫ coherentNat.res (U ⊔ V).ι F
  have hleg : ∀ (a : WalkingSpan) (h : behind a ≤ U ⊔ V),
      t ≫ coherentNat.res (Subfunctor.homOfLe h) F =
        p a ≫ (behindElement a).coherentNatSection F := fun a h => by
    have e : t ≫ coherentNat.res (Subfunctor.homOfLe h) F =
        y.coherentNatSection G ≫ m ≫ coherentNat.res (behind a).ι F := rfl
    refine e.trans ((coherentNatSection_reindex y (Functor.star.{0} WalkingSpan).op
      (behindElement a) (behind a).ι η).trans
        (congrArg (· ≫ (behindElement a).coherentNatSection F) ?_))
    refine (congrArg (fun x => G.map x ≫ p a)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _) : _ = 𝟙 _)).trans ?_
    rw [G.map_id, Category.id_comp]
  have := isIso_precomp (Functor.whiskerRight (U ⊔ V).ι discrete) F
  have hy := isWeakEquivalence_coherentNatSection y G
  have ht : IsWeakEquivalence m ↔ IsWeakEquivalence t :=
    ⟨fun h => hy.comp (h.comp (isWeakEquivalence_of_isIso _)), fun h =>
      (isWeakEquivalence_of_isIso (coherentNat.res (U ⊔ V).ι F)).of_comp_right
        (hy.of_comp_left h)⟩
  have hK : ∀ P : WalkingSpanᵒᵖ ⥤ Type, SSet.KanComplex (coherentNat (P ⋙ discrete) F) :=
    fun P => coherentNat.kanComplex_of_kanComplex hF
  have := hK U.toFunctor
  have := hK V.toFunctor
  have := hK (U ⊓ V).toFunctor
  have w' : (p .left ≫ (behindElement .left).coherentNatSection F) ≫
        coherentNat.res (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U)) F =
      (p .right ≫ (behindElement .right).coherentNatSection F) ≫
        coherentNat.res (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V)) F := by
    refine (congrArg (· ≫ _) (hleg .left le_sup_left)).symm.trans (Eq.trans ?_
      (congrArg (· ≫ _) (hleg .right le_sup_right)))
    exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)
  have e : hoPullback.lift w' = t ≫ hoPullback.lift sq.w := by
    rw [hoPullback.comp_lift]
    exact (hoPullback.lift_congr _ (hleg _ le_sup_left) (hleg _ le_sup_right)).symm
  rw [ht, ← isWeakEquivalence_hoPullback_lift_comp_iff
    (isWeakEquivalence_coherentNatSection (behindElement .left) F)
    (isWeakEquivalence_coherentNatSection (behindElement .right) F)
    (isWeakEquivalence_coherentNatSection baseElement F) hf hg hw w', e]
  exact ⟨fun h => h.comp hκ, fun h => hκ.of_comp_right h⟩

/-- A cone over a cospan is a homotopy limit exactly when its square is a homotopy pullback
square. -/
theorem isHomotopyRightKanExtension_star_iff {G : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}}
    {F : WalkingSpanᵒᵖ ⥤ SSet.{0}} (η : (Functor.star.{0} WalkingSpan).op ⋙ G ⟶ F) :
    IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) η ↔
      IsHomotopyPullback (W := G.obj (op ⟨PUnit.unit⟩)) (η.app (op .left)) (η.app (op .right))
        (F.map WalkingSpan.Hom.fst.op) (F.map WalkingSpan.Hom.snd.op) := by
  have key : ∀ {F' : WalkingSpanᵒᵖ ⥤ SSet.{0}} (w : F ⟶ F'), (∀ c, SSet.KanComplex (F'.obj c)) →
      (∀ c, IsWeakEquivalence (w.app c)) →
        (IsHomotopyPullback (W := G.obj (op ⟨PUnit.unit⟩)) (η.app (op .left)) (η.app (op .right))
            (F.map WalkingSpan.Hom.fst.op) (F.map WalkingSpan.Hom.snd.op) ↔
          ∀ d, IsWeakEquivalence (coherentNat.reindex (Functor.star.{0} WalkingSpan).op
            (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫ coherentNat.postcomp _ (η ≫ w))) :=
    fun {F'} w hF' hw => by
      rw [forall_isWeakEquivalence_reindex_star_iff hF']
      exact isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) (hw _) (hw _)
        (hw _) (Category.id_comp _).symm (Category.id_comp _).symm (w.naturality _) (w.naturality _)
        ((η.naturality _).symm.trans (η.naturality WalkingSpan.Hom.snd.op))
        (((η ≫ w).naturality _).symm.trans ((η ≫ w).naturality WalkingSpan.Hom.snd.op))
  constructor
  · rintro ⟨F', w, hF', hw, h⟩
    exact (key w hF' hw).2 h
  · intro h
    obtain ⟨R, ι, hR, hι⟩ := exists_functor_isWeakEquivalence_kanComplex.{0}
    let w : F ⟶ F ⋙ R := Functor.whiskerLeft F ι
    exact ⟨F ⋙ R, w, fun c => hR _, fun c => hι _, (key w (fun c => hR _) fun c => hι _).1 h⟩

/-- No cone over two different points of a Kan complex is a homotopy limit when an edge joins the
points: the homotopy limit consists of the paths between them, while every cone is empty. -/
theorem not_isHomotopyRightKanExtension_of_ne {Z : SSet.{0}} [SSet.KanComplex Z] {x y : Z _⦋0⦌}
    (hxy : x ≠ y) (γ : SSet.Edge x y) {G : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}}
    (η : (Functor.star.{0} WalkingSpan).op ⋙ G ⟶ walkingSpanOpEquiv.functor ⋙
      cospan (SSet.const x : Δ[0] ⟶ Z) (SSet.const y : Δ[0] ⟶ Z)) :
    ¬ IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) η := fun h => by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have h' : IsHomotopyPullback (W := G.obj (op ⟨PUnit.unit⟩)) (X := Δ[0]) (Y := Δ[0])
      (η.app (op .left)) (η.app (op .right)) (SSet.const x : Δ[0] ⟶ Z) (SSet.const y : Δ[0] ⟶ Z) :=
    (isHomotopyRightKanExtension_star_iff η).1 h
  obtain ⟨p, hp, hp'⟩ := (pathSpace.exists_hom_iff_nonempty_edge x y).2 ⟨γ⟩
  let v := SSet.yonedaEquiv (hoPullback.mk (f := (SSet.const x : Δ[0] ⟶ Z))
    (g := (SSet.const y : Δ[0] ⟶ Z)) (𝟙 _) (𝟙 _) p ((Category.id_comp _).trans hp.symm)
      ((Category.id_comp _).trans hp'.symm))
  obtain ⟨c, -⟩ := h'.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨g, -⟩ := SSet.π₀.mk_surjective c
  have e := congrArg (fun f : G.obj (op ⟨PUnit.unit⟩) ⟶ Z => f.app _ g) h'.w
  exact hxy ((const_app_vertex x _).symm.trans (e.trans (const_app_vertex y _)))

end FurtherNotions.Cospan

end
