import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.IteratedSpans.Objects
import Canon.Lemmas.HigherCat.IteratedSpans.PointedSpans
import Canon.Lemmas.HigherCat.LeftProper
import Canon.Lemmas.HigherCat.PointedSpaces
import Canon.Lemmas.SSet.MonoFactorization

/-!
# Pointed spaces as objects of iterated spans

A pointed space is the same, up to homotopy, as a map of Kan complexes whose source is contractible:
the categories of weak equivalences of the two have weakly equivalent nerves.  To get a base point
the map is replaced by a monomorphism and its source collapsed.  So the space of objects of the
iterated spans of pointed spaces is the ∞-groupoid of pointed spaces.

## Main definitions

* `HigherCat.PointedSpace.toDiagram`: a pointed space as a map from a point.
* `HigherCat.PointedSpace.toCore n`: the map from the nerve of the pointed spaces to the space of
  objects of their iterated spans.

## Main results

* `HigherCat.PointedSpace.isWeakEquivalence_nerveMap_toDiagram`: the weak equivalence of nerves.
* `HigherCat.PointedSpace.isWeakEquivalence_toCore`: pointed spaces are the objects.
-/

open CategoryTheory Simplicial Limits CartesianMonoidalCategory MonoidalCategory Supplements
  MorphismProperty HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- Naturally weakly equivalent functors have the same weak equivalences. -/
theorem isWeakEquivalence_map_iff {A : Type*} [Category* A] {F G : A ⥤ SSet.{0}} (τ : F ⟶ G)
    (hτ : ∀ a, IsWeakEquivalence (τ.app a)) {a b : A} (f : a ⟶ b) :
    IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (G.map f) := by
  refine ⟨fun h => .of_comp_left (hτ a) ?_, fun h => .of_comp_right (hτ b) ?_⟩
  · exact τ.naturality f ▸ h.comp (hτ b)
  · exact (τ.naturality f).symm ▸ (hτ a).comp h

/-- A natural transformation of functors to diagrams with one arrow. -/
def arrowHom {A : Type*} [Category* A] {F G : A ⥤ Fin 2 ⥤ SSet.{0}}
    (τ₀ : F ⋙ (evaluation _ _).obj 0 ⟶ G ⋙ (evaluation _ _).obj 0)
    (τ₁ : F ⋙ (evaluation _ _).obj 1 ⟶ G ⋙ (evaluation _ _).obj 1)
    (w : ∀ a, (F.obj a).map (homOfLE (Fin.zero_le 1)) ≫ τ₁.app a =
      τ₀.app a ≫ (G.obj a).map (homOfLE (Fin.zero_le 1))) : F ⟶ G where
  app a := ComposableArrows.homMk₁ (τ₀.app a) (τ₁.app a) (w a)
  naturality _ _ f := ComposableArrows.hom_ext₁ (τ₀.naturality f) (τ₁.naturality f)

namespace PointedSpace

/-- A pointed space as a map of Kan complexes whose source is a point. -/
def toDiagram : PointedSpace ⥤ EquivalenceCategory (IsSpanObject ({0} : Set (Fin 2))) where
  obj X := ⟨ComposableArrows.mk₁ (SSet.yonedaEquiv.symm X.point), Fin.forall_fin_two.2
    ⟨kanComplex_of_isTerminal SSet.stdSimplex.isTerminalObj₀, X.kanComplex⟩,
    fun _ hr => hr ▸ isWeakEquivalence_toUnit_stdSimplex_zero⟩
  map f := ⟨ComposableArrows.homMk₁ (𝟙 _) f.1 ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ f.2.1).trans (Category.id_comp _).symm)),
    Fin.forall_fin_two.2 ⟨isWeakEquivalence_id _, f.2.2⟩⟩
  map_id _ := Subtype.ext (ComposableArrows.hom_ext₁ rfl rfl)
  map_comp _ _ := Subtype.ext (ComposableArrows.hom_ext₁ (Category.comp_id _).symm rfl)

/-- **Spaces with a contractible part are pointed spaces**: the maps of Kan complexes with
contractible source have the same space of objects as the Kan complexes with a vertex. -/
theorem isWeakEquivalence_nerveMap_toDiagram : IsWeakEquivalence (nerveMap toDiagram) := by
  let A := EquivalenceCategory (IsSpanObject ({0} : Set (Fin 2)))
  let Φ (r : Fin 2) : A ⥤ SSet := EquivalenceCategory.forget _ ⋙ (evaluation _ _).obj r
  let u : Φ 0 ⟶ Φ 1 :=
    Functor.whiskerLeft _ ((evaluation _ SSet).map (homOfLE (Fin.zero_le (1 : Fin 2))))
  -- the map as a monomorphism, and its source collapsed to a point
  obtain ⟨M, i, p, fac, hi, hp⟩ := factorizationData ((monomorphisms SSet).functorCategory A)
    ((monomorphisms SSet).rlp.functorCategory A) u
  have hp' (a) : IsWeakEquivalence (p.app a) := isWeakEquivalence_of_rlp_monomorphisms (hp a)
  let t : Φ 0 ⟶ (Functor.const A).obj Δ[0] :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have ht (a : A) : IsWeakEquivalence (t.app a) :=
    isWeakEquivalence_of_toUnit _ (a.property.2 0 rfl) isWeakEquivalence_toUnit_stdSimplex_zero
  let Q := pushout i t
  have hM (a) : IsWeakEquivalence ((pushout.inl i t).app a) :=
    have : Mono (i.app a) := hi a
    IsWeakEquivalence.of_isPushout_of_mono (i := i.app a) (ht a)
      ((IsPushout.of_hasPushout i t).map ((evaluation _ _).obj a))
  have hk {X Y : SSet.{0}} {f : X ⟶ Y} (h : IsWeakEquivalence f) :
      IsWeakEquivalence (kanReplacement.map f) :=
    (isWeakEquivalence_map_iff kanReplacementUnit isWeakEquivalence_kanReplacementUnit_app f).1 h
  have hk' {X Y : SSet.{0}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y) :
      (kanReplacement.map f).app _ ((kanReplacementUnit.app X).app _ x) =
        (kanReplacementUnit.app Y).app _ y :=
    (congrArg (fun g => g.app _ x) (kanReplacementUnit.naturality f)).symm.trans
      (congrArg (fun z => (kanReplacementUnit.app Y).app _ z) h)
  have hQ {a b : A} (f : a ⟶ b) : IsWeakEquivalence (Q.map f) :=
    (isWeakEquivalence_map_iff (pushout.inl i t) hM f).1
      ((isWeakEquivalence_map_iff p hp' f).2 (f.2 1))
  let v : (Functor.const A).obj Δ[0] ⟶ Q ⋙ kanReplacement :=
    pushout.inr i t ≫ Functor.whiskerLeft Q kanReplacementUnit
  let K : A ⥤ PointedSpace :=
    { obj := fun a => ⟨(Q ⋙ kanReplacement).obj a, SSet.yonedaEquiv (v.app a),
        kanComplex_kanReplacement_obj _⟩
      map := fun f => ⟨(Q ⋙ kanReplacement).map f,
        congrArg SSet.yonedaEquiv ((v.naturality f).symm.trans (Category.id_comp _)), hk (hQ f)⟩
      map_id := fun a => Subtype.ext ((Q ⋙ kanReplacement).map_id a)
      map_comp := fun f g => Subtype.ext ((Q ⋙ kanReplacement).map_comp f g) }
  refine FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _ K ?_ ?_
  · let q : (Functor.const PointedSpace).obj Δ[0] ⟶ toDiagram ⋙ Φ 1 :=
      { app := fun X => SSet.yonedaEquiv.symm X.point
        naturality := fun _ _ f => (Category.id_comp _).trans
          ((congrArg _ f.2.1.symm).trans (SSet.yonedaEquiv_symm_comp _ _).symm) }
    have sq := (IsPushout.of_hasPushout i t).map ((Functor.whiskeringLeft _ _ SSet).obj toDiagram)
    have h : Functor.whiskerLeft toDiagram i ≫ Functor.whiskerLeft toDiagram p =
        Functor.whiskerLeft toDiagram t ≫ q := by
      ext X : 2
      exact (congr_app fac (toDiagram.obj X)).trans ((Category.id_comp (q.app X)).symm.trans
        (congrArg (· ≫ q.app X) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    let r : toDiagram ⋙ Q ⟶ toDiagram ⋙ Φ 1 := sq.desc (Functor.whiskerLeft toDiagram p) q h
    have hr (X) : (pushout.inl i t).app (toDiagram.obj X) ≫ r.app X = p.app (toDiagram.obj X) :=
      congr_app (sq.inl_desc _ _ h) X
    have hr' (X : PointedSpace) : (pushout.inr i t).app (toDiagram.obj X) ≫ r.app X = q.app X :=
      congr_app (sq.inr_desc _ _ h) X
    let N : PointedSpace ⥤ PointedSpace :=
      { obj := fun X => ⟨kanReplacement.obj X.space, (kanReplacementUnit.app X.space).app _ X.point,
          kanComplex_kanReplacement_obj _⟩
        map := fun f => ⟨kanReplacement.map f.1, hk' _ f.2.1, hk f.2.2⟩
        map_id := fun X => Subtype.ext (kanReplacement.map_id _)
        map_comp := fun f g => Subtype.ext (kanReplacement.map_comp _ _) }
    have h₁ : 𝟭 PointedSpace ⟶ N :=
      { app := fun X => ⟨kanReplacementUnit.app X.space, rfl,
          isWeakEquivalence_kanReplacementUnit_app _⟩
        naturality := fun _ _ f => Subtype.ext (kanReplacementUnit.naturality f.1) }
    have h₂ : toDiagram ⋙ K ⟶ N :=
      { app := fun X => ⟨kanReplacement.map (r.app X), hk' _
            ((congrArg SSet.yonedaEquiv (hr' X)).trans (SSet.yonedaEquiv.apply_symm_apply X.point)),
          hk (.of_comp_left (hM _) (hr X ▸ hp' (toDiagram.obj X)))⟩
        naturality := fun _ _ f =>
          Subtype.ext ((Functor.whiskerRight r kanReplacement).naturality f) }
    exact (Zigzag.of_hom h₂).trans (Zigzag.of_inv h₁)
  · let N : A ⥤ A := EquivalenceCategory.lift (ComposableArrows.mk₁ i).flip
      (fun a => ⟨Fin.forall_fin_two.2 ⟨a.property.1 0, by
        have : SSet.KanComplex ((Φ 1).obj a) := a.property.1 1
        have h : Fibration (p.app a) := ⟨antitone_rlp J_le_monomorphisms _ (hp a)⟩
        exact @isFibrant_of_fibration _ _ _ _ _ (M.obj a) ((Φ 1).obj a) (p.app a) h _⟩,
        by rintro r rfl; exact a.property.2 0 rfl⟩)
      fun f => Fin.forall_fin_two.2 ⟨f.2 0, (isWeakEquivalence_map_iff p hp' f).2 (f.2 1)⟩
    have h₁ : N ⟶ 𝟭 A := EquivalenceCategory.liftHom
      (arrowHom (𝟙 _) p fun a => (congr_app fac a).trans (Category.id_comp _).symm)
      fun a => Fin.forall_fin_two.2 ⟨isWeakEquivalence_id _, hp' a⟩
    have h₂ : N ⟶ K ⋙ toDiagram := EquivalenceCategory.liftHom
      (arrowHom t (pushout.inl i t ≫ Functor.whiskerLeft Q kanReplacementUnit) fun a =>
        (congr_app (pushout.condition_assoc (Functor.whiskerLeft Q kanReplacementUnit)) a).trans
          (congrArg (t.app a ≫ ·) (SSet.yonedaEquiv.symm_apply_apply (v.app a)).symm))
      fun a => Fin.forall_fin_two.2
        ⟨ht a, (hM a).comp (isWeakEquivalence_kanReplacementUnit_app _)⟩
    exact (Zigzag.of_inv h₂).trans (Zigzag.of_hom h₁)

/-- The pointed spaces as objects of the iterated spans of pointed spaces. -/
def toCore (n : ℕ) : nerve PointedSpace ⟶ ((pointedSpans n).obj (1 : ℕ)).core :=
  nerveMap toDiagram ≫ spanObjectsToCore n {0}

/-- **The objects of the iterated spans of pointed spaces** are the pointed spaces. -/
theorem isWeakEquivalence_toCore (n : ℕ) : IsWeakEquivalence (toCore n) :=
  isWeakEquivalence_nerveMap_toDiagram.comp isWeakEquivalence_spanObjectsToCore

end PointedSpace

end HigherCat
