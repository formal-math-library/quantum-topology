import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension

/-!
# Extending maps from the pure maps of a class

Let `I` be a class of labelled semi-inert maps closed under pieces and `H` a map on the semi-inert
maps in `I` over the targets that carries the inert arrows at one position to coCartesian edges.
Over a symmetric monoidal infinity-category `H` extends to the labelled maps in `I` with limit
cones at the maps that are not pure, and the arrows to their kept basic pieces go to coCartesian
edges (compare Lurie, *Higher algebra*, proof of Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.exists_class_extension`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {I : LabelledSemiInert σ → Prop}

variable (I) in
/-- The semi-inert maps of a class. -/
abbrev PureClass : Type u :=
  ObjectProperty.FullSubcategory fun s : SemiInertOver σ ↦ I ((ofSemiInert σ).obj s)

variable (I) in
/-- The pure labelled maps of a class, in its opposite. -/
abbrev pureOf : (ObjectProperty.FullSubcategory I)ᵒᵖ → Prop := fun b ↦ IsPure b.unop.obj

/-- The pure maps of a class under a labelled map, in the opposite of the class. -/
def toClass (a : LabelledSemiInert σ) (ha : I a) :
    Join (Below (IsPureIn I) (op a)) (Fin 1) ⥤ (ObjectProperty.FullSubcategory I)ᵒᵖ :=
  (ObjectProperty.lift I (cone (IsPureIn I) (ComposableArrows.mk₀ (op a))).leftOp fun x ↦ by
    obtain ⟨k | l⟩ := x
    · exact k.left.property.2
    · exact ha).rightOp

variable [IsSymmetricMonoidal q]

omit [IsSymmetricMonoidal q] in
/-- An edge over a map that is the leg of a partition cone of pure maps is coCartesian. -/
theorem isCoCartesianEdge_pure {G : nerve (ObjectProperty.FullSubcategory I) ⟶ C}
    (hG : ∀ (a b : ObjectProperty.FullSubcategory I) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
      SemiInertOver.lev a.obj.base = SemiInertOver.lev b.obj.base →
        FinPtd.IsInert g.hom.toHom.hom.right → IsCoCartesianEdge q (G.app _ (nerve.edgeMk g).edge))
    {a b : ObjectProperty.FullSubcategory I} (g : a ⟶ b) (ha : IsPure a.obj) (hb : IsPure b.obj)
    (hg : IsInertHom g.hom) (hne : ∃ z, g.hom.toHom.hom.right z ≠ none) :
    IsCoCartesianEdge q (G.app _ (nerve.edgeMk g).edge) := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hz
  exact hG a b g ha hb ((ha z).symm.trans ((hg.label_eq z z' hz').trans (hb z'))) hg.isInert

/-- At a map of the class the values at its pure maps have a limit cone with coCartesian legs
at the kept basic pieces. -/
theorem exists_class_cone
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    (G : nerve (ObjectProperty.FullSubcategory I) ⟶ C)
    (hGq : G ≫ q = nerveMap (ObjectProperty.ι I) ≫ target σ)
    (hG : ∀ (a b : ObjectProperty.FullSubcategory I) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
      SemiInertOver.lev a.obj.base = SemiInertOver.lev b.obj.base →
        FinPtd.IsInert g.hom.toHom.hom.right → IsCoCartesianEdge q (G.app _ (nerve.edgeMk g).edge))
    (a : ObjectProperty.FullSubcategory I) :
    ∃ F : nerve (Join (Below (IsPureIn I) (op a.obj)) (Fin 1)) ⟶ C.op,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F =
        nerveMap (Join.inclLeft _ (Fin 1) ⋙ toClass a.obj a.property) ≫ dual (𝟭 _) G ∧
      F ≫ opFunctor.map q =
        nerveMap (toClass a.obj a.property) ≫ dual (𝟭 _) (nerveMap (ObjectProperty.ι I) ≫ target σ) ∧
      NerveCone.IsColimitOver (opFunctor.map q) F ∧
      ∀ c : BasicIndex a.obj, c.IsKept → IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge (basicOver hlev hnull a.property c) (0 : Fin 1))))) := by
  have := IsSymmetricMonoidal.isCoCartesianFibration (p := q) |>.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  let Q := ObjectProperty.FullSubcategory I
  let v : nerve Q ⟶ NFin.{u} := nerveMap (ObjectProperty.ι I) ≫ target σ
  refine exists_isColimitOver_cone_of_partitions hlev hnull a.property _ _ ?_ (fun e he ↦ ?_)
    (fun x ↦ IsCoCartesianEdge q (opObjEquiv x)) fun {J} _ _ e he ↦ ?_
  · rw [← hGq]
    rfl
  · let D := e ⋙ Join.inclLeft _ (Fin 1) ⋙ toClass a.obj a.property
    refine isColimitOver_partitionCone (ObjectProperty.ι I) G hGq D he fun j ↦ ?_
    exact isCoCartesianEdge_pure hG (D.map (Join.edge j (0 : Fin 1))).unop
      (e.obj (.right 0)).left.property.1 (e.obj (.left j)).left.property.1 (he.isInertHom j)
      (he.exists_ne_none j)
  · let D : Join J (Fin 1) ⥤ (ObjectProperty.FullSubcategory I)ᵒᵖ :=
      Join.mapPair e (𝟭 (Fin 1)) ⋙ toClass a.obj a.property
    let y : J → Q := fun j ↦ (D.obj (.left j)).unop
    obtain ⟨F, hF₀, hFy, hFp, hFc, hF⟩ := NerveCone.exists_cone_of_partition (p := q)
      (α := fun j ↦ ((D.map (Join.edge j (0 : Fin 1))).unop).hom.toHom.hom.right)
      (fun j ↦ (he.isInertHom j).1) he.existsUnique
      (fun j ↦ G.app _ (nerveEquiv.symm (y j))) fun j ↦
        (congrArg (fun φ : nerve Q ⟶ NFin.{u} ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm (y j))) hGq).trans
          (ComposableArrows.ext₀ rfl)
    refine ⟨F, ?_, ?_, hF, hFc⟩
    · refine NerveCone.hom_ext_of_isDiscrete fun j ↦ opObjEquiv.injective ((hFy j).trans ?_)
      exact congrArg (G.app _) (ComposableArrows.ext₀ rfl)
    · refine NerveCone.hom_ext_of_edges (opObjEquiv.injective (hF₀.trans ?_)) fun j ↦
        opObjEquiv.injective ((hFp j).trans ?_)
      · exact ComposableArrows.ext₀ rfl
      · refine Eq.trans ?_ (dual_edge_comp v D j).symm
        exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [IsSymmetricMonoidal q] in
/-- Restrictions along equal composites are equal. -/
theorem nerveMap_comp_eq {A B D : Type u} [Category.{0} A] [Category.{0} B] [Category.{0} D]
    {Z : SSet.{u}} {Φ : A ⥤ B} {Ψ : B ⥤ D} {Θ : A ⥤ D} (h : Φ ⋙ Ψ = Θ) (g : nerve D ⟶ Z) :
    nerveMap Φ ≫ nerveMap Ψ ≫ g = nerveMap Θ ≫ g := by
  subst h
  rfl

omit [IsSymmetricMonoidal q] in
/-- The cone at an object of the class, read in the class. -/
theorem mapPair_belowClass_comp_toClass (b : (ObjectProperty.FullSubcategory I)ᵒᵖ) :
    Join.mapPair (belowClass b) (𝟭 (Fin 1)) ⋙ toClass b.unop.obj b.unop.property =
      outsideCone (pureOf I) b := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y φ ↦ ?_
  · cases x <;> rfl
  · cases φ <;> rfl

/-- **Extension from the pure maps of a class.** -/
theorem exists_class_extension
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    (H : nerve (PureClass I) ⟶ C)
    (hHq : H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ)
    (hH : ∀ (a b : PureClass I) (g : a ⟶ b), SemiInertOver.lev a.obj = SemiInertOver.lev b.obj →
      FinPtd.IsInert g.hom.hom.right → IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) :
    ∃ F : nerve (ObjectProperty.FullSubcategory I) ⟶ C,
      F ≫ q = nerveMap (ObjectProperty.ι I) ≫ target σ ∧
      nerveMap (ObjectProperty.lift I (ObjectProperty.ι _ ⋙ ofSemiInert σ) fun s ↦ s.property) ≫
          F = H ∧
      (∀ (a b : ObjectProperty.FullSubcategory I) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
        SemiInertOver.lev a.obj.base = SemiInertOver.lev b.obj.base →
          FinPtd.IsInert g.hom.toHom.hom.right →
            IsCoCartesianEdge q (F.app _ (nerve.edgeMk g).edge)) ∧
      ∀ (a : ObjectProperty.FullSubcategory I) (c : BasicIndex a.obj), ¬ IsPure a.obj → c.IsKept →
        IsCoCartesianEdge q (F.app _ (nerve.edgeMk (ObjectProperty.homMk (basicArrow c) :
          a ⟶ ⟨basicObj c, mem_basicObj hlev hnull a.property c⟩)).edge) := by
  have := IsSymmetricMonoidal.isCoCartesianFibration (p := q) |>.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  let Q := ObjectProperty.FullSubcategory I
  let forgetI : Q ⥤ PureClass I :=
    ObjectProperty.lift _ (ObjectProperty.ι I ⋙ forget σ) fun a ↦
      hlev (p := (ofSemiInert σ).obj a.obj.base) (y := a.obj) rfl id a.property
  let v : nerve Q ⟶ NFin.{u} := nerveMap (ObjectProperty.ι I) ≫ target σ
  let G : nerve Q ⟶ C := nerveMap forgetI ≫ H
  have hGq : G ≫ q = v := by
    rw [Category.assoc, hHq]
    rfl
  have hG : ∀ (a b : Q) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
      SemiInertOver.lev a.obj.base = SemiInertOver.lev b.obj.base →
        FinPtd.IsInert g.hom.toHom.hom.right →
          IsCoCartesianEdge q (G.app _ (nerve.edgeMk g).edge) := fun a b g _ _ hl hi ↦ by
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hH _ _ (forgetI.map g) hl hi)
    exact congrArg (H.app _) (nerveMap_app_mk₁ forgetI g)
  choose F hFD hFv hF hFleg using exists_class_cone hlev hnull G hGq hG
  obtain ⟨F', hF'g, hF'v, hF'c⟩ := exists_chainsIn_extension (Y := pureOf I) (v := v)
    ((chainsIn (pureOf I)).ι ≫ G) (by rw [Category.assoc, hGq])
    (fun b _ ↦ nerveMap (Join.mapPair (belowClass b) (𝟭 (Fin 1))) ≫ F b.unop)
    (fun b _ ↦ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hFv b.unop))).trans
      (nerveMap_comp_eq (mapPair_belowClass_comp_toClass b) _))
    (fun b _ ↦ (NerveCone.isColimitOver_comp_iff _ (belowClass_bijective b)).2 (hF b.unop))
    fun b _ ↦ by
      refine (nerveMap_comp_eq (JoinChains.inclLeft_comp_mapPair (belowClass b) (𝟭 (Fin 1)))
        (F b.unop)).trans ?_
      refine ((nerveMap_comp_eq (Ψ := Join.inclLeft _ (Fin 1)) rfl _).symm.trans
        (congrArg (nerveMap (belowClass b) ≫ ·) (hFD b.unop))).trans ?_
      rfl
  have hpure : ∀ (a b : Q) (g : a ⟶ b), IsPure a.obj → IsPure b.obj →
      F'.app _ (nerve.edgeMk g).edge = G.app _ (nerve.edgeMk g).edge := fun a b g ha hb ↦
    congrArg (fun φ ↦ φ.app (op ⦋1⦌) ⟨(nerve.edgeMk g).edge, fun i ↦ match i with
      | 0 => ha
      | 1 => hb⟩) hF'g
  refine ⟨F', hF'v, ?_, fun a b g ha hb hl hi ↦ (hpure a b g ha hb).symm ▸ hG a b g ha hb hl hi,
    fun a c hna hc ↦ ?_⟩
  · ext d x
    refine (congrArg (fun φ ↦ φ.app d ⟨(nerveMap (ObjectProperty.lift I (ObjectProperty.ι _ ⋙
      ofSemiInert σ) fun s ↦ s.property)).app d x, fun i z ↦ rfl⟩) hF'g).trans ?_
    exact congrArg (H.app d) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  · obtain ⟨k, hk⟩ := (belowClass_bijective (op a)).2 (basicOver hlev hnull a.property c)
    have h := hFleg a c hc
    rw [← hk] at h
    have h' := (congrArg (IsCoCartesianEdge q) (congrArg opObjEquiv
      (app_edge_of_mapPair (belowClass (op a)) (F a) _ rfl k))).mp h
    rw [← hF'c (op a) hna, dual_edge_comp] at h'
    refine (congrArg (IsCoCartesianEdge q) (congrArg (F'.app _) ?_)).mp h'
    have key : ∀ k' : Below (IsPureIn I) (op a.obj), (belowClass (op a)).obj k = k' →
        ∀ f : a ⟶ ⟨k'.left.obj.unop, k'.left.property.2⟩, f.hom = k'.hom.unop →
          ComposableArrows.mk₁ ((outsideCone (pureOf I) (op a)).map
            (Join.edge k (0 : Fin 1))).unop = (nerve.edgeMk f).edge := by
      rintro _ rfl f hf
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact congrArg Quiver.Hom.unop (Category.comp_id k.hom) |>.trans (ObjectProperty.hom_ext _ hf.symm)
    exact key _ hk _ rfl

end InfinityCat.LabelledSemiInert
