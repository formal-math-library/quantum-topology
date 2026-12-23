import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.PieceCones
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition

/-!
# Admissible maps are right Kan extensions from the pure maps

Over a symmetric monoidal infinity-category a map on the labelled semi-inert maps that carries a
partition cone to coCartesian edges over the targets carries it to a limit cone.  So an
admissible map is a right Kan extension from the pure maps, and from the pure maps of a class
closed under pieces on that class (compare Lurie, *Higher algebra*, proof of Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.isColimitOver_partitionCone`
* `InfinityCat.LabelledSemiInert.isRightKanExtension_isPure`
* `InfinityCat.LabelledSemiInert.isRightKanExtension_initialPart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- An arrow read backwards by the dual of a map. -/
theorem dual_edge {Q : Type u} [Category.{0} Q] (F : nerve Q ⟶ C) {a c : Qᵒᵖ} (φ : a ⟶ c) :
    opObjEquiv ((dual (𝟭 Qᵒᵖ) F).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.unop) := by
  refine congrArg (F.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An edge of the cone on a partition, read backwards. -/
theorem dual_edge_comp {Q : Type u} [Category.{0} Q] (F : nerve Q ⟶ C) {J : Type u}
    [Category.{0} J] (D : Join J (Fin 1) ⥤ Qᵒᵖ) (j : J) :
    opObjEquiv ((nerveMap D ≫ dual (𝟭 _) F).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge j (0 : Fin 1)))) =
      F.app (op ⦋1⦌) (ComposableArrows.mk₁ (D.map (Join.edge j (0 : Fin 1))).unop) := by
  refine Eq.trans ?_ (dual_edge F _)
  exact congrArg (fun x ↦ opObjEquiv ((dual (𝟭 Qᵒᵖ) F).app (op ⦋1⦌) x))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable [IsSymmetricMonoidal q]

/-- **A partition cone with coCartesian edges is a limit cone.** -/
theorem isColimitOver_partitionCone {Q : Type u} [Category.{0} Q] (Γ : Q ⥤ LabelledSemiInert σ)
    (F : nerve Q ⟶ C) (hq : F ≫ q = nerveMap Γ ≫ target σ) {J : Type u} [Category.{0} J]
    [IsDiscrete J] (D : Join J (Fin 1) ⥤ Qᵒᵖ) (hD : IsPartitionCone (D ⋙ Γ.op))
    (hcart : ∀ j, IsCoCartesianEdge q
      (F.app _ (nerve.edgeMk (D.map (Join.edge j (0 : Fin 1))).unop).edge)) :
    NerveCone.IsColimitOver (opFunctor.map q) (nerveMap D ≫ dual (𝟭 _) F) := by
  refine NerveCone.isColimitOver_opFunctor_map_of_partition
    (α := fun j ↦ (Γ.map (D.map (Join.edge j (0 : Fin 1))).unop).toHom.hom.right)
    (fun j ↦ (hD.isInertHom j).1) hD.existsUnique _ ?_ (fun j ↦ ?_) fun j ↦ ?_
  · have hv : opObjEquiv ((nerveMap D ≫ dual (𝟭 _) F).app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right (0 : Fin 1)))) =
          F.app (op ⦋0⦌) (ComposableArrows.mk₀ (D.obj (.right 0)).unop) :=
      congrArg (F.app _) (ComposableArrows.ext₀ rfl)
    refine (congrArg (q.app _) hv).trans ((congrArg (fun φ : nerve Q ⟶
      NFin.{u} ↦ φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (D.obj (.right 0)).unop)) hq).trans ?_)
    exact ComposableArrows.ext₀ rfl
  · refine (congrArg (q.app _) (dual_edge_comp F D j)).trans ((congrArg (fun φ : nerve
      Q ⟶ NFin.{u} ↦ φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (D.map (Join.edge j (0 : Fin 1))).unop)) hq).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (congrArg (IsCoCartesianEdge q) (dual_edge_comp F D j)).mpr (hcart j)

variable {F : nerve (LabelledSemiInert σ) ⟶ C}

/-- An admissible map has limit cones at the labelled maps of a class over its pure maps. -/
theorem IsAdmissible.isColimitOver_cone (hF : IsAdmissible q F) {I : LabelledSemiInert σ → Prop}
    (hlev : ∀ {p y : LabelledSemiInert σ}, SemiInertOver.lev p.base = SemiInertOver.lev y.base →
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) → I y → I p)
    (hnull : ∀ p : LabelledSemiInert σ, SemiInertOver.IsNull p.base → I p)
    {a : LabelledSemiInert σ} (ha : I a) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (IsPureIn I) (ComposableArrows.mk₀ (op a))) ≫ dual (𝟭 _) F) := by
  have := IsSymmetricMonoidal.isCoCartesianFibration (p := q) |>.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  exact isColimitOver_cone_of_partitions hlev hnull ha _ fun e he ↦
    isColimitOver_partitionCone (𝟭 _) F hF.1 _ he fun j ↦ hF.2 _ _ _ (he.isInertHom j)

/-- **An admissible map is a right Kan extension from the pure maps.** -/
theorem isRightKanExtension_isPure (hF : IsAdmissible q F) :
    IsRightKanExtension q IsPure F := fun b _ ↦ by
  have h := hF.isColimitOver_cone (I := fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (a := b.unop) trivial
  have key : ∀ (Y : (LabelledSemiInert σ)ᵒᵖ → Prop), Y = IsPureIn (fun _ ↦ True) →
      NerveCone.IsColimitOver (opFunctor.map q)
        (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ dual (𝟭 _) F) := by
    rintro _ rfl
    exact h
  exact key _ (funext fun c ↦ propext (and_iff_left trivial).symm)

variable {I : LabelledSemiInert σ → Prop}

/-- The pure maps of a class over one of its objects, as pure maps over it. -/
def belowClass (b : (ObjectProperty.FullSubcategory I)ᵒᵖ) :
    Below (fun a : (ObjectProperty.FullSubcategory I)ᵒᵖ ↦
        IsPure a.unop.obj) b ⥤ Below (IsPureIn I) (op b.unop.obj) where
  obj k := CostructuredArrow.mk (S := ObjectProperty.ι (IsPureIn I))
    (Y := (⟨op k.left.obj.unop.obj, k.left.property, k.left.obj.unop.property⟩ :
      ObjectProperty.FullSubcategory (IsPureIn I))) k.hom.unop.hom.op
  map φ := CostructuredArrow.homMk (ObjectProperty.homMk φ.left.hom.unop.hom.op)
    (congrArg (fun ψ ↦ ψ.unop.hom.op) (CostructuredArrow.w φ))

instance (b : (ObjectProperty.FullSubcategory I)ᵒᵖ) :
    (belowClass b).Full where
  map_surjective ψ := ⟨CostructuredArrow.homMk
    (ObjectProperty.homMk (ObjectProperty.homMk ψ.left.hom.unop).op)
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (congrArg Quiver.Hom.unop (CostructuredArrow.w ψ)))), CostructuredArrow.hom_ext _ _ rfl⟩

instance (b : (ObjectProperty.FullSubcategory I)ᵒᵖ) :
    (belowClass b).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (congrArg (fun ψ ↦ ψ.left.hom.unop) h))))

/-- It is bijective on objects. -/
theorem belowClass_bijective (b : (ObjectProperty.FullSubcategory I)ᵒᵖ) :
    Function.Bijective (belowClass b).obj := by
  refine ⟨fun k k' h ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨⟨⟨a, ha⟩, hp⟩, f, rfl⟩ := k.mk_surjective
    obtain ⟨⟨⟨a', ha'⟩, hp'⟩, f', rfl⟩ := k'.mk_surjective
    obtain rfl : a = a' := congrArg (fun e ↦ e.left.obj.unop) h
    have e : f.unop.hom.op = f'.unop.hom.op := eq_of_heq (congr_arg_heq (fun e ↦ e.hom) h)
    obtain rfl : f = f' :=
      Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop e))
    rfl
  · obtain ⟨⟨y, hp, hy⟩, g, rfl⟩ := k.mk_surjective
    exact ⟨CostructuredArrow.mk
      (S := ObjectProperty.ι (fun a : (ObjectProperty.FullSubcategory I)ᵒᵖ ↦
        IsPure a.unop.obj))
      (Y := (⟨op ⟨y.unop, hy⟩, hp⟩ : ObjectProperty.FullSubcategory _))
      (ObjectProperty.homMk (P := I) g.unop).op, rfl⟩

/-- **On the initial part an admissible map is a right Kan extension from the pure maps.** -/
theorem isRightKanExtension_initialPart (hF : IsAdmissible q F) :
    IsRightKanExtension q (fun a : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) ↦
      IsPure a.obj) (nerveMap (ObjectProperty.ι _) ≫ F) := fun b _ ↦ by
  have h := hF.isColimitOver_cone (I := IsInitialPart)
    (fun hl hn hy ↦ hy.imp hl.trans hn) (fun _ ↦ Or.inr) (a := b.unop.obj) b.unop.property
  refine Eq.mp (congrArg (NerveCone.IsColimitOver _) ?_)
    ((NerveCone.isColimitOver_comp_iff (belowClass (I := IsInitialPart) b) (belowClass_bijective b)).2 h)
  have hΦ : Join.mapPair (belowClass (I := IsInitialPart) b) (𝟭 (Fin 1)) ⋙
      cone (IsPureIn IsInitialPart) (ComposableArrows.mk₀ (op b.unop.obj)) =
        cone (fun a : (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)))ᵒᵖ ↦
          IsPure a.unop.obj) (ComposableArrows.mk₀ b) ⋙ (ObjectProperty.ι _).op := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y φ ↦ ?_
    · cases x <;> rfl
    · cases φ <;> rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun Φ ↦ nerveMap Φ ≫ dual (𝟭 _) F) hΦ).trans ?_)
  rfl

end InfinityCat.LabelledSemiInert
