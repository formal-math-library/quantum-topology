import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.KanExtension.Slices
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity

/-!
# The objects `[-1]` and `[0]` of the augmented simplex category

In the opposite of the augmented simplex category the objects `[-1]` and `[0]` span an arrow, and
those under `[n]` are one object over `[-1]` and the `n + 1` vertices of `[n]`.  So for a functor
with final value at `[-1]` the value at `[n]` is the limit over the objects `[-1]` and `[0]` exactly
when it is the product over the vertices.

## Main definitions and results

* `InfinityCat.AugmentedIndex.IsLow`: the objects `[-1]` and `[0]`.
* `InfinityCat.AugmentedIndex.isColimitOver_iff_isColimitCocone_vertexCone`: the limits over them.
-/

universe u

open CategoryTheory Simplicial SSet Opposite Limits
open InfinityCat.KanExtension InfinityCat.NerveCone

namespace InfinityCat.AugmentedIndex

/-- The opposite of the augmented simplex category, in the universe of the simplicial sets. -/
abbrev Index := AsSmall.{u} AugmentedSimplexCategoryᵒᵖ

/-- The object `[0]`. -/
abbrev zero : Index.{u} := AsSmall.up.obj (op (WithInitial.of ⦋0⦌))

/-- The object `[-1]`. -/
abbrev star : Index.{u} := AsSmall.up.obj (op WithInitial.star)

/-- The objects `[-1]` and `[0]` of the augmented simplex category. -/
def IsLow (a : Index.{u}) : Prop := a = star ∨ a = zero

/-- The object `[-1]` is terminal in the opposite. -/
def isTerminalStar : IsTerminal star.{u} :=
  IsTerminal.ofUniqueHom
    (fun a ↦ AsSmall.up.map (WithInitial.starInitial.to (unop (ULift.down a))).op)
    fun _ _ ↦ ULift.ext _ _ (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))

/-- The arrows to the object `[-1]`. -/
def toStar : 𝟭 Index.{u} ⟶ (Functor.const Index.{u}).obj star where
  app a := isTerminalStar.from a
  naturality _ _ _ := isTerminalStar.hom_ext _ _

instance : Subsingleton (zero.{u} ⟶ zero) :=
  ⟨fun _ _ ↦ ULift.ext _ _ (Quiver.Hom.unop_inj (Subsingleton.elim (α := (⦋0⦌ ⟶ ⦋0⦌)) _ _))⟩

instance : IsEmpty (star.{u} ⟶ zero) := ⟨fun f ↦ nomatch f.down.unop⟩

/-- The two objects and the arrow between them. -/
abbrev augmentation : Fin 2 ⥤ Index.{u} := augmentationOpEdge.edge

instance : augmentation.{u}.Full where
  map_surjective {i j} f := by
    match i, j with
    | 0, 0 => exact ⟨𝟙 _, Subsingleton.elim (α := (zero.{u} ⟶ zero)) _ _⟩
    | 0, 1 => exact ⟨homOfLE (by decide), isTerminalStar.hom_ext _ _⟩
    | 1, 0 => exact isEmptyElim (α := (star.{u} ⟶ zero)) f
    | 1, 1 => exact ⟨𝟙 _, isTerminalStar.hom_ext _ _⟩

instance : augmentation.{u}.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The two objects are distinct. -/
theorem augmentation_obj_injective : Function.Injective augmentation.{u}.obj := fun i j h ↦ by
  have h₀ : ¬ (zero.{u} = star) := fun e ↦ isEmptyElim (α := (star.{u} ⟶ zero)) (eqToHom e.symm)
  match i, j with
  | 0, 0 => rfl
  | 0, 1 => exact absurd h h₀
  | 1, 0 => exact absurd h.symm h₀
  | 1, 1 => rfl

/-- The arrow between the two objects, as a map of simplicial sets. -/
abbrev lowEdge : (Δ[1] : SSet.{u}) ⟶ nerve Index.{u} :=
  SSet.yonedaEquiv.symm augmentationOpEdge.edge

/-- The chains of the two objects are those of the arrow. -/
theorem exists_lowEdge_app_eq {d : SimplexCategoryᵒᵖ} (x : (nerve Index.{u}).obj d)
    (hx : ∀ i, IsLow ((x : ComposableArrows Index d.unop.len).obj i)) :
    ∃ t, lowEdge.app d t = x := by
  obtain ⟨t, rfl⟩ := JoinChains.exists_comp_eq augmentation (x : ComposableArrows Index d.unop.len)
    fun i ↦ (hx i).elim (fun h ↦ ⟨1, h.symm⟩) fun h ↦ ⟨0, h.symm⟩
  exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk t.toOrderHom), rfl⟩

instance : Mono lowEdge.{u} :=
  have := fun d ↦ (mono_iff_injective (lowEdge.{u}.app d)).2 fun _ _ h ↦
    SSet.stdSimplex.ext _ _ fun i ↦ augmentation_obj_injective
      (congrArg (fun c : ComposableArrows Index d.unop.len ↦ c.obj i) h)
  NatTrans.mono_of_mono_app _

/-- The object `[n]`. -/
abbrev top (n : ℕ) : Index.{u} := AsSmall.up.obj (op (WithInitial.of ⦋n⦌))

/-- The objects `[-1]` and `[0]` over `[n]`. -/
abbrev LowBelow (n : ℕ) : Type u :=
  KanExtension.Below (fun a : Index.{u}ᵒᵖ ↦ IsLow a.unop) (op (top n))

/-- The objects over `[n]` that are vertices. -/
def IsVertex {n : ℕ} (a : LowBelow.{u} n) : Prop := a.left.obj = op zero

/-- A vertex of `[n]`. -/
abbrev vertex (n : ℕ) (i : Fin (n + 1)) : op zero.{u} ⟶ op (top n) :=
  (AsSmall.up.map (Quiver.Hom.op (X := WithInitial.of ⦋0⦌) (Y := WithInitial.of ⦋n⦌)
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))).op

/-- Every arrow from `[0]` to `[n]` is a vertex. -/
theorem exists_vertex_eq {n : ℕ} (f : op zero.{u} ⟶ op (top n)) : ∃ i, vertex n i = f :=
  ⟨(show ⦋0⦌ ⟶ ⦋n⦌ from f.unop.down.unop).toOrderHom 0, by
    refine Quiver.Hom.unop_inj (ULift.ext _ _ (Quiver.Hom.unop_inj ?_))
    exact (SimplexCategory.eq_const_of_zero _).symm⟩

/-- The vertices are distinct. -/
theorem vertex_injective (n : ℕ) : Function.Injective (vertex.{u} n) := fun _ _ h ↦
  congrArg (fun f : op zero.{u} ⟶ op (top n) ↦
    (show ⦋0⦌ ⟶ ⦋n⦌ from f.unop.down.unop).toOrderHom 0) h

/-- A vertex of `[n]` as an object over `[n]`. -/
abbrev vertexObj (n : ℕ) (f : op zero.{u} ⟶ op (top n)) : LowBelow.{u} n :=
  CostructuredArrow.mk (S := ObjectProperty.ι fun a : Index.{u}ᵒᵖ ↦ IsLow a.unop)
    (Y := (⟨op zero, Or.inr rfl⟩ : ObjectProperty.FullSubcategory _)) f

/-- The vertices of `[n]`, as objects over `[n]`. -/
def vertices (n : ℕ) :
    Discrete (ULift.{u} (Fin (n + 1))) ⥤ ObjectProperty.FullSubcategory (IsVertex.{u} (n := n)) :=
  Discrete.functor fun i ↦ ⟨vertexObj n (vertex n i.down), rfl⟩

instance (n : ℕ) : (vertices.{u} n).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The vertices over `[n]` are the vertices of `[n]`. -/
theorem vertices_bijective (n : ℕ) : Function.Bijective (vertices.{u} n).obj := by
  constructor
  · intro i j h
    refine Discrete.ext (ULift.ext _ _ (vertex_injective.{u} n ?_))
    exact eq_of_heq (congr_arg_heq (fun z ↦ Comma.hom (ObjectProperty.FullSubcategory.obj z)) h)
  · rintro ⟨a, ha⟩
    obtain ⟨⟨c, hc⟩, f, rfl⟩ := a.mk_surjective
    obtain rfl : c = op zero := ha
    obtain ⟨i, rfl⟩ := exists_vertex_eq f
    exact ⟨⟨⟨i⟩⟩, rfl⟩

instance (n : ℕ) : (vertices.{u} n).Full where
  map_surjective {i j} f := by
    have hz : Subsingleton (op zero.{u} ⟶ op zero) :=
      ⟨fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim (α := (zero.{u} ⟶ zero)) _ _)⟩
    have h : f.hom.left.hom ≫ vertex n j.as.down = vertex n i.as.down := CostructuredArrow.w f.hom
    obtain rfl : i = j := by
      refine Discrete.ext (ULift.ext _ _ (vertex_injective.{u} n ?_))
      exact h.symm.trans ((congrArg (· ≫ vertex n j.as.down)
        (hz.elim f.hom.left.hom (𝟙 _))).trans (Category.id_comp _))
    exact ⟨𝟙 _, ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (hz.elim _ _)))⟩

/-- The cone of the vertices of `[n]`. -/
def vertexCone (n : ℕ) : Join (Discrete (ULift.{u} (Fin (n + 1)))) (Fin 1) ⥤ Index.{u}ᵒᵖ :=
  Join.mapPair (vertices n) (𝟭 _) ⋙ JoinChains.part 0 IsVertex ⋙
    KanExtension.cone (fun a : Index.{u}ᵒᵖ ↦ IsLow a.unop) (ComposableArrows.mk₀ (op (top n)))

/-- The cone of the vertices starts constantly at the object `[0]`. -/
theorem ι₀_vertexCone (n : ℕ) : ι₀ ≫ cylinder _ ≫ nerveMap (vertexCone.{u} n) =
    SSet.const (nerveEquiv.symm (op zero)) := by
  rw [← nerveMap_const]
  ext d x
  have hz : Subsingleton (op zero.{u} ⟶ op zero) :=
    ⟨fun _ _ ↦ Quiver.Hom.unop_inj (Subsingleton.elim (α := (zero.{u} ⟶ zero)) _ _)⟩
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (hz.elim _ _)

variable {E : SSet.{u}} [Quasicategory E]

/-- **Limits over the objects `[-1]` and `[0]`.**  If the value at `[-1]` is final, the value at
`[n]` is the limit over the objects `[-1]` and `[0]` exactly when it is the product over the
vertices. -/
theorem isColimitOver_iff_isColimitCocone_vertexCone (n : ℕ) {Y : nerve Index.{u} ⟶ E}
    (hY : IsStronglyFinal (Y.app (op ⦋0⦌) (nerveEquiv.symm star))) :
    NerveCone.IsColimitOver (opFunctor.map (terminal.from E))
        (nerveMap (KanExtension.cone (fun a : Index.{u}ᵒᵖ ↦ IsLow a.unop)
          (ComposableArrows.mk₀ (op (top n)))) ≫ dual (𝟭 _) Y) ↔
      IsColimitCocone (cylinder _ ≫ nerveMap (vertexCone n) ≫ dual (𝟭 _) Y)
        (opObjEquiv.symm (Y.app (op ⦋0⦌) (nerveEquiv.symm (top n)))) := by
  have : Quasicategory E.op := SSet.JoyalHorn.quasicategory_op
  have hT := IsTerminal.isTerminalObj SSet.opFunctor (⊤_ SSet.{u}) terminalIsTerminal
  have : InnerFibration (opFunctor.map (terminal.from E)) :=
    (quasicategory_iff_of_isTerminal _ hT).1 inferInstance
  have : Quasicategory (opFunctor.obj (⊤_ SSet.{u})) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) hT).2 inferInstance
  let F := nerveMap (KanExtension.cone (fun a : Index.{u}ᵒᵖ ↦ IsLow a.unop)
    (ComposableArrows.mk₀ (op (top n)))) ≫ dual (𝟭 _) Y
  have hw : ∀ w : LowBelow.{u} n, ¬ IsVertex w →
      NerveCone.IsColimitOver.{u, u} (opFunctor.map (terminal.from E))
        (nerveMap (KanExtension.cone.{u, u} IsVertex (ComposableArrows.mk₀ w)) ≫
          nerveMap (Join.inclLeft _ (Fin 1)) ≫ F) := by
    intro w hw
    have hs : w.left.obj = op star := w.left.property.elim (fun h ↦ congrArg op h)
      fun h ↦ absurd (congrArg op h) hw
    have : IsEmpty ((nerve (Below.{u, u} IsVertex ((ComposableArrows.mk₀ w).obj 0))) _⦋0⦌) := by
      refine ⟨fun x ↦ ?_⟩
      let a : Below.{u, u} IsVertex w := nerveEquiv x
      have ha : a.left.obj.left.obj = op zero := a.left.property
      have f : op zero.{u} ⟶ op star := eqToHom ha.symm ≫ a.hom.left.hom ≫ eqToHom hs
      exact isEmptyElim f.unop
    refine (isColimitOver_iff_isColimitCocone.{u, u} hT _).2
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 ?_)
    convert (isStronglyFinal_iff_isStronglyInitial_op _).1 hY using 1
    exact congrArg (fun z ↦ opObjEquiv.symm (Y.app (op ⦋0⦌) z))
      (ComposableArrows.ext₀ (by exact congrArg unop hs))
  refine (isColimitOver_restriction_iff.{u, u} F hw).symm.trans
    ((isColimitOver_comp_iff.{u, u} (vertices n) (vertices_bijective n)).symm.trans
      ((isColimitOver_iff_isColimitCocone.{u, u} hT _).trans (iff_of_eq ?_)))
  exact congrArg (IsColimitCocone _) (congrArg (fun z ↦ opObjEquiv.symm (Y.app (op ⦋0⦌) z))
    (ComposableArrows.ext₀ rfl))

end InfinityCat.AugmentedIndex
