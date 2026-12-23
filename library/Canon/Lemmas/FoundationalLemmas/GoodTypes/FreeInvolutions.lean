import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Involutions without fixed points

Types with an involution that has no fixed point have the colimits of all small filtered
categories: in a filtered colimit a point is moved by the involution, as it is already at some
stage.  They lack a sifted colimit: the free ones on finitely many generators form a small
category with binary coproducts, whose nerve is sifted, and the involution of the free one on
one generator is a morphism, so a cocone on the inclusion would send a generator to a fixed
point.

## Main results

* `FoundationalLemmas.GoodTypes.FreeInvol.hasColimitsOfShape_of_isFiltered`: small filtered
  colimits exist.
* `FoundationalLemmas.GoodTypes.isSifted_nerve_involShape`,
  `FoundationalLemmas.GoodTypes.small_nerve_involShape`: the shape is sifted and small.
* `FoundationalLemmas.GoodTypes.not_hasColimitsOfShape_nerve_freeInvol`: the colimits of that
  shape do not exist.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- A type with an involution without fixed point. -/
structure FreeInvol : Type 1 where
  /-- The type. -/
  carrier : Type
  /-- The involution. -/
  flip : carrier → carrier
  /-- It is an involution. -/
  flip_flip : ∀ x, flip (flip x) = x
  /-- It has no fixed point. -/
  flip_ne : ∀ x, flip x ≠ x

namespace FreeInvol

/-- The morphisms commute with the involutions. -/
instance category : Category.{0} FreeInvol where
  Hom X Y := {f : X.carrier → Y.carrier // ∀ x, f (X.flip x) = Y.flip (f x)}
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun x => (congrArg g.1 (f.2 x)).trans (g.2 _)⟩

variable {J : Type 1} [Category.{0} J] (F : J ⥤ FreeInvol)

/-- A point of a diagram and its image under a morphism of the shape. -/
def ColimitRel (s t : Σ j, (F.obj j).carrier) : Prop :=
  ∃ e : s.1 ⟶ t.1, (F.map e).1 s.2 = t.2

/-- The involution on the quotient of the points of a diagram. -/
def quotFlip : Quot (ColimitRel F) → Quot (ColimitRel F) :=
  Quot.map (fun s => ⟨s.1, (F.obj s.1).flip s.2⟩) fun s _ ⟨e, he⟩ =>
    ⟨e, ((F.map e).2 s.2).trans (congrArg _ he)⟩

/-- For a filtered shape, points with the same class agree at a later stage. -/
theorem exists_map_eq_of_eqvGen [IsFiltered J] {s t : Σ j, (F.obj j).carrier}
    (h : Relation.EqvGen (ColimitRel F) s t) :
    ∃ (k : J) (f : s.1 ⟶ k) (g : t.1 ⟶ k), (F.map f).1 s.2 = (F.map g).1 t.2 := by
  induction h with
  | rel s t h =>
    obtain ⟨e, he⟩ := h
    exact ⟨t.1, e, 𝟙 _, he.trans (by rw [F.map_id]; rfl)⟩
  | refl s => exact ⟨s.1, 𝟙 _, 𝟙 _, rfl⟩
  | symm s t _ ih =>
    obtain ⟨k, f, g, he⟩ := ih
    exact ⟨k, g, f, he.symm⟩
  | trans r s t _ _ ih₁ ih₂ =>
    obtain ⟨k, f, g, he⟩ := ih₁
    obtain ⟨k', f', g', he'⟩ := ih₂
    obtain ⟨m, a, b, hab⟩ := IsFiltered.span g f'
    refine ⟨m, f ≫ a, g' ≫ b, ?_⟩
    rw [F.map_comp, F.map_comp]
    exact (congrArg (F.map a).1 he).trans ((congrFun (congrArg Subtype.val
      (show F.map g ≫ F.map a = F.map f' ≫ F.map b by
        rw [← F.map_comp, hab, F.map_comp])) s.2).trans
        (congrArg (F.map b).1 he'))

/-- For a filtered shape the involution on the quotient has no fixed point. -/
theorem quotFlip_ne [IsFiltered J] (q : Quot (ColimitRel F)) : quotFlip F q ≠ q := by
  obtain ⟨⟨j, x⟩, rfl⟩ := Quot.mk_surjective q
  intro h
  obtain ⟨k, f, g, he⟩ := exists_map_eq_of_eqvGen F (Quot.eqvGen_exact h)
  refine (F.obj (IsFiltered.coeq f g)).flip_ne ((F.map (g ≫ IsFiltered.coeqHom f g)).1 x) ?_
  rw [← (F.map (g ≫ IsFiltered.coeqHom f g)).2 x]
  refine (congrFun (congrArg (fun e => (F.map e).1)
    (IsFiltered.coeq_condition f g).symm) _).trans ?_
  rw [F.map_comp, F.map_comp]
  exact congrArg (F.map (IsFiltered.coeqHom f g)).1 he

variable [Small.{0} J] [IsFiltered J]

/-- The colimit of a small filtered diagram, on a small copy of the quotient. -/
noncomputable def colimitObj : FreeInvol :=
  haveI : Small.{0} (Quot (ColimitRel F)) := small_of_surjective Quot.mk_surjective
  { carrier := Shrink.{0} (Quot (ColimitRel F))
    flip := fun z => equivShrink _ (quotFlip F ((equivShrink _).symm z))
    flip_flip := fun z => by
      rw [Equiv.symm_apply_apply]
      obtain ⟨q, rfl⟩ := (equivShrink _).surjective z
      rw [Equiv.symm_apply_apply]
      obtain ⟨s, rfl⟩ := Quot.mk_surjective q
      exact congrArg (equivShrink _ ∘ Quot.mk _) (Sigma.ext rfl
        (heq_of_eq ((F.obj s.1).flip_flip s.2)))
    flip_ne := fun z h => quotFlip_ne F _
      (((equivShrink _).symm_apply_apply _).symm.trans (congrArg (equivShrink _).symm h)) }

/-- The category has the colimits of every small filtered category. -/
theorem hasColimitsOfShape_of_isFiltered : Limits.HasColimitsOfShape J FreeInvol := by
  refine ⟨fun F => ?_⟩
  have : Small.{0} (Quot (ColimitRel F)) := small_of_surjective Quot.mk_surjective
  let ι : ∀ j, F.obj j ⟶ colimitObj F := fun j =>
    ⟨fun x => equivShrink _ (Quot.mk _ ⟨j, x⟩), fun x =>
      (congrArg (equivShrink _ ∘ quotFlip F)
        ((equivShrink (Quot (ColimitRel F))).symm_apply_apply (Quot.mk _ ⟨j, x⟩))).symm⟩
  let c : Limits.Cocone F :=
    { pt := colimitObj F
      ι :=
        { app := ι
          naturality := fun i j e => Subtype.ext (funext fun x =>
            congrArg (equivShrink _) (Quot.sound ⟨e, rfl⟩).symm) } }
  let l : ∀ d : Limits.Cocone F, Quot (ColimitRel F) → d.pt.carrier := fun d =>
    Quot.lift (fun s => (d.ι.app s.1).1 s.2) fun s t ⟨e, he⟩ => by
      rw [← he]
      exact (congrFun (congrArg Subtype.val (d.w e)) s.2).symm
  exact ⟨⟨c,
    { desc := fun d => ⟨fun z => l d ((equivShrink _).symm z), fun z => by
        obtain ⟨q, rfl⟩ := (equivShrink (Quot (ColimitRel F))).surjective z
        obtain ⟨s, rfl⟩ := Quot.mk_surjective q
        change l d ((equivShrink _).symm (equivShrink _ _)) = _
        simp only [Equiv.symm_apply_apply]
        exact (d.ι.app s.1).2 s.2⟩
      fac := fun d j => Subtype.ext (funext fun x =>
        congrArg (l d) ((equivShrink (Quot (ColimitRel F))).symm_apply_apply _))
      uniq := fun d m hm => Subtype.ext (funext fun z => by
        obtain ⟨q, rfl⟩ := (equivShrink (Quot (ColimitRel F))).surjective z
        obtain ⟨s, rfl⟩ := Quot.mk_surjective q
        refine (congrFun (congrArg Subtype.val (hm s.1)) s.2).trans ?_
        exact (congrArg (l d)
          ((equivShrink (Quot (ColimitRel F))).symm_apply_apply (Quot.mk _ s))).symm) }⟩⟩

end FreeInvol

/-- The shape: a natural number stands for the free involution on that many generators. -/
structure InvolShape : Type 1 where
  /-- The shape on a given number of generators. -/
  of ::
  /-- The number of generators. -/
  card : ℕ

namespace InvolShape

/-- A morphism sends each generator to a generator or to its image under the involution. -/
instance category : Category.{0} InvolShape where
  Hom m n := Fin m.card → Fin n.card × Bool
  id _ := fun i => (i, false)
  comp f g := fun i => ((g (f i).1).1, xor (f i).2 (g (f i).1).2)
  id_comp _ := funext fun _ => Prod.ext rfl (Bool.false_xor _)
  comp_id _ := funext fun _ => Prod.ext rfl (Bool.xor_false _)
  assoc _ _ _ := funext fun _ => Prod.ext rfl (Bool.xor_assoc _ _ _)

/-- There is an object. -/
instance : Nonempty InvolShape := ⟨of 0⟩

/-- The coproduct of two objects: the sum of the numbers of generators. -/
def sum : InvolShape × InvolShape ⥤ InvolShape where
  obj X := of (X.1.card + X.2.card)
  map {X Y} f := Fin.addCases (fun a => (Fin.castAdd _ (f.1 a).1, (f.1 a).2))
    fun b => (Fin.natAdd _ (f.2 b).1, (f.2 b).2)
  map_id X := funext fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact Fin.addCases_left a
    · exact Fin.addCases_right b
  map_comp f g := funext fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [CategoryStruct.comp]
    · simp [CategoryStruct.comp]

/-- The sum is left adjoint to the diagonal. -/
def sumAdjunction : sum ⊣ Functor.diag InvolShape :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => (fun a => f (Fin.castAdd _ a), fun b => f (Fin.natAdd _ b))
          invFun := fun g => Fin.addCases g.1 g.2
          left_inv := fun f => funext fun i => by
            refine Fin.addCases (fun a => ?_) (fun b => ?_) i
            · exact Fin.addCases_left a
            · exact Fin.addCases_right b
          right_inv := fun g => Prod.ext (funext fun a => by simp) (funext fun b => by simp) }
      homEquiv_naturality_left_symm := fun f g => funext fun i => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [CategoryStruct.comp, sum, DFunLike.coe, EquivLike.coe]
        · simp [CategoryStruct.comp, sum, DFunLike.coe, EquivLike.coe]
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The shape has a small set of objects. -/
instance : Small.{0} InvolShape :=
  small_of_injective (f := InvolShape.card) fun ⟨_⟩ ⟨_⟩ h => congrArg InvolShape.of h

/-- The inclusion of the free involutions. -/
def incl : InvolShape ⥤ FreeInvol where
  obj n :=
    { carrier := Fin n.card × Bool
      flip := fun x => (x.1, !x.2)
      flip_flip := fun x => Prod.ext rfl (Bool.not_not _)
      flip_ne := fun x h => by simpa using congrArg Prod.snd h }
  map f := ⟨fun x => ((f x.1).1, xor x.2 (f x.1).2), fun x => Prod.ext rfl (by simp)⟩
  map_id n := Subtype.ext (funext fun x => Prod.ext rfl (Bool.xor_false _))
  map_comp f g := Subtype.ext (funext fun x => Prod.ext rfl (Bool.xor_assoc _ _ _).symm)

end InvolShape

/-- The nerve of the shape is sifted. -/
theorem isSifted_nerve_involShape : IsSifted (nerve InvolShape) :=
  isSifted_nerve_of_adjunction_diag InvolShape.sumAdjunction

/-- The nerve of the shape is small. -/
theorem small_nerve_involShape (m : SimplexCategoryᵒᵖ) : Small.{0} ((nerve InvolShape).obj m) :=
  small_nerve_obj_of_locallySmall InvolShape m

/-- The free involutions on finitely many generators have no cocone: the morphism that exchanges
the two points of the free involution on one generator would give a fixed point. -/
theorem not_nonempty_cocone_incl : ¬ Nonempty (Limits.Cocone InvolShape.incl) := by
  rintro ⟨c⟩
  let t : InvolShape.of 1 ⟶ InvolShape.of 1 := fun i => (i, true)
  exact c.pt.flip_ne ((c.ι.app (InvolShape.of 1)).1 ((0 : Fin 1), false))
    (((c.ι.app (InvolShape.of 1)).2 ((0 : Fin 1), false)).symm.trans
      (congrFun (congrArg Subtype.val (c.w t)) ((0 : Fin 1), false)))

/-- The involutions without fixed point do not have the colimits of this small sifted shape. -/
theorem not_hasColimitsOfShape_nerve_freeInvol :
    ¬ InfinityCat.HasColimitsOfShape (nerve InvolShape) (nerve FreeInvol) := fun h => by
  have := hasColimitsOfShape_nerve_nerve_iff.1 h
  exact not_nonempty_cocone_incl ⟨Limits.colimit.cocone InvolShape.incl⟩

/-- The involutions without fixed point have the colimits of the nerve of every small filtered
category. -/
theorem hasColimitsOfShape_nerve_freeInvol (J : Type 1) [Category.{0} J] [Small.{0} J]
    [IsFiltered J] : InfinityCat.HasColimitsOfShape (nerve J) (nerve FreeInvol) :=
  hasColimitsOfShape_nerve_nerve_iff.2 FreeInvol.hasColimitsOfShape_of_isFiltered

end FoundationalLemmas.GoodTypes
