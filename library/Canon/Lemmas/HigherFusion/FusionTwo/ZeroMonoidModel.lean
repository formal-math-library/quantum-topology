import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid

/-!
# Zero linear Gray monoids on a monoid of labels

A monoid `M` gives a linear Gray monoid with objects `M`, one 1-morphism from each object to
itself and zero as the only 2-morphism.  Monoid maps act on these, and forgetting all scalars maps
the lines over `M` onto it.

## Main definitions

* `HigherFusion.ZeroMonoidModel.zeroGray M`: the zero linear Gray monoid with objects `M`.
* `HigherFusion.ZeroMonoidModel.zeroMap t`: the strict functor of a monoid map `t`.
* `HigherFusion.ZeroMonoidModel.forgetScalars M`: the strict functor forgetting all scalars.
-/

open CategoryTheory Bicategory Limits

namespace HigherFusion.ZeroMonoidModel

attribute [local instance] LocallyDiscrete.preadditiveHom LocallyDiscrete.linearHom

variable (M : Type) [Monoid M]

/-- The zero linear 2-category with objects `M`. -/
abbrev zeroTwoCat : LinearTwoCat.{0, 0} ℚ where
  Obj := LocallyDiscrete (Discrete M)
  locallyLinear := LocallyDiscrete.locallyLinear ℚ

/-- The 2-cells between parallel 1-morphisms of the zero 2-category are unique. -/
theorem zero_hom₂_subsingleton {M : Type} [Monoid M] {a b : zeroTwoCat M} (p q : a ⟶ b) :
    Subsingleton (p ⟶ q) :=
  let a' : LocallyDiscrete (Discrete M) := a
  let b' : LocallyDiscrete (Discrete M) := b
  let p' : a' ⟶ b' := p
  ⟨(LocallyDiscrete.isZero_hom p').eq_of_src⟩

/-- A map of objects gives a 2-functor of zero 2-categories. -/
def zeroFun {M N : Type} [Monoid M] [Monoid N] (t : M → N) :
    LinearTwoFun (zeroTwoCat M) (zeroTwoCat N) (fun x => ⟨⟨t x.as.as⟩⟩) where
  map _ _ := Discrete.functor fun p => ⟨Discrete.eqToHom (congrArg t (Discrete.eq_of_hom p))⟩
  linear _ _ := ⟨{ map_add := (zero_hom₂_subsingleton _ _).elim _ _ },
    { map_smul := fun _ _ => (zero_hom₂_subsingleton _ _).elim _ _ }⟩
  map_id _ := Discrete.ext (Subsingleton.elim _ _)
  map_comp _ _ := Discrete.ext (Subsingleton.elim _ _)
  map_whiskerLeft _ _ _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  map_whiskerRight _ _ := (zero_hom₂_subsingleton _ _).elim _ _

/-- Functors into hom categories of the zero 2-category agree. -/
theorem zero_functor_heq {C : Type} [Category.{0} C] {a b a' b' : zeroTwoCat M} (ha : a = a')
    (hb : b = b') (P : C ⥤ (a ⟶ b)) (Q : C ⥤ (a' ⟶ b')) : HEq P Q := by
  subst ha; subst hb
  exact heq_of_eq (CategoryTheory.Functor.ext (fun _ => Discrete.ext (Subsingleton.elim _ _))
    fun _ _ _ => (zero_hom₂_subsingleton _ _).elim _ _)

/-- Its cells agree up to transport. -/
theorem zero_cell_heq {a b a' b' : zeroTwoCat M} (ha : a = a') (hb : b = b')
    {p q : a ⟶ b} {p' q' : a' ⟶ b'} (η : p ⟶ q) (θ : p' ⟶ q') : HEq η θ := by
  subst ha; subst hb
  obtain rfl : p = p' := Discrete.ext (Subsingleton.elim _ _)
  obtain rfl : q = q' := Discrete.ext (Subsingleton.elim _ _)
  exact heq_of_eq ((zero_hom₂_subsingleton p q).elim η θ)

omit [Monoid M] in
/-- Equal labels give equal objects. -/
theorem zero_mk_eq {a b : M} (h : a = b) : (⟨⟨a⟩⟩ : LocallyDiscrete (Discrete M)) = ⟨⟨b⟩⟩ :=
  congrArg (fun m : M => (⟨⟨m⟩⟩ : LocallyDiscrete (Discrete M))) h

/-- The zero linear Gray monoid with objects `M`. -/
def zeroGray : LinearGrayCat.{0, 0} ℚ (Fin 1) where
  hom _ _ := zeroTwoCat M
  unit _ := ⟨⟨1⟩⟩
  tensor a b := ⟨⟨a.as.as * b.as.as⟩⟩
  tensor_assoc _ _ _ := zero_mk_eq M (mul_assoc _ _ _)
  unit_tensor _ := zero_mk_eq M (one_mul _)
  tensor_unit _ := zero_mk_eq M (mul_one _)
  left a := zeroFun (a.as.as * ·)
  right b := zeroFun (· * b.as.as)
  left_unit _ _ := zero_functor_heq M (zero_mk_eq M (one_mul _)) (zero_mk_eq M (one_mul _)) _ _
  right_unit _ _ := zero_functor_heq M (zero_mk_eq M (mul_one _)) (zero_mk_eq M (mul_one _)) _ _
  left_tensor _ _ _ _ := zero_functor_heq M (zero_mk_eq M (mul_assoc _ _ _).symm)
    (zero_mk_eq M (mul_assoc _ _ _).symm) _ _
  right_tensor _ _ _ _ := zero_functor_heq M (zero_mk_eq M (mul_assoc _ _ _))
    (zero_mk_eq M (mul_assoc _ _ _)) _ _
  left_right _ _ _ _ := zero_functor_heq M (zero_mk_eq M (mul_assoc _ _ _).symm)
    (zero_mk_eq M (mul_assoc _ _ _).symm) _ _
  interchange _ _ := eqToIso (Discrete.ext (Subsingleton.elim _ _))
  interchange_natural_left _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  interchange_natural_right _ _ _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  interchange_comp_left _ _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  interchange_comp_right _ _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  left_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ =>
    zero_cell_heq M (zero_mk_eq M (mul_assoc _ _ _).symm) (zero_mk_eq M (mul_assoc _ _ _).symm) _ _
  right_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ =>
    zero_cell_heq M (zero_mk_eq M (mul_assoc _ _ _)) (zero_mk_eq M (mul_assoc _ _ _)) _ _
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ =>
    zero_cell_heq M (zero_mk_eq M (mul_assoc _ _ _)) (zero_mk_eq M (mul_assoc _ _ _)) _ _

/-- A monoid map gives a strict functor of zero Gray monoids. -/
def zeroMap {M N : Type} [Monoid M] [Monoid N] (t : M →* N) :
    LinearGrayCat.Functor (zeroGray M) (zeroGray N) where
  obj _ _ x := ⟨⟨t x.as.as⟩⟩
  fn _ _ := zeroFun t
  obj_unit _ := zero_mk_eq N t.map_one
  obj_tensor _ _ := zero_mk_eq N (t.map_mul _ _)
  fn_left _ _ _ := zero_functor_heq N (zero_mk_eq N (t.map_mul _ _))
    (zero_mk_eq N (t.map_mul _ _)) _ _
  fn_right _ _ _ := zero_functor_heq N (zero_mk_eq N (t.map_mul _ _))
    (zero_mk_eq N (t.map_mul _ _)) _ _
  fn_interchange _ _ := zero_cell_heq N (zero_mk_eq N (t.map_mul _ _))
    (zero_mk_eq N (t.map_mul _ _)) _ _

/-- Forgetting all scalars, as a 2-functor from lines to zero objects over the same labels. -/
def forgetFun : LinearTwoFun (ScalarTwoCat.twoCat ℚ M PUnit.{1}) (zeroTwoCat M)
    (fun x => ⟨⟨x.pt⟩⟩) where
  map _ _ :=
    { obj := fun f => ⟨Discrete.eqToHom (congrArg ScalarTwoCat.pt f.eq)⟩
      map := fun _ => eqToHom (Discrete.ext (Subsingleton.elim _ _))
      map_id := fun _ => (zero_hom₂_subsingleton _ _).elim _ _
      map_comp := fun _ _ => (zero_hom₂_subsingleton _ _).elim _ _ }
  linear _ _ := ⟨{ map_add := (zero_hom₂_subsingleton _ _).elim _ _ },
    { map_smul := fun _ _ => (zero_hom₂_subsingleton _ _).elim _ _ }⟩
  map_id _ := Discrete.ext (Subsingleton.elim _ _)
  map_comp _ _ := Discrete.ext (Subsingleton.elim _ _)
  map_whiskerLeft _ _ _ _ := (zero_hom₂_subsingleton _ _).elim _ _
  map_whiskerRight _ _ := (zero_hom₂_subsingleton _ _).elim _ _

/-- Forgetting all scalars: the strict functor from lines to zero objects over the same labels. -/
noncomputable def forgetScalars :
    LinearGrayCat.Functor (ScalarTwoCat.gray ℚ M PUnit.{1} (fun _ _ => 1)
      (fun _ _ _ => (mul_one 1).symm) fun _ _ _ => (mul_one 1).symm) (zeroGray M) where
  obj _ _ x := ⟨⟨x.pt⟩⟩
  fn _ _ := forgetFun M
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := zero_functor_heq M rfl rfl _ _
  fn_right _ _ _ := zero_functor_heq M rfl rfl _ _
  fn_interchange _ _ := zero_cell_heq M rfl rfl _ _

end HigherFusion.ZeroMonoidModel
