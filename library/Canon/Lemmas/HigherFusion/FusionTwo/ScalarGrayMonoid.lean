import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGray

/-!
# Linear Gray monoids of scalars

A monoid `M` of objects, a commutative monoid `A` of 1-endomorphisms and a bicharacter of `A` give
a linear Gray monoid: translations of `M` are the tensor products and the bicharacter is the
interchange.

## Main definitions

* `HigherFusion.ScalarTwoCat.twoCat K M A`: the linear 2-category of scalars on the objects `M`.
* `HigherFusion.ScalarTwoCat.gray K M A c`: the linear Gray monoid with interchange `c`.
-/

universe v

open CategoryTheory Bicategory

namespace HigherFusion.ScalarTwoCat

variable (K : Type v) [Field K] (M A : Type v) [Monoid M] [AddCommMonoid A]

/-- The 2-category of scalars on the objects `M`. -/
abbrev twoCat : LinearTwoCat.{v, v} K where Obj := ScalarTwoCat K M A

variable {K M A} in
/-- Translation of objects, the identity on elements of `A` and scalars. -/
def shift (t : M → M) :
    LinearTwoFun (twoCat K M A) (twoCat K M A) (fun x => ⟨t x.pt⟩) where
  map _ _ := translate (O' := M) (A' := A) t (AddMonoidHom.id A) (RingHom.id K)
  linear _ _ := ⟨{ map_add := rfl }, { map_smul := fun _ _ => rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
  (hr : ∀ a b b', c a (b + b') = c a b * c a b')

/-- The linear Gray monoid with objects `M` and interchange given by a bicharacter of `A`. -/
def gray : LinearGrayCat.{v, v} K (Fin 1) where
  hom _ _ := twoCat K M A
  unit _ := ⟨1⟩
  tensor a b := ⟨a.pt * b.pt⟩
  tensor_assoc a b c := congrArg ScalarTwoCat.mk (mul_assoc _ _ _)
  unit_tensor a := congrArg ScalarTwoCat.mk (one_mul _)
  tensor_unit a := congrArg ScalarTwoCat.mk (mul_one _)
  left a := shift (a.pt * ·)
  right b := shift (· * b.pt)
  left_unit _ _ := functor_heq (congrArg ScalarTwoCat.mk (one_mul _))
    (congrArg ScalarTwoCat.mk (one_mul _)) (fun _ => rfl) fun _ => rfl
  right_unit _ _ := functor_heq (congrArg ScalarTwoCat.mk (mul_one _))
    (congrArg ScalarTwoCat.mk (mul_one _)) (fun _ => rfl) fun _ => rfl
  left_tensor _ _ _ _ := functor_heq (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm)
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm) (fun _ => rfl) fun _ => rfl
  right_tensor _ _ _ _ := functor_heq (congrArg ScalarTwoCat.mk (mul_assoc _ _ _))
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _)) (fun _ => rfl) fun _ => rfl
  left_right _ _ _ _ := functor_heq (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm)
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm) (fun _ => rfl) fun _ => rfl
  interchange f g := isoOfUnit _ _ (c f.val g.val)
    (Arrow.ext (add_comm f.val g.val))
  interchange_natural_left {i j l a a' b b' f f'} η g := cell_ext (by
    by_cases e : f = f'
    · subst e; exact mul_comm _ _
    · change η.val * _ = _ * η.val
      rw [η.eq_zero e, zero_mul, mul_zero])
  interchange_natural_right {i j l a a' b b'} f {g g'} θ := cell_ext (by
    by_cases e : g = g'
    · subst e; exact mul_comm _ _
    · change θ.val * _ = _ * θ.val
      rw [θ.eq_zero e, zero_mul, mul_zero])
  interchange_comp_left f f' g := cell_ext (by
    erw [comp_val, comp_val, comp_val,
      comp_val, comp_val, comp_val,
      eqToHom_val, eqToHom_val, eqToHom_val,
      eqToHom_val]
    simp only [one_mul, mul_one]
    · exact (congrArg Units.val (hl _ _ _)).trans (mul_comm _ _)
    all_goals first
      | exact Bicategory.Strict.assoc _ _ _
      | exact (Bicategory.Strict.assoc _ _ _).symm)
  interchange_comp_right f g g' := cell_ext (by
    erw [comp_val, comp_val, comp_val,
      comp_val, comp_val, comp_val,
      eqToHom_val, eqToHom_val, eqToHom_val,
      eqToHom_val]
    simp only [one_mul, mul_one]
    · exact congrArg Units.val (hr _ _ _)
    all_goals first
      | exact Bicategory.Strict.assoc _ _ _
      | exact (Bicategory.Strict.assoc _ _ _).symm)
  left_interchange := @fun _ _ _ _ _ _ _ _ _ f g => cell_heq
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm)
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _).symm) rfl rfl rfl
  right_interchange := @fun _ _ _ _ _ _ _ _ _ f g => cell_heq
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _))
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _)) rfl rfl rfl
  middle_interchange := @fun _ _ _ _ _ _ _ _ _ f g => cell_heq
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _))
    (congrArg ScalarTwoCat.mk (mul_assoc _ _ _)) rfl rfl rfl

end HigherFusion.ScalarTwoCat
