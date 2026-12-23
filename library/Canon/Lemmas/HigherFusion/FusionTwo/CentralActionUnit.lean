import Canon.HigherFusion.FusionTwo.Classification.CentralAction
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The central actions at a unit

The endomorphisms of the unit of an object are a braided category, with two embeddings into its
Drinfeld centre.  They are the two central actions on the endomorphisms of the unit.

## Main definitions

* `HigherFusion.LinearGrayCat.centralLeftUnitIso`: the left action at a unit is the embedding by the
  braiding.
* `HigherFusion.LinearGrayCat.centralRightUnitIso`: the right action at a unit is the embedding by
  the reversed braiding.
-/

universe w u

open CategoryTheory Bicategory TensorCat

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i : ι}

/-- A half-braiding that agrees with another one up to transport commutes with the transport. -/
private theorem eqToHom_comm {x : D.hom i i} {z z' f : x ⟶ x} (h : z' = z) {s : z' ≫ f ≅ f ≫ z'}
    {t : z ≫ f ≅ f ≫ z} (e : HEq s.hom t.hom) :
    eqToHom h ▷ f ≫ t.hom = s.hom ≫ f ◁ eqToHom h := by
  subst h
  simp [eq_of_heq e]

/-- A 2-morphism that agrees with another one up to transport commutes with the transports. -/
private theorem eqToHom_natural {x : D.hom i i} {z z' p p' : x ⟶ x} (h : z' = z) (h' : p' = p)
    {s : z' ⟶ p'} {t : z ⟶ p} (e : HEq s t) : s ≫ eqToHom h' = eqToHom h ≫ t := by
  subst h h'
  simp [eq_of_heq e]

theorem actLeft_unit_obj (z : D.EndUnit i) : (D.actLeft (D.unit i)).obj z = z :=
  eq_of_heq ((LinearTwoCat.castEnd_obj_heq _ _).trans
    (LinearTwoCat.heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) z))

theorem actRight_unit_obj (z : D.EndUnit i) : (D.actRight (D.unit i)).obj z = z :=
  eq_of_heq ((LinearTwoCat.castEnd_obj_heq _ _).trans
    (LinearTwoCat.heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) z))

/-- Equal functors to categories of 1-morphisms agree on morphisms, up to transport. -/
private theorem heq_functor_map {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A]
    {x y x' y' : B} {Q : A ⥤ (x ⟶ y)} {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : HEq Q Q') {a b : A} (f : a ⟶ b) : HEq (Q.map f) (Q'.map f) := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

/-- The left action at a unit is the embedding of the endomorphisms of the unit into their Drinfeld
centre by the braiding. -/
noncomputable def centralLeftUnitIso :
    D.centralLeft (D.unit i) ≅ DrinfeldCenter.ofBraided (D.EndUnit i) :=
  NatIso.ofComponents (fun z => DrinfeldCenter.isoMk (X := (D.centralLeft (D.unit i)).obj z)
    (Y := (DrinfeldCenter.ofBraided (D.EndUnit i)).obj z) (eqToIso (D.actLeft_unit_obj z))
    fun f => D.eqToHom_comm (D.actLeft_unit_obj z) (s := D.swapLeft z f)
      (t := BraidedCategory.braiding z f) ((LinearTwoCat.castSquare_hom_heq _ _ _ _).trans
        ((D.grayMonoid i).endUnitBraiding_inv f z).symm))
    fun {z z'} θ => DrinfeldCenter.hom_ext (D.eqToHom_natural (D.actLeft_unit_obj z)
      (D.actLeft_unit_obj z') ((LinearTwoCat.castEnd_map_heq _ _).trans
        (heq_functor_map (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) θ)))

/-- The right action at a unit is the embedding of the endomorphisms of the unit into their Drinfeld
centre by the reversed braiding. -/
noncomputable def centralRightUnitIso :
    D.centralRight (D.unit i) ≅ DrinfeldCenter.ofReverseBraided (D.EndUnit i) :=
  NatIso.ofComponents (fun z => DrinfeldCenter.isoMk (X := (D.centralRight (D.unit i)).obj z)
    (Y := (DrinfeldCenter.ofReverseBraided (D.EndUnit i)).obj z) (eqToIso (D.actRight_unit_obj z))
    fun f => D.eqToHom_comm (D.actRight_unit_obj z) (s := D.swapRight z f)
      (t := (BraidedCategory.braiding f z).symm) ((LinearTwoCat.castSquare_hom_heq _ _ _ _).trans
        ((D.grayMonoid i).endUnitBraiding_hom z f).symm))
    fun {z z'} θ => DrinfeldCenter.hom_ext (D.eqToHom_natural (D.actRight_unit_obj z)
      (D.actRight_unit_obj z') ((LinearTwoCat.castEnd_map_heq _ _).trans
        (heq_functor_map (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) θ)))

end HigherFusion.LinearGrayCat
