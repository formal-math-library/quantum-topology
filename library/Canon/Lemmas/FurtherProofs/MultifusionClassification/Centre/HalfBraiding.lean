import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.DualPair

/-!
# The half-braiding of the universal families

The universal natural families for an endomorphism `b` of a unit are carried to each other by
2-morphisms `J i ⊗ y ⟶ y ⊗ J j`, which are natural in `y` and compatible with the tensor product.

## Main results

* `halfBraiding`: the half-braiding of the universal families.
* `halfBraiding_natural`, `halfBraiding_tensor`: it is natural, and compatible with the tensor
  product.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}
  {b : D.EndUnit l}

/-- The member of a natural family at the object `y ⊗ x`. -/
def shift (y : D.hom i j) {s : D.EndUnit i} (v : families b s) (x : D.hom j l) :
    ((D.right x).map y y).obj ((D.actRight y).obj s) ⟶ (D.actLeft (D.tensor y x)).obj b :=
  castCell (v.1 (D.tensor y x)) (by simp) (by simp [D.unit_tensor])

@[simp]
theorem cell_shift (y : D.hom i j) {s : D.EndUnit i} (v : families b s) (x : D.hom j l) :
    cell (shift y v x) = cell (v.1 (D.tensor y x)) :=
  cell_castCell _ _ _

/-- A natural family at the objects `y ⊗ x`. -/
def shiftFamily (y : D.hom i j) {s : D.EndUnit i} (v : families b s) :
    families b ((D.actRight y).obj s) :=
  ⟨shift y v, fun x x' f => by
    have h := congrArg cell (v.2 _ _ (((D.left y).map x x').obj f))
    apply eq_of_cell
    simpa [cross_middle, D.unit_tensor] using h⟩

/-- The universal family at `y ⊗ J`. -/
abbrev leftFamily (y : D.hom i j) {J : D.EndUnit j} (u : families b J) :
    families b ((D.actLeft y).obj J) :=
  tensorFamily y u (arr_actLeft D y J)

/-- The exchange of `J` with a 1-morphism, followed by the family. -/
theorem swapLeft_comp_leftFamily {y z : D.hom i j} (g : y ⟶ z) {J : D.EndUnit j} (u : families b J)
    {p : y ⟶ y} (θ : p ⟶ (D.actLeft y).obj J) (x : D.hom j l) :
    ((D.right x).map y z).map (θ ▷ g ≫ (D.swapLeft J g).hom) ≫ eqToHom ((D.right x).map_comp _ _) ≫
      _ ◁ (leftFamily z u).1 x = eqToHom ((D.right x).map_comp _ _) ≫
        (((D.right x).map y y).map θ ≫ (leftFamily y u).1 x) ▷ _ ≫
          (D.swapLeft b (((D.right x).map y z).obj g)).hom := by
  have hn := D.interchange_natural_right g (u.1 x)
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  have hn' := congrArg cell hn
  simp [D.unit_tensor] at hn'
  apply eq_of_cell
  simp [LinearTwoFun.map_whiskerRight, hn', crossInv_middle]

/-- The exchange of `s` with a 1-morphism, followed by a family. -/
theorem swapRight_comp_shift {y z : D.hom i j} (g : y ⟶ z) {s : D.EndUnit i} (v : families b s)
    (x : D.hom j l) :
    ((D.right x).map y z).map (D.swapRight s g).hom ≫ eqToHom ((D.right x).map_comp _ _) ≫
      _ ◁ shift z v x = eqToHom ((D.right x).map_comp _ _) ≫
        shift y v x ▷ _ ≫ (D.swapLeft b (((D.right x).map y z).obj g)).hom := by
  have h := congrArg cell (v.2 _ _ (((D.right x).map y z).obj g))
  simp at h
  apply eq_of_cell
  simp [h]

section

variable {J : ∀ j, D.EndUnit j} {u : ∀ j, families b (J j)} (hu : ∀ j, IsUniversal (u j))
  (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k) (hd : D.HasDuals)

include hD hd in
/-- The universal family at `y ⊗ J` is universal. -/
theorem IsUniversal.leftFamily (y : D.hom i j) {J : D.EndUnit j} {u : families b J}
    (hu : IsUniversal u) : IsUniversal (leftFamily y u) :=
  hu.tensorFamily (hd y).1 (hD j j)

/-- The half-braiding of the universal families. -/
noncomputable def halfBraiding (y : D.hom i j) :
    (D.actRight y).obj (J i) ⟶ (D.actLeft y).obj (J j) :=
  (((hu j).leftFamily hD hd y _).2 (shiftFamily y (u i))).choose

/-- The half-braiding carries one universal family to the other. -/
theorem halfBraiding_comp (y : D.hom i j) (x : D.hom j l) :
    ((D.right x).map y y).map (halfBraiding hu hD hd y) ≫ (leftFamily y (u j)).1 x =
      shift y (u i) x :=
  congrFun (congrArg Subtype.val
    (((hu j).leftFamily hD hd y _).2 (shiftFamily y (u i))).choose_spec) x

/-- The half-braiding is natural. -/
theorem halfBraiding_natural {y z : D.hom i j} (g : y ⟶ z) :
    halfBraiding hu hD hd y ▷ g ≫ (D.swapLeft (J j) g).hom =
      (D.swapRight (J i) g).hom ≫ g ◁ halfBraiding hu hD hd z := by
  obtain ⟨g', ⟨adj⟩⟩ := ((hD i j).hasAdjoints g).1
  refine ((hu j).leftFamily hD hd z).eq_of_comp adj fun x => ?_
  rw [swapLeft_comp_leftFamily, halfBraiding_comp, ← swapRight_comp_shift,
    ← halfBraiding_comp hu hD hd]
  apply eq_of_cell
  simp [LinearTwoFun.map_whiskerLeft]

/-- The half-braiding is compatible with the tensor product. -/
theorem halfBraiding_tensor (y : D.hom i j) (z : D.hom j m) :
    halfBraiding hu hD hd (D.tensor y z) = eqToHom (D.actRight_tensor y z _) ≫
      ((D.right z).map y y).map (halfBraiding hu hD hd y) ≫ eqToHom (D.act_middle y z _) ≫
      ((D.left y).map z z).map (halfBraiding hu hD hd z) ≫
        eqToHom (D.actLeft_tensor y z _).symm := by
  refine ((hu m).leftFamily hD hd (D.tensor y z) _).1 (Subtype.ext (funext fun x => ?_))
  refine (halfBraiding_comp hu hD hd (D.tensor y z) x).trans ?_
  have hy := congrArg cell (halfBraiding_comp hu hD hd y (D.tensor z x))
  have hz := congrArg (fun t => cell (((D.left y).map _ _).map t)) (halfBraiding_comp hu hD hd z x)
  apply eq_of_cell
  simp [leftCell_rightCell] at hy hz
  refine ((cell_shift _ _ _).trans
    (congrArg (fun t => cell ((u i).1 t)) (D.tensor_assoc y z x))).trans ?_
  simp [precompFamilies, hz, hy, eqToHom_map]

end

end FurtherProofs.MultifusionClassification
