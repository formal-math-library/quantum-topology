import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.GrayCells
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.WordEnds
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors

/-!
# The Gray monoid of words

Let `H` be a linear monoidal homomorphism from a linear Gray monoid `X` to another, `Y`.  The words
in the objects of `X` are the objects of a linear Gray monoid, whose 1-morphisms are the squares
between the ends of words.  Its 2-morphisms are the pairs of 2-morphisms of `Y` and `X` that lie
over each other, so their laws are those of `Y` and `X`.

## Main definitions

* `CategoryTheory.Bicategory.Ends.words H`: the linear 2-category of words.
* `CategoryTheory.Bicategory.Ends.wordBox H`: its products of 1- and 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Pseudofunctor MonoidalHomomorphismData
open FurtherProofs.GrayCategories
open scoped CategoryTheory.Prod

namespace FurtherProofs.GrayCategories

/-- 2-morphisms that agree up to equalities of their ends agree with their ends. -/
theorem cell_of_sameCell {B : Type*} [Bicategory B] {a b : B} {f g f' g' : a ⟶ b} {η : f ⟶ g}
    {θ : f' ⟶ g'} (h : SameCell η θ) : cell η = cell θ := by
  obtain ⟨hf, hg, rfl⟩ := h
  rw [cell_eqToHom_comp, cell_comp_eqToHom]

/-- The comparison of the tensor product of a linear Gray category with composition. -/
theorem cell_tensorator {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι)
    {x x' x'' y y' y'' : D.hom i i} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y'') :
    cell (tensorator (D.monoidalBicategory i).tensor f f' g g').hom =
      cell (boxComp D f g f' g').hom := by
  refine (cell_inv (e' := whiskerLeftIso (((D.right y).map x x').obj f)
      (whiskerRightIso (D.interchange f' g) (((D.left x'').map y' y'').obj g')))
    (cell_of_sameCell (D.sameCell_mapComp i (f ×ₘ g) (f' ×ₘ g')))).trans ?_
  rw [cell_boxComp, whiskerLeftIso_inv, whiskerRightIso_inv, cell_whiskerLeft, cell_whiskerRight]

/-- Whiskering with identities on both sides changes nothing. -/
theorem cell_whisker_of_id {B : Type*} [Bicategory B] [Strict B] {a b c d : B} {p : a ⟶ b}
    {q : c ⟶ d} (hp : MultifusionClassification.arr p = MultifusionClassification.idArr a)
    (hq : MultifusionClassification.arr q = MultifusionClassification.idArr c) {f g : b ⟶ c}
    (θ : f ⟶ g) : cell (p ◁ θ ▷ q) = cell θ := by
  change MultifusionClassification.arr p = MultifusionClassification.arr (𝟙 a) at hp
  change MultifusionClassification.arr q = MultifusionClassification.arr (𝟙 c) at hq
  cases hp
  cases hq
  rw [cell_whiskerLeft, cell_whiskerRight, horiz_arr_id, arr_id_horiz]

section

variable {k : Type w} [Field k] {P Q : LinearTwoCat.{w, u} k} {F : P → Q} (Φ : LinearTwoFun P Q F)
  {x y z : P}

/-- A strict 2-functor preserves whiskering on the left. -/
theorem cell_map_whiskerLeft (f : x ⟶ y) {g g' : y ⟶ z} (θ : g ⟶ g') :
    cell ((Φ.map x z).map (f ◁ θ)) = arr ((Φ.map x y).obj f) * cell ((Φ.map y z).map θ) := by
  rw [Φ.map_whiskerLeft, cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft]

/-- A strict 2-functor preserves whiskering on the right. -/
theorem cell_map_whiskerRight {f f' : x ⟶ y} (θ : f ⟶ f') (g : y ⟶ z) :
    cell ((Φ.map x z).map (θ ▷ g)) = cell ((Φ.map x y).map θ) * arr ((Φ.map y z).obj g) := by
  rw [Φ.map_whiskerRight, cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight]

end

section

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}
  {x x' : D.hom i j} {y y' : D.hom j l} {a b : D.hom i l} (p : a ⟶ D.tensor x y)
  (q : D.tensor x' y' ⟶ b) {f f' f'' : x ⟶ x'} {g g' g'' : y ⟶ y'}

/-- The product of two 2-morphisms between 1-morphisms. -/
def whiskerBox (α : f ⟶ f') (β : g ⟶ g') : p ≫ box D f g ≫ q ⟶ p ≫ box D f' g' ≫ q :=
  p ◁ boxMap D α β ▷ q

/-- Products of identities are identities. -/
theorem whiskerBox_id : whiskerBox D p q (𝟙 f) (𝟙 g) = 𝟙 _ :=
  (congrArg (p ◁ · ▷ q) ((toBox D).map_id f g)).trans
    ((congrArg (p ◁ ·) (id_whiskerRight _ _)).trans (whiskerLeft_id _ _))

/-- Products respect composition of 2-morphisms. -/
theorem whiskerBox_comp (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') (β' : g' ⟶ g'') :
    whiskerBox D p q (α ≫ α') (β ≫ β') = whiskerBox D p q α β ≫ whiskerBox D p q α' β' :=
  (congrArg (p ◁ · ▷ q) ((toBox D).map_comp α α' β β')).trans
    ((congrArg (p ◁ ·) (comp_whiskerRight _ _ _)).trans (whiskerLeft_comp _ _ _))

/-- Products are additive on the left. -/
theorem whiskerBox_add_left (α α' : f ⟶ f') (β : g ⟶ g') :
    whiskerBox D p q (α + α') β = whiskerBox D p q α β + whiskerBox D p q α' β := by
  rw [whiskerBox, boxMap_add_left, LocallyLinear.add_whiskerRight (k := k),
    LocallyLinear.whiskerLeft_add (k := k)]
  rfl

/-- Products are additive on the right. -/
theorem whiskerBox_add_right (α : f ⟶ f') (β β' : g ⟶ g') :
    whiskerBox D p q α (β + β') = whiskerBox D p q α β + whiskerBox D p q α β' := by
  rw [whiskerBox, boxMap_add_right, LocallyLinear.add_whiskerRight (k := k),
    LocallyLinear.whiskerLeft_add (k := k)]
  rfl

/-- Products are homogeneous on the left. -/
theorem whiskerBox_smul_left (c : k) (α : f ⟶ f') (β : g ⟶ g') :
    whiskerBox D p q (c • α) β = c • whiskerBox D p q α β := by
  rw [whiskerBox, boxMap_smul_left, LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul]
  rfl

/-- Products are homogeneous on the right. -/
theorem whiskerBox_smul_right (c : k) (α : f ⟶ f') (β : g ⟶ g') :
    whiskerBox D p q α (c • β) = c • whiskerBox D p q α β := by
  rw [whiskerBox, boxMap_smul_right, LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul]
  rfl

end

/-- The comparison depends on the 1-morphisms up to equalities of their ends. -/
theorem GrayBox.comp_cells {k : Type w} [Field k] {ι : Type} (D : GrayBox.{w, u} k ι) {i j l : ι}
    {x x' x'' x₁ x₁' x₁'' : D.hom i j} {y y' y'' y₁ y₁' y₁'' : D.hom j l} {f : x ⟶ x'}
    {f' : x' ⟶ x''} {g : y ⟶ y'} {g' : y' ⟶ y''} {f₁ : x₁ ⟶ x₁'} {f₁' : x₁' ⟶ x₁''} {g₁ : y₁ ⟶ y₁'}
    {g₁' : y₁' ⟶ y₁''} (hf : arr f = arr f₁) (hg : arr g = arr g₁) (hf' : arr f' = arr f₁')
    (hg' : arr g' = arr g₁') : cell (D.comp f g f' g').hom = cell (D.comp f₁ g₁ f₁' g₁').hom := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain ⟨rfl, rfl, hg, -⟩ := cell_eq_iff.1 hg
  obtain ⟨-, rfl, hf', -⟩ := cell_eq_iff.1 hf'
  obtain ⟨-, rfl, hg', -⟩ := cell_eq_iff.1 hg'
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hf', eq_of_heq hg']

end FurtherProofs.GrayCategories

namespace CategoryTheory.Bicategory.Ends

variable {k : Type w} [Field k] {ι ι' : Type} {X : LinearGrayCat.{w, u} k ι}
  {Y : LinearGrayCat.{w, u} k ι'} {i : ι} {j : ι'}
  (H : MonoidalHomomorphism (X.monoidalBicategory i) (Y.monoidalBicategory j))
  [H.toMonoidalHomomorphismData.toPseudofunctor.IsLinear k]

/-- The linear 2-category of words and squares between their ends. -/
noncomputable def words : LinearTwoCat.{w, u} k := OverEnd.twoCat (wordEnd H)

variable {H}

/-- One word after the other. -/
def append (v w : words H) : words H := FreeMonoidalCategory.Word.append v w

variable {v v' v'' w w' w'' x x' x'' : words H}

/-- The tensor product of two squares between ends of words. -/
noncomputable def tensor (f : v ⟶ v') (g : w ⟶ w') : append v w ⟶ append v' w' := box f g

variable (v w) in
/-- The square from the end of a word to the tensor product of the ends of its parts. -/
noncomputable def split :
    OverEnd.Hom (wordEnd H (append v w)) (tensorObj (wordEnd H v) (wordEnd H w)) :=
  formalHom (FreeMonoidalCategory.Word.formalAppend v w).hom

variable (v w) in
/-- The square from the tensor product of the ends of the parts of a word to its end. -/
noncomputable def join :
    OverEnd.Hom (tensorObj (wordEnd H v) (wordEnd H w)) (wordEnd H (append v w)) :=
  formalHom (FreeMonoidalCategory.Word.formalAppend v w).inv

/-- The sides of the square that splits a word are identities. -/
theorem thin_split : OverEnd.thin _ (split v w) := thin_formalHom _

/-- The sides of the square that joins two words are identities. -/
theorem thin_join : OverEnd.thin _ (join v w) := thin_formalHom _

/-- The tensor product of 2-morphisms between squares of ends of words. -/
noncomputable def map₂ {f f' : v ⟶ v'} {g g' : w ⟶ w'} (α : f ⟶ f') (β : g ⟶ g') :
    tensor f g ⟶ tensor f' g' :=
  OverEnd.Hom.homMk (whiskerBox Y (split v w).fst (join v' w').fst α.1.1 β.1.1)
    (whiskerBox X (split v w).snd (join v' w').snd α.1.2 β.1.2)
    (((overCell_tensor α.2 β.2).whiskerRight _).whiskerLeft _)

/-- The comparison of a composite of tensor products with the tensor product of composites. -/
noncomputable def comp (f : v ⟶ v') (g : w ⟶ w') (f' : v' ⟶ v'') (g' : w' ⟶ w'') :
    tensor f g ≫ tensor f' g' ≅ tensor (f ≫ f') (g ≫ g') :=
  OverEnd.Hom.isoMk
    (eqToIso (congrArg OverEnd.Hom.fst (box_comp_box f f' g g')) ≪≫
      whiskerLeftIso (split v w).fst (whiskerRightIso
        (tensorator (Y.monoidalBicategory j).tensor f.fst f'.fst g.fst g'.fst) (join v'' w'').fst))
    (eqToIso (congrArg OverEnd.Hom.snd (box_comp_box f f' g g')) ≪≫
      whiskerLeftIso (split v w).snd (whiskerRightIso
        (tensorator (X.monoidalBicategory i).tensor f.snd f'.snd g.snd g'.snd) (join v'' w'').snd))
    ((OverEnd.overCell_of_eq (box_comp_box f f' g g')).comp
      (((overCell_tensorator f.iso f'.iso g.iso g'.iso).whiskerRight _).whiskerLeft _))

/-- The first member of a tensor product of 2-morphisms. -/
theorem cell_map₂_fst {f f' : v ⟶ v'} {g g' : w ⟶ w'} (α : f ⟶ f') (β : g ⟶ g') :
    cell (map₂ α β).1.1 = cell (boxMap Y α.1.1 β.1.1) :=
  cell_whisker_of_id thin_split.1 thin_join.1 _

/-- The second member of a tensor product of 2-morphisms. -/
theorem cell_map₂_snd {f f' : v ⟶ v'} {g g' : w ⟶ w'} (α : f ⟶ f') (β : g ⟶ g') :
    cell (map₂ α β).1.2 = cell (boxMap X α.1.2 β.1.2) :=
  cell_whisker_of_id thin_split.2 thin_join.2 _

/-- The first member of the comparison. -/
theorem cell_comp_fst (f : v ⟶ v') (g : w ⟶ w') (f' : v' ⟶ v'') (g' : w' ⟶ w'') :
    cell (comp f g f' g').hom.1.1 = cell (boxComp Y f.fst g.fst f'.fst g'.fst).hom :=
  (cell_eqToHom_comp (congrArg OverEnd.Hom.fst (box_comp_box f f' g g')) _).trans
    ((cell_whisker_of_id thin_split.1 thin_join.1 _).trans (cell_tensorator Y j _ _ _ _))

/-- The second member of the comparison. -/
theorem cell_comp_snd (f : v ⟶ v') (g : w ⟶ w') (f' : v' ⟶ v'') (g' : w' ⟶ w'') :
    cell (comp f g f' g').hom.1.2 = cell (boxComp X f.snd g.snd f'.snd g'.snd).hom :=
  (cell_eqToHom_comp (congrArg OverEnd.Hom.snd (box_comp_box f f' g g')) _).trans
    ((cell_whisker_of_id thin_split.2 thin_join.2 _).trans (cell_tensorator X i _ _ _ _))

/-- 2-morphisms are equal if their members are equal. -/
theorem ext_cells {f g : v ⟶ w} {α β : f ⟶ g} (h₁ : cell α.1.1 = cell β.1.1)
    (h₂ : cell α.1.2 = cell β.1.2) : α = β :=
  OverEnd.Hom.hom_ext (cell_injective h₁) (cell_injective h₂)

/-- 2-morphisms with equal ends are equal if their members are equal. -/
theorem cell_ext {f g f' g' : v ⟶ w} (hf : f = f') (hg : g = g') {α : f ⟶ g} {β : f' ⟶ g'}
    (h₁ : cell α.1.1 = cell β.1.1) (h₂ : cell α.1.2 = cell β.1.2) : cell α = cell β := by
  subst hf hg
  rw [ext_cells h₁ h₂]

/-- Tensor products of identities are identities. -/
theorem map₂_id (f : v ⟶ v') (g : w ⟶ w') : map₂ (𝟙 f) (𝟙 g) = 𝟙 (tensor f g) :=
  OverEnd.Hom.hom_ext (whiskerBox_id Y _ _) (whiskerBox_id X _ _)

/-! ### Laws that hold after a strict 2-functor that preserves tensor products -/

section Laws

variable {κ : Type} {D : GrayBox.{w, u} k κ} {o : κ} {F : words H → D.hom o o}
  {π : LinearTwoFun (words H) (D.hom o o) F}
  (hm : ∀ {v v' w w' : words H} {f f' : v ⟶ v'} {g g' : w ⟶ w'} (α : f ⟶ f') (β : g ⟶ g'),
    cell ((π.map _ _).map (map₂ α β)) = cell (D.map ((π.map _ _).map α) ((π.map _ _).map β)))
  (hc : ∀ {v v' v'' w w' w'' : words H} (f : v ⟶ v') (g : w ⟶ w') (f' : v' ⟶ v'')
    (g' : w' ⟶ w''), cell ((π.map _ _).map (comp f g f' g').hom) =
      cell (D.comp ((π.map _ _).obj f) ((π.map _ _).obj g) ((π.map _ _).obj f')
        ((π.map _ _).obj g')).hom)

include hm

/-- Tensor products are associative. -/
theorem map_assoc {f f' : v ⟶ v'} {g g' : w ⟶ w'} {h h' : x ⟶ x'} (α : f ⟶ f') (β : g ⟶ g')
    (γ : h ⟶ h') : cell ((π.map _ _).map (map₂ (map₂ α β) γ)) =
      cell ((π.map _ _).map (map₂ α (map₂ β γ))) := by
  rw [hm, hm, D.map_congr (hm α β) rfl, D.map_congr rfl (hm β γ), D.map_assoc]

/-- Tensor products of squares are preserved. -/
theorem arr_tensor (f : v ⟶ v') (g : w ⟶ w') :
    arr ((π.map _ _).obj (tensor f g)) = arr (D.box ((π.map _ _).obj f) ((π.map _ _).obj g)) := by
  have h := hm (𝟙 f) (𝟙 g)
  rwa [map₂_id, Functor.map_id, Functor.map_id, Functor.map_id, D.map_id] at h

include hc

/-- The comparison is natural. -/
theorem comp_natural {f₁ f₂ : v ⟶ v'} {g₁ g₂ : w ⟶ w'} {f₁' f₂' : v' ⟶ v''} {g₁' g₂' : w' ⟶ w''}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    cell ((π.map _ _).map ((map₂ α β ▷ tensor f₁' g₁' ≫ tensor f₂ g₂ ◁ map₂ α' β') ≫
        (comp f₂ g₂ f₂' g₂').hom)) =
      cell ((π.map _ _).map ((comp f₁ g₁ f₁' g₁').hom ≫
        map₂ (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β'))) := by
  rw [Functor.map_comp, cell_comp, cell_map_horiz, hm, hm, hc, Functor.map_comp, cell_comp, hm, hc,
    D.map_horiz, D.map_congr ((cell_horiz _ _).symm.trans (cell_map_horiz π α α').symm)
      ((cell_horiz _ _).symm.trans (cell_map_horiz π β β').symm)]

/-- The comparison is associative. -/
theorem comp_assoc (f : v ⟶ v') (g : w ⟶ w') (f' : v' ⟶ v'') (g' : w' ⟶ w'') {v₃ w₃ : words H}
    (f'' : v'' ⟶ v₃) (g'' : w'' ⟶ w₃) :
    cell ((π.map _ _).map ((comp f g f' g').hom ▷ tensor f'' g'' ≫
        (comp (f ≫ f') (g ≫ g') f'' g'').hom)) =
      cell ((π.map _ _).map (tensor f g ◁ (comp f' g' f'' g'').hom ≫
        (comp f g (f' ≫ f'') (g' ≫ g'')).hom)) := by
  rw [Functor.map_comp, cell_comp, cell_map_whiskerRight, hc, hc, arr_tensor hm, Functor.map_comp,
    cell_comp, cell_map_whiskerLeft, hc, hc, arr_tensor hm, π.map_comp, π.map_comp, π.map_comp,
    π.map_comp, D.comp_assoc]

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem comp_id_left (f : v ⟶ v') (g : w ⟶ w') (g' : w' ⟶ w'') :
    cell ((π.map _ _).map (comp f g (𝟙 v') g').hom) =
      arr ((π.map _ _).obj (tensor f (g ≫ g'))) := by
  rw [hc, arr_tensor hm, π.map_id, D.comp_id_left, π.map_comp]

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem comp_id_right (f : v ⟶ v') (f' : v' ⟶ v'') (g' : w ⟶ w') :
    cell ((π.map _ _).map (comp f (𝟙 w) f' g').hom) =
      arr ((π.map _ _).obj (tensor (f ≫ f') g')) := by
  rw [hc, arr_tensor hm, π.map_id, D.comp_id_right, π.map_comp]

/-- The comparison is compatible with products of three factors. -/
theorem comp_tensor (f : v ⟶ v') (g : w ⟶ w') (h : x ⟶ x') (f' : v' ⟶ v'') (g' : w' ⟶ w'')
    (h' : x' ⟶ x'') :
    cell ((π.map _ _).map ((comp (tensor f g) h (tensor f' g') h').hom ≫
        map₂ (comp f g f' g').hom (𝟙 (h ≫ h')))) =
      cell ((π.map _ _).map ((comp f (tensor g h) f' (tensor g' h')).hom ≫
        map₂ (𝟙 (f ≫ f')) (comp g h g' h').hom)) := by
  have e₁ := arr_tensor hm f g
  have e₂ := arr_tensor hm f' g'
  have e₃ := arr_tensor hm g h
  have e₄ := arr_tensor hm g' h'
  rw [Functor.map_comp, cell_comp, Functor.map_comp, cell_comp, hc, hc, hm, hm,
    D.comp_cells e₁ rfl e₂ rfl, D.comp_cells rfl e₃ rfl e₄, D.map_congr (hc f g f' g') rfl,
    D.map_congr rfl (hc g h g' h'), Functor.map_id, Functor.map_id, π.map_comp, π.map_comp]
  exact D.comp_tensor _ _ _ _ _ _

end Laws

variable (H) in
/-- The products of the Gray monoid of words. -/
noncomputable def wordBox : GrayBox.{w, u} k (Fin 1) where
  hom _ _ := words H
  unit _ := FreeMonoidalCategory.Word.nil
  tensor := append
  box := tensor
  map := map₂
  map_id _ _ := OverEnd.Hom.hom_ext (whiskerBox_id Y _ _) (whiskerBox_id X _ _)
  map_comp _ _ _ _ := OverEnd.Hom.hom_ext (whiskerBox_comp Y _ _ _ _ _ _)
    (whiskerBox_comp X _ _ _ _ _ _)
  map_add_left _ _ _ := OverEnd.Hom.hom_ext (whiskerBox_add_left Y _ _ _ _ _)
    (whiskerBox_add_left X _ _ _ _ _)
  map_add_right _ _ _ := OverEnd.Hom.hom_ext (whiskerBox_add_right Y _ _ _ _ _)
    (whiskerBox_add_right X _ _ _ _ _)
  map_smul_left _ _ _ := OverEnd.Hom.hom_ext (whiskerBox_smul_left Y _ _ _ _ _)
    (whiskerBox_smul_left X _ _ _ _ _)
  map_smul_right _ _ _ := OverEnd.Hom.hom_ext (whiskerBox_smul_right Y _ _ _ _ _)
    (whiskerBox_smul_right X _ _ _ _ _)
  box_id v w := box_id
  comp := comp
  comp_natural α β α' β' := ext_cells
    (comp_natural (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst cell_comp_fst α β α' β')
    (comp_natural (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd cell_comp_snd α β α' β')
  comp_assoc f g f' g' f'' g'' := by
    rw [← cell_whiskerRight, ← cell_comp, ← cell_whiskerLeft, ← cell_comp]
    exact cell_ext (Strict.assoc _ _ _)
      (congrArg₂ tensor (Strict.assoc _ _ _) (Strict.assoc _ _ _))
      (comp_assoc (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst cell_comp_fst f g f' g'
        f'' g'')
      (comp_assoc (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd cell_comp_snd f g f' g'
        f'' g'')
  comp_id_left f g g' :=
    cell_ext ((box_comp f (𝟙 _) g g' (.inl ⟨rfl, rfl⟩)).trans
      (congrArg (box · (g ≫ g')) (Category.comp_id f)))
      (congrArg (tensor · (g ≫ g')) (Strict.comp_id f))
      (comp_id_left (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst cell_comp_fst f g g')
      (comp_id_left (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd cell_comp_snd f g g')
  comp_id_right f f' g' :=
    cell_ext ((box_comp f f' (𝟙 _) g' (.inr ⟨rfl, rfl⟩)).trans
      (congrArg (box (f ≫ f') ·) (Category.id_comp g')))
      (congrArg (tensor (f ≫ f') ·) (Strict.id_comp g'))
      (comp_id_right (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst cell_comp_fst f f' g')
      (comp_id_right (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd cell_comp_snd f f' g')
  unit_map α := cell_ext (nil_box _) (nil_box _)
    ((cell_map₂_fst _ α).trans ((toBox Y).unit_map α.1.1))
    ((cell_map₂_snd _ α).trans ((toBox X).unit_map α.1.2))
  map_unit α := cell_ext (box_nil _) (box_nil _)
    ((cell_map₂_fst α _).trans ((toBox Y).map_unit α.1.1))
    ((cell_map₂_snd α _).trans ((toBox X).map_unit α.1.2))
  map_assoc α β γ := cell_ext (box_assoc _ _ _) (box_assoc _ _ _)
    (map_assoc (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst α β γ)
    (map_assoc (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd α β γ)
  comp_tensor f g h f' g' h' := by
    rw [← cell_comp, ← cell_comp]
    exact cell_ext (congrArg₂ (· ≫ ·) (box_assoc f g h) (box_assoc f' g' h')) (box_assoc _ _ _)
      (comp_tensor (D := toBox Y) (π := OverEnd.srcFun _) cell_map₂_fst cell_comp_fst f g h f' g'
        h')
      (comp_tensor (D := toBox X) (π := OverEnd.tgtFun _) cell_map₂_snd cell_comp_snd f g h f' g'
        h')

end CategoryTheory.Bicategory.Ends
