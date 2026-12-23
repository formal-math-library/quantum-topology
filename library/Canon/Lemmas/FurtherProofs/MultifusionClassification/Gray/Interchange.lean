/-
The laws of the interchange of a linear Gray category, without casts.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells

/-!
# The laws of a linear Gray category in cells

The laws of a linear Gray category are equalities of functors and of 2-morphisms whose ends agree
only up to equalities.  Here they are given as equalities of cells, without casts.

* `FurtherProofs.GrayCategories.cell_map_horiz`: strict 2-functors preserve horizontal products.
* `FurtherProofs.GrayCategories.cell_inv_natural`: the interchange is natural.
* `FurtherProofs.GrayCategories.cell_inv_comp_left`,
  `FurtherProofs.GrayCategories.cell_inv_comp_right`: it respects composition.
* `FurtherProofs.GrayCategories.cell_left_interchange`,
  `FurtherProofs.GrayCategories.cell_middle_interchange`,
  `FurtherProofs.GrayCategories.cell_right_interchange`: it respects the tensor product.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- A strict 2-functor preserves horizontal composites. -/
theorem cell_map_horiz {P Q : LinearTwoCat.{w, u} k} {F : P → Q} (Φ : LinearTwoFun P Q F)
    {x y z : P} {f f' : x ⟶ y} {g g' : y ⟶ z} (θ : f ⟶ f') (κ : g ⟶ g') :
    cell ((Φ.map x z).map (θ ▷ g ≫ f' ◁ κ)) =
      cell ((Φ.map x y).map θ) * cell ((Φ.map y z).map κ) := by
  rw [Functor.map_comp, Φ.map_whiskerLeft, Φ.map_whiskerRight, cell_horiz]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cell_eqToHom_comp, ← Category.assoc, cell_comp_eqToHom]

/-- A strict 2-functor takes equal cells to equal cells. -/
theorem cell_map_congr {P Q : LinearTwoCat.{w, u} k} {F : P → Q} (Φ : LinearTwoFun P Q F)
    {x y x' y' : P} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (h : cell θ = cell θ') : cell ((Φ.map x y).map θ) = cell ((Φ.map x' y').map θ') := by
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rw [eq_of_heq h₃]

/-- A strict 2-functor preserves horizontal products of three cells. -/
theorem cell_map_triple {P Q : LinearTwoCat.{w, u} k} {F : P → Q} (Φ : LinearTwoFun P Q F)
    {x y z t : P} {f g : x ⟶ t} {p p' : x ⟶ y} {q q' : y ⟶ z} {r r' : z ⟶ t} {θ : f ⟶ g}
    {α : p ⟶ p'} {β : q ⟶ q'} {γ : r ⟶ r'} (h : cell θ = cell α * (cell β * cell γ)) :
    cell ((Φ.map x t).map θ) =
      cell ((Φ.map x y).map α) * (cell ((Φ.map y z).map β) * cell ((Φ.map z t).map γ)) := by
  rw [cell_horiz β γ, cell_horiz] at h
  rw [cell_map_congr Φ h, cell_map_horiz, cell_map_horiz]

/-- Products with an object on the right preserve composites. -/
theorem arr_right_comp {x x' x'' : D.hom i j} (f : x ⟶ x') (f' : x' ⟶ x'') (b : D.hom j l) :
    arr (((D.right b).map x x'').obj (f ≫ f')) =
      arr (((D.right b).map x x').obj f) * arr (((D.right b).map x' x'').obj f') := by
  rw [(D.right b).map_comp, arr_comp]

/-- Products with an object on the left preserve composites. -/
theorem arr_left_comp (a : D.hom i j) {y y' y'' : D.hom j l} (g : y ⟶ y') (g' : y' ⟶ y'') :
    arr (((D.left a).map y y'').obj (g ≫ g')) =
      arr (((D.left a).map y y').obj g) * arr (((D.left a).map y' y'').obj g') := by
  rw [(D.left a).map_comp, arr_comp]

/-- The interchange respects composition on the left. -/
theorem cell_interchange_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') :
    cell (D.interchange (f ≫ f') g).hom =
      (arr (((D.right b).map a a').obj f) * cell (D.interchange f' g).hom) ++
        (cell (D.interchange f g).hom * arr (((D.right b').map a' a'').obj f')) := by
  rw [D.interchange_comp_left]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      eqToHom_trans]
  simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom,
      cell_whiskerLeft, cell_whiskerRight]

/-- The interchange respects composition on the right. -/
theorem cell_interchange_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    cell (D.interchange f (g ≫ g')).hom =
      (cell (D.interchange f g).hom * arr (((D.left a').map b' b'').obj g')) ++
        (arr (((D.left a).map b b').obj g) * cell (D.interchange f g').hom) := by
  rw [D.interchange_comp_right]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      eqToHom_trans]
  simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom,
      cell_whiskerLeft, cell_whiskerRight]

/-- Products with an object preserve identities. -/
theorem arr_left_id (a : D.hom i j) (b : D.hom j l) :
    arr (((D.left a).map b b).obj (𝟙 b)) = arr (𝟙 (D.tensor a b)) := by
  rw [(D.left a).map_id]

/-- Products with an object preserve identities. -/
theorem arr_right_id (a : D.hom i j) (b : D.hom j l) :
    arr (((D.right b).map a a).obj (𝟙 a)) = arr (𝟙 (D.tensor a b)) := by
  rw [(D.right b).map_id]

/-- The interchange with an identity on the left is trivial. -/
theorem cell_interchange_id_left (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    cell (D.interchange (𝟙 a) g).hom = arr (((D.left a).map b b').obj g) := by
  have h := cell_interchange_comp_left D (𝟙 a) (𝟙 a) g
  rw [arr_right_id, arr_right_id, arr_id_horiz, horiz_arr_id, Strict.id_comp] at h
  rw [cell_eq_arr_of_idem _ h, arr_comp, arr_right_id, arr_id_horiz]

/-- The interchange with an identity on the right is trivial. -/
theorem cell_interchange_id_right {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    cell (D.interchange f (𝟙 b)).hom = arr (((D.right b).map a a').obj f) := by
  have h := cell_interchange_comp_right D f (𝟙 b) (𝟙 b)
  rw [arr_left_id, arr_left_id, arr_id_horiz, horiz_arr_id, Strict.id_comp] at h
  rw [cell_eq_arr_of_idem _ h, arr_comp, arr_left_id, horiz_arr_id]

/-- The inverse interchange with an identity on the left is trivial. -/
theorem cell_inv_id_left (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    cell (D.interchange (𝟙 a) g).inv = arr (((D.left a).map b b').obj g) :=
  cell_inv (e' := Iso.refl _) (cell_interchange_id_left D a g)

/-- The inverse interchange with an identity on the right is trivial. -/
theorem cell_inv_id_right {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    cell (D.interchange f (𝟙 b)).inv = arr (((D.right b).map a a').obj f) :=
  cell_inv (e' := Iso.refl _) (cell_interchange_id_right D f b)

/-- The inverse interchange respects composition on the left. -/
theorem cell_inv_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') :
    cell (D.interchange (f ≫ f') g).inv =
      (cell (D.interchange f g).inv * arr (((D.right b').map a' a'').obj f')) ++
        (arr (((D.right b).map a a').obj f) * cell (D.interchange f' g).inv) := by
  have h := cell_inv (e := D.interchange (f ≫ f') g)
    (e' := whiskerLeftIso (((D.right b).map a a').obj f) (D.interchange f' g) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (D.interchange f g) (((D.right b').map a' a'').obj f'))
    (by
      rw [cell_interchange_comp_left]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Strict.associator_eqToIso, eqToIso.inv, ↓cell_comp_eqToHom_comp, cell_whiskerLeft,
        cell_whiskerRight])
  rw [h]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]
  simp only [Strict.associator_eqToIso, eqToIso.hom, ↓cell_comp_eqToHom_comp, cell_whiskerLeft,
    cell_whiskerRight]

/-- The inverse interchange respects composition on the right. -/
theorem cell_inv_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    cell (D.interchange f (g ≫ g')).inv =
      (arr (((D.left a).map b b').obj g) * cell (D.interchange f g').inv) ++
        (cell (D.interchange f g).inv * arr (((D.left a').map b' b'').obj g')) := by
  have h := cell_inv (e := D.interchange f (g ≫ g'))
    (e' := whiskerRightIso (D.interchange f g) (((D.left a').map b' b'').obj g') ≪≫
      (α_ _ _ _) ≪≫
      whiskerLeftIso (((D.left a).map b b').obj g) (D.interchange f g'))
    (by
      rw [cell_interchange_comp_right]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Strict.associator_eqToIso, eqToIso.hom, ↓cell_comp_eqToHom_comp, cell_whiskerLeft,
        cell_whiskerRight])
  rw [h]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  simp only [Strict.associator_eqToIso, eqToIso.inv, ↓cell_comp_eqToHom_comp, cell_whiskerLeft,
    cell_whiskerRight]

/-- The inverse interchange is natural. -/
theorem cell_inv_natural {a a' : D.hom i j} {b b' : D.hom j l} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (cell (((D.left a).map b b').map θ) * cell (((D.right b').map a a').map η)) ++
        cell (D.interchange f' g').inv =
      cell (D.interchange f g).inv ++
        (cell (((D.right b).map a a').map η) * cell (((D.left a').map b b').map θ)) := by
  rw [cell_horiz, cell_horiz, ← cell_comp, ← cell_comp]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, ← Category.assoc,
    ← D.interchange_natural_right, Category.assoc, ← D.interchange_natural_left,
    ← Category.assoc, whisker_exchange]

/-- Products on the left are associative. -/
theorem cell_left_tensor (a : D.hom i j) (b : D.hom j l) {x y : D.hom l m} {f g : x ⟶ y}
    (θ : f ⟶ g) : cell (((D.left a).map _ _).map (((D.left b).map x y).map θ)) =
      cell (((D.left (D.tensor a b)).map x y).map θ) :=
  cell_functor (D.tensor_assoc a b x).symm (D.tensor_assoc a b y).symm (D.left_tensor a b x y) θ

/-- Products on the right are associative. -/
theorem cell_right_tensor (a : D.hom j l) (b : D.hom l m) {x y : D.hom i j} {f g : x ⟶ y}
    (θ : f ⟶ g) : cell (((D.right b).map _ _).map (((D.right a).map x y).map θ)) =
      cell (((D.right (D.tensor a b)).map x y).map θ) :=
  cell_functor (D.tensor_assoc x a b) (D.tensor_assoc y a b) (D.right_tensor a b x y) θ

/-- Products on the left commute with products on the right. -/
theorem cell_left_right (a : D.hom i j) (b : D.hom l m) {x y : D.hom j l} {f g : x ⟶ y}
    (θ : f ⟶ g) : cell (((D.left a).map _ _).map (((D.right b).map x y).map θ)) =
      cell (((D.right b).map _ _).map (((D.left a).map x y).map θ)) :=
  cell_functor (D.tensor_assoc a x b).symm (D.tensor_assoc a y b).symm (D.left_right a b x y) θ

/-- Products on the left are associative. -/
theorem arr_left_tensor (a : D.hom i j) (b : D.hom j l) {x y : D.hom l m} (f : x ⟶ y) :
    arr (((D.left a).map _ _).obj (((D.left b).map x y).obj f)) =
      arr (((D.left (D.tensor a b)).map x y).obj f) := by
  simpa only [CategoryTheory.Functor.map_id] using cell_left_tensor D a b (𝟙 f)

/-- Products on the right are associative. -/
theorem arr_right_tensor (a : D.hom j l) (b : D.hom l m) {x y : D.hom i j} (f : x ⟶ y) :
    arr (((D.right b).map _ _).obj (((D.right a).map x y).obj f)) =
      arr (((D.right (D.tensor a b)).map x y).obj f) := by
  simpa only [CategoryTheory.Functor.map_id] using cell_right_tensor D a b (𝟙 f)

/-- Products on the left commute with products on the right. -/
theorem arr_left_right (a : D.hom i j) (b : D.hom l m) {x y : D.hom j l} (f : x ⟶ y) :
    arr (((D.left a).map _ _).obj (((D.right b).map x y).obj f)) =
      arr (((D.right b).map _ _).obj (((D.left a).map x y).obj f)) := by
  simpa only [CategoryTheory.Functor.map_id] using cell_left_right D a b (𝟙 f)

/-- Products on the left carry interchanges to interchanges. -/
theorem cell_left_interchange (c : D.hom i j) {a a' : D.hom j l} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : cell (((D.left c).map _ _).map (D.interchange f g).hom) =
      cell (D.interchange (((D.left c).map a a').obj f) g).hom := by
  refine cell_eq_iff.2 ⟨(D.tensor_assoc c a b).symm, (D.tensor_assoc c a' b').symm, ?_, ?_,
    D.left_interchange c f g⟩
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_left_comp, arr_comp, arr_left_right, arr_left_tensor]
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_left_comp, arr_comp, arr_left_right, arr_left_tensor]

/-- Products on the right carry interchanges to interchanges. -/
theorem cell_right_interchange (c : D.hom l m) {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') : cell (((D.right c).map _ _).map (D.interchange f g).hom) =
      cell (D.interchange f (((D.right c).map b b').obj g)).hom := by
  refine cell_eq_iff.2 ⟨(D.tensor_assoc a b c), (D.tensor_assoc a' b' c), ?_, ?_,
    D.right_interchange c f g⟩
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_right_comp, arr_comp, arr_left_right, arr_right_tensor]
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_right_comp, arr_comp, arr_left_right, arr_right_tensor]

/-- An object in the middle may be put on either side of an interchange. -/
theorem cell_middle_interchange (c : D.hom j l) {a a' : D.hom i j} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : cell (D.interchange (((D.right c).map a a').obj f) g).hom =
      cell (D.interchange f (((D.left c).map b b').obj g)).hom := by
  refine cell_eq_iff.2 ⟨(D.tensor_assoc a c b), (D.tensor_assoc a' c b'), ?_, ?_,
    D.middle_interchange c f g⟩
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_comp, arr_comp, arr_left_tensor, arr_right_tensor]
  · refine (cell_eq_iff.1 (?_ : arr _ = arr _)).2.2.1
    rw [arr_comp, arr_comp, arr_left_tensor, arr_right_tensor]

end FurtherProofs.GrayCategories
