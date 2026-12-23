import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Cubes
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Ends

/-!
# The linear Gray category of equivalences

The equivalences in a linear Gray category `D` form another one: they are the objects of its
2-categories of morphisms, with the squares between them and the 2-morphisms between squares.  An
equivalence is tensored with another by composing its copy at the source with the copy of the
other at the target, and squares are tensored by pasting them to an interchange.

## Main definitions

* `FurtherNotions.PathGray.tensorPath`: the tensor product of two equivalences.
* `FurtherNotions.PathGray.leftPath`, `FurtherNotions.PathGray.rightPath`: tensoring with an equivalence.
* `FurtherNotions.PathGray.interchangePath`: the interchange of two squares.
* `FurtherNotions.PathGray.path D`: the linear Gray category of equivalences in `D`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- The image of an equivalence under a strict 2-functor. -/
theorem isEquivalence_map {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)
    {a b : B} {p : a ⟶ b} (h : IsEquivalence p) : IsEquivalence ((F.map a b).obj p) := by
  obtain ⟨q, ⟨η⟩, ⟨ε⟩⟩ := h
  exact ⟨(F.map b a).obj q,
    ⟨eqToIso (F.map_id a).symm ≪≫ (F.map a a).mapIso η ≪≫ eqToIso (F.map_comp p q)⟩,
    ⟨eqToIso (F.map_comp q p).symm ≪≫ (F.map b b).mapIso ε ≪≫ eqToIso (F.map_id b)⟩⟩

/-- The tensor product of two equivalences. -/
def tensorPath (a : Path (D.hom i j)) (b : Path (D.hom j l)) : Path (D.hom i l) where
  src := D.tensor a.src b.src
  tgt := D.tensor a.tgt b.tgt
  mor := ((D.right b.src).map _ _).obj a.mor ≫ ((D.left a.tgt).map _ _).obj b.mor
  isEquivalence := (isEquivalence_map _ a.isEquivalence).comp (isEquivalence_map _ b.isEquivalence)

variable {D}

/-- Squares that are equal with their sides are equal. -/
theorem ext_sq {B : LinearTwoCat.{w, u} k} {x y : Path B} {f g : x ⟶ y}
    (h : sq f.iso = sq g.iso) : f = g := by
  obtain ⟨s, t, i⟩ := f
  obtain ⟨s', t', i'⟩ := g
  cases h
  rfl

/-- Tensoring the squares between equivalences on the left with an equivalence. -/
def leftHom (a : Path (D.hom i j)) {x y : Path (D.hom j l)} (f : x ⟶ y) :
    tensorPath D a x ⟶ tensorPath D a y where
  src := ((D.left a.src).map _ _).obj f.src
  tgt := ((D.left a.tgt).map _ _).obj f.tgt
  iso := pasteNat (D.interchange a.mor f.src).symm (mapSquare (D.left a.tgt) f.iso)

/-- Tensoring on the left, as a pasting. -/
theorem sq_leftHom (a : Path (D.hom i j)) {x y : Path (D.hom j l)} (f : x ⟶ y) :
    sq (leftHom a f).iso =
      hpaste (crossSqInv D (arr a.mor) (arr f.src)) (leftSq D a.tgt (sq f.iso)) :=
  sq_pasteNat _ _

/-- Tensoring the squares between equivalences on the right with an equivalence. -/
def rightHom (b : Path (D.hom j l)) {x y : Path (D.hom i j)} (f : x ⟶ y) :
    tensorPath D x b ⟶ tensorPath D y b where
  src := ((D.right b.src).map _ _).obj f.src
  tgt := ((D.right b.tgt).map _ _).obj f.tgt
  iso := pasteNat (mapSquare (D.right b.src) f.iso) (D.interchange f.tgt b.mor)

/-- Tensoring on the right, as a pasting. -/
theorem sq_rightHom (b : Path (D.hom j l)) {x y : Path (D.hom i j)} (f : x ⟶ y) :
    sq (rightHom b f).iso =
      hpaste (rightSq D b.src (sq f.iso)) (crossSq D (arr f.tgt) (arr b.mor)) :=
  sq_pasteNat _ _

/-- Tensoring on the left preserves identities. -/
theorem leftHom_id (a : Path (D.hom i j)) (x : Path (D.hom j l)) :
    leftHom a (𝟙 x) = 𝟙 (tensorPath D a x) := by
  apply ext_sq
  rw [sq_leftHom]
  refine (congrArg₂ hpaste (crossSqInv_id_right D a.mor x.src)
    (mapSq_endNat (D.left a.tgt) x.mor)).trans ?_
  exact (sq_pasteNat _ _).symm.trans (congrArg sq (pasteNat_endNat _ _))

/-- Tensoring on the right preserves identities. -/
theorem rightHom_id (b : Path (D.hom j l)) (x : Path (D.hom i j)) :
    rightHom b (𝟙 x) = 𝟙 (tensorPath D x b) := by
  apply ext_sq
  rw [sq_rightHom]
  refine (congrArg₂ hpaste (mapSq_endNat (D.right b.src) x.mor)
    (crossSq_id_left D x.tgt b.mor)).trans ?_
  exact (sq_pasteNat _ _).symm.trans (congrArg sq (pasteNat_endNat _ _))

/-- Tensoring on the left preserves composites. -/
theorem leftHom_comp (a : Path (D.hom i j)) {x y z : Path (D.hom j l)} (f : x ⟶ y) (g : y ⟶ z) :
    leftHom a (f ≫ g) = leftHom a f ≫ leftHom a g := by
  apply ext_sq
  rw [sq_leftHom]
  refine (congrArg₂ hpaste (crossSqInv_comp_right D a.mor f.src g.src)
    (mapSq_sqVPaste (D.left a.tgt) f.iso g.iso)).trans ?_
  exact (sq_pasteNat _ _).symm.trans (congrArg sq (pasteNat_sqVPaste _ _ _ _))

/-- Tensoring on the right preserves composites. -/
theorem rightHom_comp (b : Path (D.hom j l)) {x y z : Path (D.hom i j)} (f : x ⟶ y) (g : y ⟶ z) :
    rightHom b (f ≫ g) = rightHom b f ≫ rightHom b g := by
  apply ext_sq
  rw [sq_rightHom]
  refine (congrArg₂ hpaste (mapSq_sqVPaste (D.right b.src) f.iso g.iso)
    (crossSq_comp_left D f.tgt g.tgt b.mor)).trans ?_
  exact (sq_pasteNat _ _).symm.trans (congrArg sq (pasteNat_sqVPaste _ _ _ _))

/-- Tensoring on the left with an equivalence. -/
def leftPath (a : Path (D.hom i j)) :
    LinearTwoFun (pathTwoCat (D.hom j l)) (pathTwoCat (D.hom i l)) (tensorPath D a) where
  map x y :=
    { obj := leftHom a
      map := fun {f g} η => Path.Hom.homMk (((D.left a.src).map _ _).map η.1.1)
        (((D.left a.tgt).map _ _).map η.1.2)
        (LegsComm.pasteNat (legsComm_interchange_symm D a.mor η.1.1) (legsComm_mapSquare _ η.2))
      map_id := fun f => Path.Hom.hom_ext (((D.left a.src).map _ _).map_id _)
        (((D.left a.tgt).map _ _).map_id _)
      map_comp := fun η θ => Path.Hom.hom_ext (((D.left a.src).map _ _).map_comp _ _)
        (((D.left a.tgt).map _ _).map_comp _ _) }
  linear x y := by
    have h₁ := (D.left a.src).linear x.src y.src
    have h₂ := (D.left a.tgt).linear x.tgt y.tgt
    have := h₁.1
    have := h₁.2
    have := h₂.1
    have := h₂.2
    exact ⟨⟨Path.Hom.hom_ext (((D.left a.src).map _ _).map_add)
        (((D.left a.tgt).map _ _).map_add)⟩,
      ⟨fun η r => Path.Hom.hom_ext (((D.left a.src).map _ _).map_smul _ _)
        (((D.left a.tgt).map _ _).map_smul _ _)⟩⟩
  map_id := leftHom_id a
  map_comp := leftHom_comp a
  map_whiskerLeft _ _ _ _ := eq_conj _ _ (cell_map_whiskerLeft _ _ _) (cell_map_whiskerLeft _ _ _)
  map_whiskerRight _ _ := eq_conj _ _ (cell_map_whiskerRight _ _ _) (cell_map_whiskerRight _ _ _)

/-- Tensoring on the right with an equivalence. -/
def rightPath (b : Path (D.hom j l)) :
    LinearTwoFun (pathTwoCat (D.hom i j)) (pathTwoCat (D.hom i l)) (fun a => tensorPath D a b) where
  map x y :=
    { obj := rightHom b
      map := fun {f g} η => Path.Hom.homMk (((D.right b.src).map _ _).map η.1.1)
        (((D.right b.tgt).map _ _).map η.1.2)
        (LegsComm.pasteNat (legsComm_mapSquare _ η.2) (D.interchange_natural_left η.1.2 b.mor))
      map_id := fun f => Path.Hom.hom_ext (((D.right b.src).map _ _).map_id _)
        (((D.right b.tgt).map _ _).map_id _)
      map_comp := fun η θ => Path.Hom.hom_ext (((D.right b.src).map _ _).map_comp _ _)
        (((D.right b.tgt).map _ _).map_comp _ _) }
  linear x y := by
    have h₁ := (D.right b.src).linear x.src y.src
    have h₂ := (D.right b.tgt).linear x.tgt y.tgt
    have := h₁.1
    have := h₁.2
    have := h₂.1
    have := h₂.2
    exact ⟨⟨Path.Hom.hom_ext (((D.right b.src).map _ _).map_add)
        (((D.right b.tgt).map _ _).map_add)⟩,
      ⟨fun η r => Path.Hom.hom_ext (((D.right b.src).map _ _).map_smul _ _)
        (((D.right b.tgt).map _ _).map_smul _ _)⟩⟩
  map_id := rightHom_id b
  map_comp := rightHom_comp b
  map_whiskerLeft _ _ _ _ := eq_conj _ _ (cell_map_whiskerLeft _ _ _) (cell_map_whiskerLeft _ _ _)
  map_whiskerRight _ _ := eq_conj _ _ (cell_map_whiskerRight _ _ _) (cell_map_whiskerRight _ _ _)

/-- 2-morphisms with equal components between equal squares are equal. -/
theorem heq_hom {B : LinearTwoCat.{w, u} k} {x y x' y' : Path B} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (hf : arr f = arr f') (hg : arr g = arr g') {η : f ⟶ g} {θ : f' ⟶ g'}
    (h₁ : cell η.1.1 = cell θ.1.1) (h₂ : cell η.1.2 = cell θ.1.2) : HEq η θ := by
  cases hf; cases hg
  exact heq_of_eq (Path.Hom.hom_ext (eq_of_cell h₁) (eq_of_cell h₂))

/-- Functors to squares are equal when their sides and their squares are. -/
theorem heq_functor {B : LinearTwoCat.{w, u} k} {A : Type*} [Category A] {x y x' y' : Path B}
    (hx : x = x') (hy : y = y') {P : A ⥤ (x ⟶ y)} {Q : A ⥤ (x' ⟶ y')}
    (hs : HEq (P ⋙ (source B).map x y) (Q ⋙ (source B).map x' y'))
    (ht : HEq (P ⋙ (target B).map x y) (Q ⋙ (target B).map x' y'))
    (hi : ∀ a, sq (P.obj a).iso = sq (Q.obj a).iso) : HEq P Q := by
  subst hx hy
  have h (a) : P.obj a = Q.obj a := ext_sq (hi a)
  exact heq_of_eq (Functor.hext h fun a b f => heq_hom (congrArg arr (h a)) (congrArg arr (h b))
    (cell_of_heq rfl rfl hs f) (cell_of_heq rfl rfl ht f))

variable (D)

/-- The identity of a unit. -/
def unitPath (i : ι) : Path (D.hom i i) := constObj (D.unit i)

variable {D}

/-- The tensor product of equivalences is associative. -/
theorem tensorPath_assoc (a : Path (D.hom i j)) (b : Path (D.hom j l)) (c : Path (D.hom l m)) :
    tensorPath D (tensorPath D a b) c = tensorPath D a (tensorPath D b c) := by
  apply Path.ext_arr
  refine (congrArg arr ((congrArg (· ≫ _) ((D.right c.src).map_comp _ _)).trans
    (Strict.assoc _ _ _))).trans (Eq.trans ?_ (congrArg arr
      (congrArg (_ ≫ ·) ((D.left a.tgt).map_comp _ _).symm)))
  exact arr_comp (rightArr_rightArr D b.src c.src (arr a.mor))
    (arr_comp (leftArr_rightArr D a.tgt c.src (arr b.mor)).symm
      (leftArr_leftArr D a.tgt b.tgt (arr c.mor)).symm)

/-- The identity of a unit is a left unit. -/
theorem unitPath_tensorPath (a : Path (D.hom i j)) : tensorPath D (unitPath D i) a = a := by
  apply Path.ext_arr
  refine (congrArg arr ((congrArg (· ≫ _) ((D.right a.src).map_id _)).trans
    (Strict.id_comp _))).trans (leftArr_unit D (arr a.mor))

/-- The identity of a unit is a right unit. -/
theorem tensorPath_unitPath (a : Path (D.hom i j)) : tensorPath D a (unitPath D j) = a := by
  apply Path.ext_arr
  refine (congrArg arr ((congrArg (_ ≫ ·) ((D.left a.tgt).map_id _)).trans
    (Strict.comp_id _))).trans (rightArr_unit D (arr a.mor))

/-- Tensoring on the left with the identity of a unit changes nothing. -/
theorem leftPath_unitPath (x y : Path (D.hom i j)) :
    HEq ((leftPath (unitPath D i)).map x y) (𝟭 (x ⟶ y)) := by
  refine heq_functor (unitPath_tensorPath x) (unitPath_tensorPath y) ?_ ?_ fun f => ?_
  · exact heq_precomp ((source (D.hom i j)).map x y) (D.unit_tensor _) (D.unit_tensor _)
      (D.left_unit _ _)
  · exact heq_precomp ((target (D.hom i j)).map x y) (D.unit_tensor _) (D.unit_tensor _)
      (D.left_unit _ _)
  · exact (sq_leftHom (unitPath D i) f).trans
      ((congrArg₂ hpaste (crossSqInv_id D (D.unit i) f.src) (leftSq_unit D (sq f.iso))).trans
        (idNat_hpaste (leftArr_unit D (arr f.src))))

/-- Tensoring on the right with the identity of a unit changes nothing. -/
theorem rightPath_unitPath (x y : Path (D.hom i j)) :
    HEq ((rightPath (unitPath D j)).map x y) (𝟭 (x ⟶ y)) := by
  refine heq_functor (tensorPath_unitPath x) (tensorPath_unitPath y) ?_ ?_ fun f => ?_
  · exact heq_precomp ((source (D.hom i j)).map x y) (D.tensor_unit _) (D.tensor_unit _)
      (D.right_unit _ _)
  · exact heq_precomp ((target (D.hom i j)).map x y) (D.tensor_unit _) (D.tensor_unit _)
      (D.right_unit _ _)
  · exact (sq_rightHom (unitPath D j) f).trans
      ((congrArg₂ hpaste (rightSq_unit D (sq f.iso)) (crossSq_id D f.tgt (D.unit j))).trans
        (hpaste_idNat (rightArr_unit D (arr f.tgt)).symm))

/-- Tensoring twice on the left. -/
theorem leftPath_tensorPath (a : Path (D.hom i j)) (b : Path (D.hom j l)) (x y : Path (D.hom l m)) :
    HEq ((leftPath b).map x y ⋙ (leftPath a).map _ _) ((leftPath (tensorPath D a b)).map x y) := by
  refine heq_functor (tensorPath_assoc a b x).symm (tensorPath_assoc a b y).symm ?_ ?_ fun f => ?_
  · exact heq_precomp ((source (D.hom l m)).map x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_tensor a.src b.src _ _)
  · exact heq_precomp ((target (D.hom l m)).map x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_tensor a.tgt b.tgt _ _)
  · refine (sq_leftHom a (leftHom b f)).trans (Eq.trans ?_ (sq_leftHom (tensorPath D a b) f).symm)
    rw [sq_leftHom]
    exact hpaste_crossSqInv_crossSqInv D a.mor b.mor f.src rfl

/-- Tensoring twice on the right. -/
theorem rightPath_tensorPath (a : Path (D.hom j l)) (b : Path (D.hom l m))
    (x y : Path (D.hom i j)) :
    HEq ((rightPath a).map x y ⋙ (rightPath b).map _ _)
      ((rightPath (tensorPath D a b)).map x y) := by
  refine heq_functor (tensorPath_assoc x a b) (tensorPath_assoc y a b) ?_ ?_ fun f => ?_
  · exact heq_precomp ((source (D.hom i j)).map x y) (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
      (D.right_tensor a.src b.src _ _)
  · exact heq_precomp ((target (D.hom i j)).map x y) (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _)
      (D.right_tensor a.tgt b.tgt _ _)
  · refine (sq_rightHom b (rightHom a f)).trans
      (Eq.trans ?_ (sq_rightHom (tensorPath D a b) f).symm)
    rw [sq_rightHom]
    exact hpaste_crossSq_crossSq D f.tgt a.mor b.mor rfl

/-- Tensoring on both sides. -/
theorem leftPath_rightPath (a : Path (D.hom i j)) (b : Path (D.hom l m)) (x y : Path (D.hom j l)) :
    HEq ((rightPath b).map x y ⋙ (leftPath a).map _ _)
      ((leftPath a).map x y ⋙ (rightPath b).map _ _) := by
  refine heq_functor (tensorPath_assoc a x b).symm (tensorPath_assoc a y b).symm ?_ ?_ fun f => ?_
  · exact heq_precomp ((source (D.hom j l)).map x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_right a.src b.src _ _)
  · exact heq_precomp ((target (D.hom j l)).map x y) (D.tensor_assoc _ _ _).symm
      (D.tensor_assoc _ _ _).symm (D.left_right a.tgt b.tgt _ _)
  · refine (sq_leftHom a (rightHom b f)).trans (Eq.trans ?_ (sq_rightHom b (leftHom a f)).symm)
    rw [sq_leftHom, sq_rightHom]
    exact hpaste_crossSqInv_crossSq D a.mor f.src f.tgt b.mor rfl rfl

/-- Tensoring a square twice on the left. -/
theorem arr_leftHom_leftHom (a : Path (D.hom i j)) (b : Path (D.hom j l)) {x y : Path (D.hom l m)}
    (f : x ⟶ y) : arr (leftHom a (leftHom b f)) = arr (leftHom (tensorPath D a b) f) :=
  arr_of_heq (B := pathTwoCat (D.hom i m)) (tensorPath_assoc a b x).symm
    (tensorPath_assoc a b y).symm (leftPath_tensorPath a b x y) f

/-- Tensoring a square twice on the right. -/
theorem arr_rightHom_rightHom (a : Path (D.hom j l)) (b : Path (D.hom l m))
    {x y : Path (D.hom i j)} (f : x ⟶ y) :
    arr (rightHom b (rightHom a f)) = arr (rightHom (tensorPath D a b) f) :=
  arr_of_heq (B := pathTwoCat (D.hom i m)) (tensorPath_assoc x a b) (tensorPath_assoc y a b)
    (rightPath_tensorPath a b x y) f

/-- Tensoring a square on both sides. -/
theorem arr_leftHom_rightHom (a : Path (D.hom i j)) (b : Path (D.hom l m)) {x y : Path (D.hom j l)}
    (f : x ⟶ y) : arr (leftHom a (rightHom b f)) = arr (rightHom b (leftHom a f)) :=
  arr_of_heq (B := pathTwoCat (D.hom i m)) (tensorPath_assoc a x b).symm
    (tensorPath_assoc a y b).symm (leftPath_rightPath a b x y) f

/-- The interchange of two squares between equivalences. -/
def interchangePath {a a' : Path (D.hom i j)} {b b' : Path (D.hom j l)} (f : a ⟶ a') (g : b ⟶ b') :
    ((rightPath b).map a a').obj f ≫ ((leftPath a').map b b').obj g ≅
      ((leftPath a).map b b').obj g ≫ ((rightPath b').map a a').obj f :=
  Path.Hom.isoMk (D.interchange f.src g.src) (D.interchange f.tgt g.tgt) (by
    have h := LegsComm.pasteNat (legsComm_interchange_square D f.iso g.src)
      (legsComm_square_interchange D f.tgt g.iso)
    rw [pasteNat_sqVPaste, pasteNat_sqVPaste] at h
    exact h)

/-- A composite of five 2-morphisms and two transports is known from its components. -/
theorem eq_comp_five {B : LinearTwoCat.{w, u} k} {x y : Path B} {f f₀ f₁ f₂ f₃ f₄ f₅ g : x ⟶ y}
    {h : f = f₀} {a₁ : f₀ ⟶ f₁} {a₂ : f₁ ⟶ f₂} {a₃ : f₂ ⟶ f₃} {a₄ : f₃ ⟶ f₄} {a₅ : f₄ ⟶ f₅}
    {h' : f₅ = g} {η : f ⟶ g} {hs : f.src = f₀.src} {hs' : f₅.src = g.src} {ht : f.tgt = f₀.tgt}
    {ht' : f₅.tgt = g.tgt}
    (h₁ : η.1.1 = eqToHom hs ≫ a₁.1.1 ≫ a₂.1.1 ≫ a₃.1.1 ≫ a₄.1.1 ≫ a₅.1.1 ≫ eqToHom hs')
    (h₂ : η.1.2 = eqToHom ht ≫ a₁.1.2 ≫ a₂.1.2 ≫ a₃.1.2 ≫ a₄.1.2 ≫ a₅.1.2 ≫ eqToHom ht') :
    η = eqToHom h ≫ a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅ ≫ eqToHom h' := by
  subst h h'
  exact Path.Hom.hom_ext h₁ h₂

variable (D)

/-- The linear Gray category of equivalences in a linear Gray category `D`. -/
def path : LinearGrayCat.{w, u} k ι where
  hom i j := pathTwoCat (D.hom i j)
  unit := unitPath D
  tensor := tensorPath D
  tensor_assoc := tensorPath_assoc
  unit_tensor := unitPath_tensorPath
  tensor_unit := tensorPath_unitPath
  left := leftPath
  right := rightPath
  left_unit := leftPath_unitPath
  right_unit := rightPath_unitPath
  left_tensor := leftPath_tensorPath
  right_tensor := rightPath_tensorPath
  left_right := leftPath_rightPath
  interchange := interchangePath
  interchange_natural_left _ _ := Path.Hom.hom_ext (D.interchange_natural_left _ _)
    (D.interchange_natural_left _ _)
  interchange_natural_right _ _ _ _ := Path.Hom.hom_ext (D.interchange_natural_right _ _)
    (D.interchange_natural_right _ _)
  interchange_comp_left f f' g := eq_comp_five (D.interchange_comp_left f.src f'.src g.src)
    (D.interchange_comp_left f.tgt f'.tgt g.tgt)
  interchange_comp_right f g g' := eq_comp_five (D.interchange_comp_right f.src g.src g'.src)
    (D.interchange_comp_right f.tgt g.tgt g'.tgt)
  left_interchange c a a' b b' f g := heq_hom
    ((congrArg arr (leftHom_comp c _ _)).trans (arr_comp (arr_leftHom_rightHom c b f)
      (arr_leftHom_leftHom c a' g)))
    ((congrArg arr (leftHom_comp c _ _)).trans (arr_comp (arr_leftHom_leftHom c a g)
      (arr_leftHom_rightHom c b' f)))
    (leftCell_cross D c.src (arr f.src) (arr g.src))
    (leftCell_cross D c.tgt (arr f.tgt) (arr g.tgt))
  right_interchange c a a' b b' f g := heq_hom
    ((congrArg arr (rightHom_comp c _ _)).trans (arr_comp (arr_rightHom_rightHom b c f)
      (arr_leftHom_rightHom a' c g).symm))
    ((congrArg arr (rightHom_comp c _ _)).trans (arr_comp (arr_leftHom_rightHom a c g).symm
      (arr_rightHom_rightHom b' c f)))
    (rightCell_cross D c.src (arr f.src) (arr g.src))
    (rightCell_cross D c.tgt (arr f.tgt) (arr g.tgt))
  middle_interchange c a a' b b' f g := heq_hom
    (arr_comp (arr_rightHom_rightHom c b f) (arr_leftHom_leftHom a' c g).symm)
    (arr_comp (arr_leftHom_leftHom a c g).symm (arr_rightHom_rightHom c b' f))
    (cross_middle D c.src (arr f.src) (arr g.src))
    (cross_middle D c.tgt (arr f.tgt) (arr g.tgt))

end FurtherNotions.PathGray
