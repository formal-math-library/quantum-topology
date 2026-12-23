import Canon.CategoryTheory.Bicategory.Free.Quiver
import Canon.CategoryTheory.Bicategory.Monoidal.GrayMonoid
import Canon.Lemmas.DefectTQFT.Gray.StrictPivotalOfUnit
import Canon.Lemmas.DefectTQFT.Gray.SuperLineScalars

/-!
# Even and odd lines with scalars between them

For a type `A`, the strict 2-category `Cells A` has objects `A`, the integers as 1-cells between
any two of them, composed by addition, and as 2-cells the rational numbers between 1-cells of
equal parity and zero otherwise.  For a commutative monoid `A` the sum is a cubical homomorphism
on pairs whose comparison cells carry the sign of exchanging two odd lines.  These are carriers
of models whose 3-morphisms are not determined by their boundaries.

## Main definitions

* `CategoryTheory.LineCells.Cells`: the 2-category.
* `CategoryTheory.LineCells.mul`: the sum, with signs.
* `CategoryTheory.LineCells.pivotal`: the negative line as dual of a line.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.LineCells

open DefectTQFT.SuperLines (cells cell mul_mem_cells sign sign_congr)

/-- The objects of the 2-category. -/
structure Cells (A : Type) : Type where
  /-- The underlying element. -/
  pt : A

/-- The 1-cells: a number of lines. -/
structure Arr : Type where
  /-- The number of lines. -/
  count : ℤ

/-- The 2-cells: scalars between numbers of lines of equal parity. -/
instance arrCategory : Category.{0} Arr where
  Hom x y := cells x.count y.count
  id _ := cell (by simp) 1
  comp φ ψ := ⟨φ.1 * ψ.1, mul_mem_cells φ ψ⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

theorem add_mem_left (n : ℤ) {x y : ℤ} (φ : cells x y) : φ.1 ∈ cells (n + x) (n + y) :=
  fun h => φ.2 (by simpa using h)

theorem add_mem_right {x y : ℤ} (φ : cells x y) (n : ℤ) : φ.1 ∈ cells (x + n) (y + n) :=
  fun h => φ.2 (by simpa using h)

/-- An equality of 1-cells as an invertible 2-cell. -/
def isoOfCount {x y : Arr} (h : x.count = y.count) : x ≅ y :=
  eqToIso (congrArg Arr.mk h)

theorem eqToHom_val {x y : Arr} (h : x = y) : (eqToHom h : x ⟶ y).1 = 1 := by
  subst h; rfl

theorem isoOfCount_hom {x y : Arr} (h : x.count = y.count) : (isoOfCount h).hom.1 = 1 :=
  eqToHom_val (congrArg Arr.mk h)

theorem isoOfCount_inv {x y : Arr} (h : x.count = y.count) : (isoOfCount h).inv.1 = 1 :=
  eqToHom_val (congrArg Arr.mk h).symm

theorem comp_val {x y z : Arr} (φ : x ⟶ y) (ψ : y ⟶ z) : (φ ≫ ψ).1 = φ.1 * ψ.1 := rfl

theorem id_val (x : Arr) : (𝟙 x : x ⟶ x).1 = 1 := rfl

variable {A : Type}

instance bicategory : Bicategory.{0, 0} (Cells A) where
  Hom _ _ := Arr
  id _ := ⟨0⟩
  comp f g := ⟨f.count + g.count⟩
  homCategory _ _ := arrCategory
  whiskerLeft f _ _ η := ⟨η.1, add_mem_left f.count η⟩
  whiskerRight η g := ⟨η.1, add_mem_right η g.count⟩
  associator f g h := isoOfCount (add_assoc f.count g.count h.count)
  leftUnitor f := isoOfCount (zero_add f.count)
  rightUnitor f := isoOfCount (add_zero f.count)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Subtype.ext (by simp [comp_val, isoOfCount_hom, isoOfCount_inv])
  comp_whiskerLeft _ _ _ _ η := Subtype.ext (by simp [comp_val, isoOfCount_hom, isoOfCount_inv])
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Subtype.ext (by simp [comp_val, isoOfCount_hom, isoOfCount_inv])
  whiskerRight_comp η _ _ := Subtype.ext (by simp [comp_val, isoOfCount_hom, isoOfCount_inv])
  whisker_assoc _ _ _ η _ := Subtype.ext (by simp [comp_val, isoOfCount_hom, isoOfCount_inv])
  whisker_exchange η θ := Subtype.ext (by simp [comp_val, mul_comm])
  pentagon _ _ _ _ := Subtype.ext (by simp [comp_val, isoOfCount_hom])
  triangle _ _ := Subtype.ext (by simp [comp_val, isoOfCount_hom])

instance strict : Bicategory.Strict (Cells A) where
  id_comp f := congrArg Arr.mk (zero_add f.count)
  comp_id f := congrArg Arr.mk (add_zero f.count)
  assoc f g h := congrArg Arr.mk (add_assoc f.count g.count h.count)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The number of lines of a 1-cell. -/
abbrev count {x y : Cells A} (f : x ⟶ y) : ℤ := Arr.count f

/-- The scalar of a 2-cell. -/
abbrev val {x y : Cells A} {f g : x ⟶ y} (φ : f ⟶ g) : ℚ := φ.1

section Val

variable {x y z w : Cells A}

theorem hom_ext {f g : x ⟶ y} {φ ψ : f ⟶ g} (h : val φ = val ψ) : φ = ψ := Subtype.ext h

theorem one_cell_ext {f g : x ⟶ y} (h : count f = count g) : f = g := congrArg Arr.mk h

theorem count_comp (f : x ⟶ y) (g : y ⟶ z) : count (f ≫ g) = count f + count g := rfl

theorem count_id (x : Cells A) : count (𝟙 x) = 0 := rfl

theorem count_eqToHom (h : x = y) : count (eqToHom h) = 0 := by subst h; rfl

theorem val_comp {f g h : x ⟶ y} (φ : f ⟶ g) (ψ : g ⟶ h) : val (φ ≫ ψ) = val φ * val ψ := rfl

theorem val_id (f : x ⟶ y) : val (𝟙 f) = 1 := rfl

theorem val_eqToHom {f g : x ⟶ y} (h : f = g) : val (eqToHom h) = 1 := by subst h; rfl

theorem val_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (φ : g ⟶ h) : val (f ◁ φ) = val φ := rfl

theorem val_whiskerRight {f g : x ⟶ y} (φ : f ⟶ g) (h : y ⟶ z) : val (φ ▷ h) = val φ := rfl

theorem val_associator (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) : val (α_ f g h).hom = 1 :=
  isoOfCount_hom _

theorem val_associator_inv (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) : val (α_ f g h).inv = 1 :=
  isoOfCount_inv _

theorem val_leftUnitor (f : x ⟶ y) : val (λ_ f).hom = 1 := isoOfCount_hom _

theorem val_leftUnitor_inv (f : x ⟶ y) : val (λ_ f).inv = 1 := isoOfCount_inv _

theorem val_rightUnitor (f : x ⟶ y) : val (ρ_ f).hom = 1 := isoOfCount_hom _

theorem val_rightUnitor_inv (f : x ⟶ y) : val (ρ_ f).inv = 1 := isoOfCount_inv _

/-- The product of the scalars of inverse 2-cells is `1`. -/
theorem val_hom_inv {f g : x ⟶ y} (e : f ≅ g) : val e.hom * val e.inv = 1 :=
  (val_comp e.hom e.inv).symm.trans ((congrArg val e.hom_inv_id).trans (val_id f))

/-- A cell and one equal to it over equal boundaries have one scalar. -/
theorem val_heq {f g f' g' : x ⟶ y} (hf : f = f') (hg : g = g') {φ : f ⟶ g} {ψ : f' ⟶ g'}
    (h : HEq φ ψ) : val φ = val ψ := by
  subst hf hg
  cases h
  rfl

theorem heq_of_val {f g f' g' : x ⟶ y} (hf : f = f') (hg : g = g') {φ : f ⟶ g} {ψ : f' ⟶ g'}
    (h : val φ = val ψ) : HEq φ ψ := by
  subst hf hg
  exact heq_of_eq (hom_ext h)

end Val

theorem sign_mul_val (n : ℤ) {x y : ℤ} (φ : cells x y) :
    sign (n * x) * φ.1 = sign (n * y) * φ.1 := by
  by_cases h : Even (x - y)
  · rw [sign_congr (x := n * x) (y := n * y) (by rw [← mul_sub]; exact h.mul_left n)]
  · simp [φ.2 h]

/-- The invertible 2-cell with a sign as scalar between 1-cells of equal count. -/
def signIso {x y : Arr} (h : Even (x.count - y.count)) (r : ℚ) (hr : r * r = 1) : x ≅ y where
  hom := cell h r
  inv := cell (by simpa [Int.even_sub, iff_comm] using h) r
  hom_inv_id := Subtype.ext hr
  inv_hom_id := Subtype.ext hr

section Ext

variable {B : Type*} [Bicategory B]

/-- Homomorphisms to these 2-categories agreeing on objects, counts and scalars are equal. -/
theorem functor_ext {F G : B ⥤ᵖ Cells A} (ho : ∀ x, (F.obj x).pt = (G.obj x).pt)
    (h₁ : ∀ {x y : B} (f : x ⟶ y), count (F.map f) = count (G.map f))
    (h₂ : ∀ {x y : B} {f g : x ⟶ y} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hId : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hComp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F = G := by
  rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, Fid, Fcomp⟩, FId, FComp, F1, F2, F3, F4, F5⟩
  rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, Gid, Gcomp⟩, GId, GComp, G1, G2, G3, G4, G5⟩
  obtain rfl : Fo = Go := funext fun x => congrArg Cells.mk (ho x)
  obtain rfl : @Fm = @Gm := by funext x y f; exact one_cell_ext (h₁ f)
  obtain rfl : @Fm₂ = @Gm₂ := by funext x y f g η; exact hom_ext (h₂ η)
  obtain rfl : FId = GId := funext fun x => Iso.ext (hom_ext (hId x))
  obtain rfl : @FComp = @GComp := by funext x y z f g; exact Iso.ext (hom_ext (hComp f g))
  rfl

end Ext

/-- A line has the negative line as dual. -/
def pivotal : StrictPivotal (Cells A) :=
  DefectTQFT.strictPivotalOfUnit
    { dual := fun f => ⟨-count f⟩
      adj := fun f =>
        { unit := (eqToHom (one_cell_ext (neg_add_cancel (count f)).symm) : 𝟙 _ ⟶ _ ≫ _)
          counit := eqToHom (one_cell_ext (add_neg_cancel (count f)))
          left_triangle := hom_ext (by
            simp [leftZigzag, bicategoricalComp, val_comp, val_eqToHom, val_associator,
              val_leftUnitor, val_rightUnitor_inv])
          right_triangle := hom_ext (by
            simp [rightZigzag, bicategoricalComp, val_comp, val_eqToHom, val_associator_inv,
              val_leftUnitor_inv, val_rightUnitor]) } }
    (fun _ => one_cell_ext (neg_zero : -(0 : ℤ) = 0))
    (fun f g => one_cell_ext (show -(count f + count g) = -count g + -count f by ring))
    (fun f => one_cell_ext (neg_neg (count f)))
    (fun _ => hom_ext (by
      simp [val_rightUnitor_inv, val_id]))
    (fun f g => hom_ext (by
      simp [Bicategory.Adjunction.comp, bicategoricalComp, val_comp, val_eqToHom,
        val_whiskerLeft, val_associator, val_associator_inv,
        val_leftUnitor_inv]))
    (fun η => hom_ext (by
      simp [RightDuals.mate, Bicategory.conjugateEquiv_symm_apply', val_comp, val_eqToHom,
        val_whiskerLeft, val_whiskerRight, val_associator, val_associator_inv,
        val_leftUnitor_inv, val_rightUnitor]))

theorem count_dual {x y : Cells A} (f : x ⟶ y) :
    count ((pivotal (A := A)).dual f) = -count f := rfl

/-- The dual of a 2-cell has the scalar of the 2-cell. -/
theorem val_mate {x y : Cells A} {f g : x ⟶ y} (η : f ⟶ g) :
    val ((pivotal (A := A)).toRightDuals.mate η) = val η := by
  rw [RightDuals.mate]
  refine (congrArg val (Bicategory.conjugateEquiv_symm_apply' _ _ η)).trans ?_
  simp [pivotal, DefectTQFT.strictPivotalOfUnit, val_comp, val_eqToHom, val_whiskerLeft,
    val_whiskerRight, val_associator, val_leftUnitor_inv, val_rightUnitor]

variable [AddCommMonoid A]

/-- The sum of lines; the comparison of composites carries the sign of moving the second line of
the first pair past the first line of the second. -/
def mul (A : Type) [AddCommMonoid A] : Cells A × Cells A ⥤ᵖ Cells A where
  obj x := ⟨x.1.pt + x.2.pt⟩
  map f := ⟨count f.1 + count f.2⟩
  map₂ η := ⟨val η.1 * val η.2, DefectTQFT.SuperLines.mul_mem_cells_add η.1 η.2⟩
  mapId x := isoOfCount (add_zero 0)
  mapComp f g := signIso (by
    change Even (count f.1 + count g.1 + (count f.2 + count g.2) -
      (count f.1 + count f.2 + (count g.1 + count g.2)))
    simp [add_add_add_comm]) (sign (count f.2 * count g.1))
    (DefectTQFT.SuperLines.sign_mul_self _)
  map₂_id _ := hom_ext (mul_one 1)
  map₂_comp η θ := hom_ext (by simp [val_comp]; exact mul_mul_mul_comm _ _ _ _)
  map₂_whisker_left f g h η := hom_ext (by
    change val η.1 * val η.2 = sign _ * (val η.1 * val η.2 * sign _)
    have := sign_mul_val (count f.2) (φ := η.1)
    have hs := DefectTQFT.SuperLines.sign_mul_self (count f.2 * count h.1)
    linear_combination (- (val η.2) * sign (count f.2 * count h.1)) * this
      - val η.1 * val η.2 * hs)
  map₂_whisker_right {_ _ _ f g} η h := hom_ext (by
    change val η.1 * val η.2 = sign _ * (val η.1 * val η.2 * sign _)
    have := sign_mul_val (count h.1) (φ := η.2)
    have hs := DefectTQFT.SuperLines.sign_mul_self (count g.2 * count h.1)
    rw [mul_comm (count h.1), mul_comm (count h.1)] at this
    linear_combination (- (val η.1) * sign (count g.2 * count h.1)) * this
      - val η.1 * val η.2 * hs)
  map₂_associator f g h := hom_ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_associator]
    change val (α_ f.1 g.1 h.1).hom * val (α_ f.2 g.2 h.2).hom = _
    simp only [val_associator]
    simp [signIso, cell, count_comp, add_mul, mul_add, DefectTQFT.SuperLines.sign_add]
    have h₁ := DefectTQFT.SuperLines.sign_mul_self (count f.2 * count g.1)
    have h₂ := DefectTQFT.SuperLines.sign_mul_self (count g.2 * count h.1)
    have h₃ := DefectTQFT.SuperLines.sign_mul_self (count f.2 * count h.1)
    grind)
  map₂_left_unitor f := hom_ext (by
    simp [signIso, cell, val_comp, val_whiskerRight, isoOfCount_hom, val_leftUnitor, count_id,
      DefectTQFT.SuperLines.sign_zero])
  map₂_right_unitor f := hom_ext (by
    simp [signIso, cell, val_comp, val_whiskerLeft, isoOfCount_hom, val_rightUnitor, count_id,
      DefectTQFT.SuperLines.sign_zero])

theorem count_map {x y : Cells A × Cells A} (f : x ⟶ y) :
    count ((mul A).map f) = count f.1 + count f.2 := rfl

theorem val_map₂ {x y : Cells A × Cells A} {f g : x ⟶ y} (η : f ⟶ g) :
    val ((mul A).map₂ η) = val η.1 * val η.2 := rfl

theorem val_mapComp {x y z : Cells A × Cells A} (f : x ⟶ y) (g : y ⟶ z) :
    val ((mul A).mapComp f g).hom = sign (count f.2 * count g.1) := rfl

theorem val_mapComp_inv {x y z : Cells A × Cells A} (f : x ⟶ y) (g : y ⟶ z) :
    val ((mul A).mapComp f g).inv = sign (count f.2 * count g.1) := rfl

theorem val_mapId (x : Cells A × Cells A) : val ((mul A).mapId x).hom = 1 :=
  eqToHom_val (congrArg Arr.mk (add_zero (0 : ℤ)))

theorem mul_isCubical : (mul A).IsCubical := by
  refine ⟨fun x => ⟨one_cell_ext (add_zero (0 : ℤ)), rfl⟩,
    fun {a a' b b' b''} f g₁ g₂ => ⟨?_, ?_⟩, fun {a a' a'' b b'} f₁ f₂ g => ⟨?_, ?_⟩⟩
  · exact one_cell_ext (by simp [count_map, count_comp, count_id]; ring)
  · refine Iso.ext (hom_ext ?_)
    rw [val_mapComp, eqToIso.hom, val_eqToHom]
    simp [count_id, DefectTQFT.SuperLines.sign_zero]
  · exact one_cell_ext (by simp [count_map, count_comp, count_id]; ring)
  · refine Iso.ext (hom_ext ?_)
    rw [val_mapComp, eqToIso.hom, val_eqToHom]
    simp [count_id, DefectTQFT.SuperLines.sign_zero]

theorem zero_mul : (Bicategory.Prod.sectR (⟨0⟩ : Cells A) (Cells A)).toPseudofunctor.comp (mul A) =
    Pseudofunctor.id (Cells A) :=
  functor_ext (fun x => zero_add x.pt) (fun f => zero_add (count f)) (fun η => one_mul (val η))
    (fun x => by
      change val ((mul A).map₂ _) * val ((mul A).mapId _).hom = 1
      rw [val_mapId, val_map₂, mul_one]
      exact mul_one 1)
    (fun f g => by
      change val ((mul A).map₂ _) * val ((mul A).mapComp _ _).hom = 1
      rw [val_map₂, val_mapComp]
      simp [val_id, count_id, DefectTQFT.SuperLines.sign_zero]
      exact val_rightUnitor_inv _)

theorem mul_zero : (Bicategory.Prod.sectL (Cells A) (⟨0⟩ : Cells A)).toPseudofunctor.comp (mul A) =
    Pseudofunctor.id (Cells A) :=
  functor_ext (fun x => add_zero x.pt) (fun f => add_zero (count f)) (fun η => mul_one (val η))
    (fun x => by
      change val ((mul A).map₂ _) * val ((mul A).mapId _).hom = 1
      rw [val_mapId, val_map₂, mul_one]
      exact mul_one 1)
    (fun f g => by
      change val ((mul A).map₂ _) * val ((mul A).mapComp _ _).hom = 1
      rw [val_map₂, val_mapComp]
      simp [val_id, count_id, DefectTQFT.SuperLines.sign_zero]
      exact val_rightUnitor_inv _)

theorem mul_assoc : ((mul A).prod (Pseudofunctor.id (Cells A))).comp (mul A) =
    (Bicategory.Prod.reassoc (Cells A) (Cells A) (Cells A)).toPseudofunctor.comp
      (((Pseudofunctor.id (Cells A)).prod (mul A)).comp (mul A)) :=
  functor_ext (fun x => add_assoc x.1.1.pt x.1.2.pt x.2.pt)
    (fun f => add_assoc (count f.1.1) (count f.1.2) (count f.2))
    (fun η => _root_.mul_assoc (val η.1.1) (val η.1.2) (val η.2))
    (fun x => by
      change val ((mul A).mapId _).hom * 1 * val ((mul A).mapId _).hom =
        val (𝟙 (𝟙 _)) * (val (𝟙 (𝟙 _)) * val (𝟙 (𝟙 _))) *
          (1 * val ((mul A).mapId _).hom * val ((mul A).mapId _).hom)
      simp [val_mapId, val_id])
    (fun f g => by
      change val ((mul A).mapComp _ _).hom * 1 * val ((mul A).mapComp _ _).hom =
        val (𝟙 (_ ≫ _)) * (val (𝟙 (_ ≫ _)) * val (𝟙 (_ ≫ _))) *
          (1 * val ((mul A).mapComp _ _).hom * val ((mul A).mapComp _ _).hom)
      simp only [val_mapComp, val_id, one_mul, mul_one]
      change sign (count f.1.2 * count g.1.1) * sign (count f.2 * (count g.1.1 + count g.1.2)) =
        sign (count f.2 * count g.1.2) * sign ((count f.1.2 + count f.2) * count g.1.1)
      simp only [mul_add, add_mul, DefectTQFT.SuperLines.sign_add]
      ring)

end CategoryTheory.LineCells
