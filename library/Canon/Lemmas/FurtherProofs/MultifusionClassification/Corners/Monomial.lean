/-
Monomial matrices over a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Unions

/-!
# Monomial matrices

Let `D` be a linear Gray category with finitely many objects `ι` and `S` a monoid of maps from `ι`
to `ι`.  A monomial matrix over `D` consists of an element `σ` of `S`, its shape, and of an object
from `i` to `σ i` for every `i`.  1-morphisms between matrices of the same shape are families of
1-morphisms, and there is a zero 1-morphism between any two matrices.  With the product of matrices
this is a linear Gray monoid.

## Main definitions

* `FurtherProofs.GrayCategories.monomialMatrices S D`: the linear Gray monoid.
* `FurtherProofs.GrayCategories.monomialMap`: strict functors of monomial matrices.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} [Finite ι] (S : Submonoid (Function.End ι))
  (D : LinearGrayCat.{w, u} k ι)

namespace Monomial

/-- The matrices with a given shape. -/
abbrev shape (σ : S) : LinearTwoCat.{w, u} k := families fun i => D.hom i (σ.1 i)

/-- The 2-category of monomial matrices. -/
abbrev matrices : LinearTwoCat.{w, u} k := union (shape S D)

variable {S D}

/-- The product of two matrices. -/
abbrev tensor (a b : matrices S D) : matrices S D :=
  ⟨b.1 * a.1, fun i => D.tensor (a.2 i) (b.2 (a.1.1 i))⟩

/-- The product of a matrix on the left with the matrices of a given shape. -/
abbrev leftShape (a : matrices S D) (τ : S) : LinearTwoFun (shape S D τ) (shape S D (τ * a.1))
    fun b i => D.tensor (a.2 i) (b (a.1.1 i)) :=
  familiesMap a.1.1 fun i => D.left (a.2 i)

/-- The product of a matrix on the right with the matrices of a given shape. -/
abbrev rightShape (b : matrices S D) (σ : S) : LinearTwoFun (shape S D σ) (shape S D (b.1 * σ))
    fun a i => D.tensor (a i) (b.2 (σ.1 i)) :=
  familiesMap (fun i => i) fun i => D.right (b.2 (σ.1 i))

/-- The product with a matrix on the left. -/
abbrev left (a : matrices S D) : LinearTwoFun (matrices S D) (matrices S D) (tensor a) :=
  unionMap (leftShape a)

/-- The product with a matrix on the right. -/
abbrev right (b : matrices S D) : LinearTwoFun (matrices S D) (matrices S D) (tensor · b) :=
  unionMap (rightShape b)

variable (S D) in
/-- The unit matrix. -/
abbrev unit : matrices S D := ⟨1, fun i => D.unit i⟩

/-- Products of matrices are associative. -/
theorem tensor_assoc (a b c : matrices S D) : tensor (tensor a b) c = tensor a (tensor b c) :=
  congrArg (Sigma.mk (c.1 * b.1 * a.1)) (funext fun _ => D.tensor_assoc _ _ _)

/-- The unit matrix is a left unit. -/
theorem unit_tensor (a : matrices S D) : tensor (unit S D) a = a :=
  congrArg (Sigma.mk a.1) (funext fun _ => D.unit_tensor _)

/-- The unit matrix is a right unit. -/
theorem tensor_unit (a : matrices S D) : tensor a (unit S D) = a :=
  congrArg (Sigma.mk a.1) (funext fun _ => D.tensor_unit _)

section

variable {x y : matrices S D} {F G : x ⟶ y} (α : F ⟶ G)

/-- Products with the unit matrix on the left change nothing. -/
theorem cell_left_unit : cell (((left (unit S D)).map x y).map α) = cell α :=
  (cell_unionMap_congr (p := fun τ => τ) (leftShape (unit S D)) (Ψ := fun _ => LinearTwoFun.id _)
    (fun _ _ _ _ _ θ => cell_families fun i =>
      cell_functor (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) (θ i)) α).trans
    (unionMap_id α)

/-- Products with the unit matrix on the right change nothing. -/
theorem cell_right_unit : cell (((right (unit S D)).map x y).map α) = cell α :=
  (cell_unionMap_congr (p := fun τ => τ) (rightShape (unit S D)) (Ψ := fun _ => LinearTwoFun.id _)
    (fun _ _ _ _ _ θ => cell_families fun i =>
      cell_functor (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) (θ i)) α).trans
    (unionMap_id α)

/-- Products on the left are associative. -/
theorem cell_left_tensor (a b : matrices S D) :
    cell (((left a).map _ _).map (((left b).map x y).map α)) =
      cell (((left (tensor a b)).map x y).map α) :=
  (unionMap_map_map _ _ α).trans (cell_unionMap_congr (p := fun τ => τ * b.1 * a.1) _
    (Ψ := leftShape (tensor a b)) (fun _ _ _ _ _ θ => cell_families fun _ =>
      GrayCategories.cell_left_tensor D _ _ (θ _)) α)

/-- Products on the right are associative. -/
theorem cell_right_tensor (a b : matrices S D) :
    cell (((right b).map _ _).map (((right a).map x y).map α)) =
      cell (((right (tensor a b)).map x y).map α) :=
  (unionMap_map_map _ _ α).trans (cell_unionMap_congr (p := fun τ => b.1 * (a.1 * τ)) _
    (Ψ := rightShape (tensor a b)) (fun _ _ _ _ _ θ => cell_families fun _ =>
      GrayCategories.cell_right_tensor D _ _ (θ _)) α)

/-- Products on the left commute with products on the right. -/
theorem cell_left_right (a b : matrices S D) :
    cell (((left a).map _ _).map (((right b).map x y).map α)) =
      cell (((right b).map _ _).map (((left a).map x y).map α)) :=
  (unionMap_map_map _ _ α).trans ((cell_unionMap_congr (p := fun τ => b.1 * τ * a.1) _
    (Ψ := fun τ => (leftShape a τ).comp (rightShape b (τ * a.1)))
    (fun _ _ _ _ _ θ => cell_families fun _ =>
      GrayCategories.cell_left_right D _ _ (θ _)) α).trans (unionMap_map_map _ _ α).symm)

end

/-- The interchange of two 1-morphisms. -/
def interchange : ∀ {a a' b b' : matrices S D} (F : a ⟶ a') (G : b ⟶ b'),
    ((right b).map a a').obj F ≫ ((left a').map b b').obj G ≅
      ((left a).map b b').obj G ≫ ((right b').map a a').obj F
  | ⟨σ, _⟩, _, _, _, .of f, .of g => (inclusion (shape S D) _ _ _).mapIso
      (familiesIso fun i => D.interchange (f i) (g (σ.1 i)))
  | _, _, _, _, .zero _ _, .of _ => Iso.refl _
  | _, _, _, _, .of _, .zero _ _ => Iso.refl _
  | _, _, _, _, .zero _ _, .zero _ _ => Iso.refl _

section

variable {a a' a'' b b' b'' : matrices S D}

/-- The interchange is natural in the first 1-morphism. -/
theorem interchange_natural_left {F F' : a ⟶ a'} (η : F ⟶ F') (G : b ⟶ b') :
    (((right b).map a a').map η ▷ ((left a').map b b').obj G) ≫ (interchange F' G).hom =
      (interchange F G).hom ≫ (((left a).map b b').obj G ◁ ((right b').map a a').map η) := by
  cases F with
  | zero => cases G <;> cases F' <;> rfl
  | of f =>
    cases G with
    | zero => cases F' <;> rfl
    | of g =>
      cases F' with
      | zero => rfl
      | of f' => exact funext fun i => D.interchange_natural_left (η i) (g _)

/-- The interchange is natural in the second 1-morphism. -/
theorem interchange_natural_right (F : a ⟶ a') {G G' : b ⟶ b'} (θ : G ⟶ G') :
    (((right b).map a a').obj F ◁ ((left a').map b b').map θ) ≫ (interchange F G').hom =
      (interchange F G).hom ≫ (((left a).map b b').map θ ▷ ((right b').map a a').obj F) := by
  cases F with
  | zero => cases G <;> cases G' <;> rfl
  | of f =>
    cases G with
    | zero => cases G' <;> rfl
    | of g =>
      cases G' with
      | zero => rfl
      | of g' => exact funext fun i => D.interchange_natural_right (f i) (θ _)

/-- The interchange respects composition of the first 1-morphisms. -/
theorem interchange_comp_left (F : a ⟶ a') (F' : a' ⟶ a'') (G : b ⟶ b') :
    (interchange (F ≫ F') G).hom = eqToHom (by rw [(right b).map_comp]) ≫ (α_ _ _ _).hom ≫
      (((right b).map a a').obj F ◁ (interchange F' G).hom) ≫ (α_ _ _ _).inv ≫
      ((interchange F G).hom ▷ ((right b').map a' a'').obj F') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [(right b').map_comp]) := by
  cases F with
  | zero => cases F' <;> cases G <;> rfl
  | @of σ x x' f =>
    cases F' with
    | zero => cases G <;> rfl
    | @of _ _ x'' f' =>
      cases G with
      | zero => rfl
      | @of τ y y' g =>
        refine cell_injective ?_
        simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
          eqToHom_trans]
        simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom]
        refine Eq.trans ?_ (cell_inclusion_comp (B := shape S D) (j := τ * σ)
          (x := (tensor ⟨σ, x⟩ ⟨τ, y⟩).2) (y := (tensor ⟨σ, x''⟩ ⟨τ, y'⟩).2)
          (fun i => ((D.right (y (σ.1 i))).map (x i) (x' i)).obj (f i) ◁
            (D.interchange (f' i) (g (σ.1 i))).hom)
          (funext fun i => (Strict.assoc _ _ _).symm)
          (fun i => (D.interchange (f i) (g (σ.1 i))).hom ▷
            ((D.right (y' (σ.1 i))).map (x' i) (x'' i)).obj (f' i)))
        refine cell_inclusion (cell_families_comp _ fun i => ?_)
        rw [cell_whiskerLeft, cell_whiskerRight]
        exact cell_interchange_comp_left D (f i) (f' i) (g _)

/-- The interchange respects composition of the second 1-morphisms. -/
theorem interchange_comp_right (F : a ⟶ a') (G : b ⟶ b') (G' : b' ⟶ b'') :
    (interchange F (G ≫ G')).hom = eqToHom (by rw [(left a').map_comp]) ≫ (α_ _ _ _).inv ≫
      ((interchange F G).hom ▷ ((left a').map b' b'').obj G') ≫ (α_ _ _ _).hom ≫
      (((left a).map b b').obj G ◁ (interchange F G').hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [(left a).map_comp]) := by
  cases F with
  | zero => cases G <;> cases G' <;> rfl
  | @of σ x x' f =>
    cases G with
    | zero => cases G' <;> rfl
    | @of τ y y' g =>
      cases G' with
      | zero => rfl
      | @of _ _ y'' g' =>
        refine cell_injective ?_
        simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
          eqToHom_trans]
        simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom]
        refine Eq.trans ?_ (cell_inclusion_comp (B := shape S D) (j := τ * σ)
          (x := (tensor ⟨σ, x⟩ ⟨τ, y⟩).2) (y := (tensor ⟨σ, x'⟩ ⟨τ, y''⟩).2)
          (fun i => (D.interchange (f i) (g (σ.1 i))).hom ▷
            ((D.left (x' i)).map (y' (σ.1 i)) (y'' (σ.1 i))).obj (g' (σ.1 i)))
          (funext fun i => Strict.assoc _ _ _)
          (fun i => ((D.left (x i)).map (y (σ.1 i)) (y' (σ.1 i))).obj (g (σ.1 i)) ◁
            (D.interchange (f i) (g' (σ.1 i))).hom))
        refine cell_inclusion (cell_families_comp _ fun i => ?_)
        rw [cell_whiskerLeft, cell_whiskerRight]
        exact cell_interchange_comp_right D (f i) (g _) (g' _)

end

section

variable {a a' b b' : matrices S D} (c : matrices S D) (F : a ⟶ a') (G : b ⟶ b')

/-- Products on the left preserve interchanges. -/
theorem cell_left_interchange : cell (((left c).map _ _).map (interchange F G).hom) =
    cell (interchange (((left c).map a a').obj F) G).hom := by
  have h := arr_zeroHom (tensor_assoc c a b).symm (tensor_assoc c a' b').symm
  cases F with
  | zero => cases G <;> exact h
  | of f =>
    cases G with
    | zero => exact h
    | of g => exact cell_inclusion (cell_families fun i =>
        GrayCategories.cell_left_interchange D (c.2 i) (f _) (g _))

/-- Products on the right preserve interchanges. -/
theorem cell_right_interchange : cell (((right c).map _ _).map (interchange F G).hom) =
    cell (interchange F (((right c).map b b').obj G)).hom := by
  have h := arr_zeroHom (tensor_assoc a b c) (tensor_assoc a' b' c)
  cases F with
  | zero => cases G <;> exact h
  | of f =>
    cases G with
    | zero => exact h
    | of g => exact cell_inclusion (cell_families fun i =>
        GrayCategories.cell_right_interchange D (c.2 _) (f i) (g _))

/-- A matrix in the middle may be put on either side of an interchange. -/
theorem cell_middle_interchange : cell (interchange (((right c).map a a').obj F) G).hom =
    cell (interchange F (((left c).map b b').obj G)).hom := by
  have h := arr_zeroHom (tensor_assoc a c b) (tensor_assoc a' c b')
  cases F with
  | zero => cases G <;> exact h
  | of f =>
    cases G with
    | zero => exact h
    | of g => exact cell_inclusion (cell_families fun i =>
        GrayCategories.cell_middle_interchange D (c.2 _) (f i) (g _))

end

end Monomial

open Monomial in
/-- The linear Gray monoid of monomial matrices. -/
def monomialMatrices : LinearGrayCat.{w, u} k (Fin 1) where
  hom _ _ := matrices S D
  unit _ := unit S D
  tensor := tensor
  tensor_assoc := tensor_assoc
  unit_tensor := unit_tensor
  tensor_unit := tensor_unit
  left := left
  right := right
  left_unit x y := heq_functor (unit_tensor x) (unit_tensor y) cell_left_unit
  right_unit x y := heq_functor (tensor_unit x) (tensor_unit y) cell_right_unit
  left_tensor a b x y := heq_functor (tensor_assoc a b x).symm (tensor_assoc a b y).symm
    fun α => Monomial.cell_left_tensor α a b
  right_tensor a b x y := heq_functor (tensor_assoc x a b) (tensor_assoc y a b)
    fun α => Monomial.cell_right_tensor α a b
  left_right a b x y := heq_functor (tensor_assoc a x b).symm (tensor_assoc a y b).symm
    fun α => Monomial.cell_left_right α a b
  interchange := interchange
  interchange_natural_left := interchange_natural_left
  interchange_natural_right F _ _ θ := interchange_natural_right F θ
  interchange_comp_left := interchange_comp_left
  interchange_comp_right := interchange_comp_right
  left_interchange c _ _ _ _ F G := (cell_eq_iff.1 (Monomial.cell_left_interchange c F G)).2.2.2.2
  right_interchange c _ _ _ _ F G := (cell_eq_iff.1 (Monomial.cell_right_interchange c F G)).2.2.2.2
  middle_interchange c _ _ _ _ F G :=
    (cell_eq_iff.1 (Monomial.cell_middle_interchange c F G)).2.2.2.2

/-! ### Strict functors -/

variable {S D} {D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D')

namespace Monomial

/-- The images of the matrices of a given shape under a strict functor. -/
abbrev mapShape (σ : S) : LinearTwoFun (shape S D σ) (shape S D' σ)
    fun a i => Φ.obj i (σ.1 i) (a i) :=
  familiesMap (fun i => i) fun i => Φ.fn i (σ.1 i)

/-- The image of a matrix under a strict functor. -/
abbrev mapObj (a : matrices S D) : matrices S D' := ⟨a.1, fun i => Φ.obj i (a.1.1 i) (a.2 i)⟩

/-- The images of matrices under a strict functor. -/
abbrev map : LinearTwoFun (matrices S D) (matrices S D') (mapObj Φ) := unionMap (mapShape Φ)

/-- Strict functors preserve products of matrices. -/
theorem mapObj_tensor (a b : matrices S D) :
    mapObj Φ (tensor a b) = tensor (mapObj Φ a) (mapObj Φ b) :=
  congrArg (Sigma.mk (b.1 * a.1)) (funext fun _ => Φ.obj_tensor _ _)

variable (a b : matrices S D) {x y : matrices S D} {F G : x ⟶ y} (α : F ⟶ G)

/-- Strict functors preserve products with a matrix on the left. -/
theorem cell_map_left : cell (((map Φ).map _ _).map (((left a).map x y).map α)) =
    cell (((left (mapObj Φ a)).map _ _).map (((map Φ).map x y).map α)) :=
  (unionMap_map_map _ _ α).trans ((cell_unionMap_congr (p := fun τ => τ * a.1) _
    (Ψ := fun τ => (mapShape Φ τ).comp (leftShape (mapObj Φ a) τ))
    (fun _ _ _ _ _ θ => cell_families fun i => cell_fn_left Φ (a.2 i) (θ _)) α).trans
      (unionMap_map_map _ _ α).symm)

/-- Strict functors preserve products with a matrix on the right. -/
theorem cell_map_right : cell (((map Φ).map _ _).map (((right b).map x y).map α)) =
    cell (((right (mapObj Φ b)).map _ _).map (((map Φ).map x y).map α)) :=
  (unionMap_map_map _ _ α).trans ((cell_unionMap_congr (p := fun τ => b.1 * τ) _
    (Ψ := fun τ => (mapShape Φ τ).comp (rightShape (mapObj Φ b) τ))
    (fun τ _ _ _ _ θ => cell_families fun i => cell_fn_right Φ (b.2 (τ.1 i)) (θ _)) α).trans
      (unionMap_map_map _ _ α).symm)

/-- Strict functors preserve interchanges of matrices. -/
theorem cell_map_interchange {a a' b b' : matrices S D} (F : a ⟶ a') (G : b ⟶ b') :
    cell (((map Φ).map _ _).map (interchange F G).hom) =
      cell (interchange (((map Φ).map a a').obj F) (((map Φ).map b b').obj G)).hom := by
  have h := arr_zeroHom (mapObj_tensor Φ a b) (mapObj_tensor Φ a' b')
  cases F with
  | zero => cases G <;> exact h
  | of f =>
    cases G with
    | zero => exact h
    | of g => exact cell_inclusion (cell_families fun i => cell_fn_interchange Φ (f i) (g _))

end Monomial

open Monomial in
/-- The strict functor of monomial matrices given by a strict functor. -/
def monomialMap : monomialMatrices S D ⟶ monomialMatrices S D' where
  obj _ _ := mapObj Φ
  fn _ _ := map Φ
  obj_unit _ := congrArg (Sigma.mk 1) (funext fun i => Φ.obj_unit i)
  obj_tensor := mapObj_tensor Φ
  fn_left a x y := heq_functor (mapObj_tensor Φ a x) (mapObj_tensor Φ a y) (cell_map_left Φ a)
  fn_right b x y := heq_functor (mapObj_tensor Φ x b) (mapObj_tensor Φ y b) (cell_map_right Φ b)
  fn_interchange F G := (cell_eq_iff.1 (cell_map_interchange Φ F G)).2.2.2.2

end FurtherProofs.GrayCategories
