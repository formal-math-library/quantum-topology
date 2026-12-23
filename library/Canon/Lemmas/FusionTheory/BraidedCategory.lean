/-
The braided category of a braided fusion theory.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braided category of a braided fusion theory

A braiding `B` of a fusion theory `T` gives a braiding of the monoidal category `T.Obj`: the
exchange of two objects acts by the matrices `B.R` on the splittings and permutes the copies.

## Main definitions

* `FusionTheory.exchange`: the exchange of two objects given by a family of matrices.
* `FusionTheory.Braiding.braidedCategory`: the braided category.
-/

open CategoryTheory MonoidalCategory
open scoped Kronecker

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The exchange of two objects given by matrices `R` on the splittings. -/
def exchange (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) (X Y : T.Obj) :
    tensor X Y ⟶ tensor Y X :=
  fun u => (Matrix.spread fun t : M × M => R t.1 t.2 u).submatrix id
    fun ⟨(b, a), (y, x), i⟩ => ⟨(a, b), (x, y), i⟩

/-- The entries of `exchange R` between two pairs of labels, as entries of a block matrix of `R`. -/
theorem exchange_apply (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) {X Y : T.Obj}
    {u a b a' b' : M} (x : X.carrier a) (y : Y.carrier b) (i : T.V a b u) (x' : X.carrier a')
    (y' : Y.carrier b') (i' : T.V b' a' u) :
    exchange R X Y u ⟨(a, b), (x, y), i⟩ ⟨(b', a'), (y', x'), i'⟩ =
      Matrix.spread (W := fun t : M × M => X.carrier t.1 × Y.carrier t.2)
        (fun t : M × M => R t.1 t.2 u) ⟨(a, b), (x, y), i⟩ ⟨(a', b'), (x', y'), i'⟩ :=
  rfl

/-- A row of the exchange, paired with a function on its columns. -/
theorem exchange_row (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) {X Y : T.Obj} {u a b : M}
    (x : X.carrier a) (y : Y.carrier b) (i : T.V a b u) (φ : (tensor Y X).carrier u → ℂ) :
    (∑ k, exchange R X Y u ⟨(a, b), (x, y), i⟩ k * φ k) =
      ∑ i', R a b u i i' * φ ⟨(b, a), (y, x), i'⟩ := by
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (b, a) ?_ (by simp)).trans ?_)
  · rintro ⟨b', a'⟩ _ ht
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨y', x'⟩, i'⟩ _
    refine mul_eq_zero_of_left ((exchange_apply R x y i x' y' i').trans ?_) _
    exact Matrix.spread_apply_ne _ (fun h => ht (congrArg Prod.swap h).symm) _ _
  refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single (y, x) ?_ (by simp)).trans ?_)
  · rintro ⟨y', x'⟩ _ ht
    refine Finset.sum_eq_zero fun i' _ =>
      mul_eq_zero_of_left ((exchange_apply R x y i x' y' i').trans ?_) _
    exact (Matrix.spread_apply_self _ _ _ _ _ _).trans
      (if_neg fun h => ht (congrArg Prod.swap h).symm)
  exact Finset.sum_congr rfl fun i' _ => congrArg (· * _)
    ((exchange_apply R x y i x y i').trans
      ((Matrix.spread_apply_self _ _ _ _ _ _).trans (if_pos rfl)))

/-- A composite after `exchange R` is computed by contracting with `R` at the swapped labels. -/
theorem exchange_comp_apply (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) {X Y W : T.Obj}
    (g : tensor Y X ⟶ W) {u a b : M} (x : X.carrier a) (y : Y.carrier b) (i : T.V a b u)
    (j : W.carrier u) :
    (exchange R X Y ≫ g) u ⟨(a, b), (x, y), i⟩ j =
      ∑ i', R a b u i i' * g u ⟨(b, a), (y, x), i'⟩ j :=
  Matrix.mul_apply.trans (exchange_row R x y i _)

/-- The exchange is natural in its second argument. -/
theorem exchange_natural_right (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) (X : T.Obj)
    {Y Z : T.Obj} (f : Y ⟶ Z) :
    tensorMap (𝟙 X) f ≫ exchange R X Z = exchange R X Y ≫ tensorMap f (𝟙 X) := by
  rw [← Category.comp_id (exchange R X Z), ← Category.comp_id (tensorMap f (𝟙 X))]
  ext u ⟨⟨a, b⟩, ⟨x, y⟩, i⟩ j
  refine (id_tensorMap_comp_apply f _ x y i j).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun z _ =>
    (congrArg (_ * ·) (exchange_comp_apply R _ x z i j)).trans (Finset.mul_sum _ _ _)) ?_
  refine Eq.trans ?_ ((exchange_comp_apply R _ x y i j).trans (Finset.sum_congr rfl fun i' _ =>
    (congrArg (_ * ·) (tensorMap_id_comp_apply f _ y x i' j)).trans (Finset.mul_sum _ _ _))).symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- The exchange is natural in its first argument. -/
theorem exchange_natural_left (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) {X Y : T.Obj}
    (f : X ⟶ Y) (Z : T.Obj) :
    tensorMap f (𝟙 Z) ≫ exchange R Y Z = exchange R X Z ≫ tensorMap (𝟙 Z) f := by
  rw [← Category.comp_id (exchange R Y Z), ← Category.comp_id (tensorMap (𝟙 Z) f)]
  ext u ⟨⟨a, b⟩, ⟨x, z⟩, i⟩ j
  refine (tensorMap_id_comp_apply f _ x z i j).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun y _ =>
    (congrArg (_ * ·) (exchange_comp_apply R _ y z i j)).trans (Finset.mul_sum _ _ _)) ?_
  refine Eq.trans ?_ ((exchange_comp_apply R _ x z i j).trans (Finset.sum_congr rfl fun i' _ =>
    (congrArg (_ * ·) (id_tensorMap_comp_apply f _ z x i' j)).trans (Finset.mul_sum _ _ _))).symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- The hexagon equation, as a property of a family of exchange matrices. -/
def SatisfiesHexagon (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ) : Prop :=
  ∀ (x y z u p q : M) (i : T.V x y p) (j : T.V p z u) (k : T.V y q u) (l : T.V z x q),
    ∑ i' : T.V y x p, ∑ m : T.V x z q,
        R x y p i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * R x z q m l =
      ∑ r : M, ∑ g : T.V x r u, ∑ h : T.V y z r, ∑ g' : T.V r x u,
        T.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * R x r u g g' * T.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩

/-- The hexagon equations of `R` give the hexagon for the exchange of arbitrary objects. -/
theorem exchange_hexagon {R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ}
    (hR : SatisfiesHexagon R) (X Y Z : T.Obj) :
    (assocIso X Y Z).hom ≫ exchange R X (tensor Y Z) ≫ (assocIso Y Z X).hom =
      tensorMap (exchange R X Y) (𝟙 Z) ≫ (assocIso Y X Z).hom ≫
        tensorMap (𝟙 Y) (exchange R X Z) := by
  rw [← Category.comp_id (assocIso Y Z X).hom, ← Category.comp_id (tensorMap (𝟙 Y) _)]
  ext u ⟨⟨p, c⟩, ⟨⟨⟨a, b⟩, ⟨x, y⟩, i⟩, z⟩, j⟩ w
  refine ((assocIso_comp_apply (X := X) (Y := Y) (Z := Z) _ (x, y, z) ⟨p, i, j⟩ w).trans
    (Finset.sum_congr rfl fun (A : Σ r, T.V a r u × T.V b c r) _ => congrArg (_ * ·)
      ((exchange_comp_apply R _ (X := X) (Y := tensor Y Z) x ⟨(b, c), (y, z), A.2.2⟩ A.2.1 w).trans
        (Finset.sum_congr rfl fun g' _ => congrArg (_ * ·)
          (assocIso_comp_apply (X := Y) (Y := Z) (Z := X) _ (y, z, x) ⟨A.1, A.2.2, g'⟩ w))))).trans
    ?_
  refine Eq.trans ?_ ((tensorMap_id_comp_apply (exchange R X Y) _
    (⟨(a, b), (x, y), i⟩ : (tensor X Y).carrier p) z j w).trans
      ((exchange_row R x y i _).trans (Finset.sum_congr rfl fun i' _ => congrArg (_ * ·)
        ((assocIso_comp_apply (X := Y) (Y := X) (Z := Z) _ (y, x, z) ⟨p, i', j⟩ w).trans
          (Finset.sum_congr rfl fun (S : Σ q, T.V b q u × T.V a c q) _ => congrArg (_ * ·)
            ((id_tensorMap_comp_apply (exchange R X Z) _ y
              (⟨(a, c), (x, z), S.2.2⟩ : (tensor X Z).carrier S.1) S.2.1 w).trans
                (exchange_row R x z S.2.2 _))))))).symm
  generalize hφ : (fun q k l => (𝟙 _ : tensor Y (tensor Z X) ⟶ _) u
    ((rightEquiv Y Z X u).symm ⟨(b, c, a), (y, z, x), q, k, l⟩) w) = φ
  calc _ = ∑ r, ∑ g : T.V a r u, ∑ h : T.V b c r, T.F a b c u ⟨p, i, j⟩ ⟨r, g, h⟩ *
        ∑ g' : T.V r a u, R a r u g g' * ∑ q, ∑ k : T.V b q u, ∑ l : T.V c a q,
          T.F b c a u ⟨r, h, g'⟩ ⟨q, k, l⟩ * φ q k l := by
        subst hφ; simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    _ = ∑ q, ∑ k : T.V b q u, ∑ l : T.V c a q, (∑ i' : T.V b a p, ∑ m : T.V a c q,
        R a b p i i' * T.F b a c u ⟨p, i', j⟩ ⟨q, k, m⟩ * R a c q m l) * φ q k l := by
      simp only [Finset.mul_sum, ← mul_assoc]
      conv_lhs => enter [2, r, 2, g, 2, h]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r, 2, g]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      conv_lhs => enter [2, r, 2, g, 2, h]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r, 2, g]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => enter [2, r, 2, g, 2, h]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r, 2, g]; rw [Finset.sum_comm]
      conv_lhs => enter [2, r]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hR]
      simp only [Finset.sum_mul]
    _ = ∑ i' : T.V b a p, R a b p i i' * ∑ q, ∑ k : T.V b q u, ∑ m : T.V a c q,
        T.F b a c u ⟨p, i', j⟩ ⟨q, k, m⟩ * ∑ l : T.V c a q, R a c q m l * φ q k l := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      conv_lhs => enter [2, q, 2, k]; rw [Finset.sum_comm]
      conv_lhs => enter [2, q]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    _ = _ := by
        subst hφ; simp only [Fintype.sum_sigma, Fintype.sum_prod_type]; rfl

/-- The clockwise exchange matrices of a braiding. -/
noncomputable def Braiding.clockwise (B : T.Braiding) (a b c : M) :
    Matrix (T.V a b c) (T.V b a c) ℂ :=
  (B.R b a c).conjTranspose

/-- If `S` inverts `R` then the exchange by `S` inverts the exchange by `R`. -/
theorem exchange_comp_exchange {R S : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ}
    (h : ∀ a b c, R a b c * S b a c = 1) (X Y : T.Obj) :
    exchange R X Y ≫ exchange S Y X = 𝟙 (tensor X Y) := by
  rw [← Category.comp_id (exchange S Y X)]
  ext u ⟨⟨a, b⟩, ⟨x, y⟩, i⟩ w
  refine ((exchange_comp_apply R _ x y i w).trans (Finset.sum_congr rfl fun i' _ =>
    (congrArg (_ * ·) (exchange_comp_apply S _ y x i' w)).trans (Finset.mul_sum _ _ _))).trans ?_
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i'' _ => (Finset.sum_congr rfl fun i' _ =>
    (mul_assoc _ _ _).symm).trans ((Finset.sum_mul _ _ _).symm.trans
      (congrArg (· * _) (Matrix.mul_apply.symm.trans (congrFun (congrFun (h a b u) i) i''))))) ?_
  exact (Finset.sum_eq_single i (fun k _ hk => mul_eq_zero_of_left (Matrix.one_apply_ne hk.symm) _)
    (by simp)).trans ((congrArg (· * _) (Matrix.one_apply_eq i)).trans (one_mul _))

/-- The braiding isomorphism of two objects. -/
noncomputable def Braiding.braidIso (B : T.Braiding) (X Y : T.Obj) : tensor X Y ≅ tensor Y X where
  hom := exchange B.R X Y
  inv := exchange B.clockwise Y X
  hom_inv_id := exchange_comp_exchange (fun a b c => B.R_mul_conjTranspose a b c) X Y
  inv_hom_id := exchange_comp_exchange (fun a b c => B.conjTranspose_mul_R b a c) Y X

/-- The exchange of a braiding satisfies the second hexagon as well. -/
theorem Braiding.hexagon_reverse (B : T.Braiding) (X Y Z : T.Obj) :
    (assocIso X Y Z).inv ≫ exchange B.R (tensor X Y) Z ≫ (assocIso Z X Y).inv =
      tensorMap (𝟙 X) (exchange B.R Y Z) ≫ (assocIso X Z Y).inv ≫
        tensorMap (exchange B.R X Z) (𝟙 Y) := by
  let e : tensor X (tensor Y Z) ≅ tensor (tensor Z X) Y :=
    (assocIso X Y Z).symm ≪≫ B.braidIso (tensor X Y) Z ≪≫ (assocIso Z X Y).symm
  let e' : tensor X (tensor Y Z) ≅ tensor (tensor Z X) Y :=
    whiskerLeftIso X (B.braidIso Y Z) ≪≫ (assocIso X Z Y).symm ≪≫
      whiskerRightIso (B.braidIso X Z) Y
  have h : e.inv = e'.inv := by
    change ((assocIso Z X Y).hom ≫ exchange B.clockwise Z (tensor X Y)) ≫ (assocIso X Y Z).hom =
      (tensorMap (exchange B.clockwise Z X) (𝟙 Y) ≫ (assocIso X Z Y).hom) ≫
        tensorMap (𝟙 X) (exchange B.clockwise Z Y)
    rw [Category.assoc, Category.assoc]
    exact exchange_hexagon B.hexagon_clockwise Z X Y
  exact congrArg Iso.hom (Iso.ext_inv h : e = e')

/-- The braided category of a braided fusion theory. -/
@[reducible]
noncomputable def Braiding.braidedCategory (B : T.Braiding) : BraidedCategory T.Obj where
  braiding := B.braidIso
  braiding_naturality_right X _ _ f := exchange_natural_right B.R X f
  braiding_naturality_left f Z := exchange_natural_left B.R f Z
  hexagon_forward := exchange_hexagon B.hexagon
  hexagon_reverse := B.hexagon_reverse

end FusionTheory
