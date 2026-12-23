/-
The monoidal category of a fusion theory.
-/
import Canon.FusionTheory.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The category of a fusion theory

A fusion theory `T` gives a monoidal category `FusionTheory.Obj T`. An object is a family of
finite sets indexed by the labels, read as a finite sum of copies of the labels, and a morphism
is one matrix for each label, the rows indexed by the source. The product of `X` and `Y` has at
`u` the basis `Σ a b, X a × Y b × T.V a b u`, and the associator is given by the F-symbols.

## Main definitions

* `FusionTheory.Obj T`: the objects, with their monoidal category structure.
* `FusionTheory.simpleObj T a`: the simple object of the label `a`.
-/

open CategoryTheory MonoidalCategory
open scoped Kronecker

universe u

namespace Matrix

variable {ι R : Type*} [DecidableEq ι] [Semiring R]
variable {W : ι → Type*} [∀ t, DecidableEq (W t)]

/-- The block matrix with the block `1 ⊗ₖ P t` at `t`. -/
def spread {A B : ι → Type*} (P : ∀ t, Matrix (A t) (B t) R) :
    Matrix (Σ t, W t × A t) (Σ t, W t × B t) R :=
  blockDiagonal' fun t => (1 : Matrix (W t) (W t) R) ⊗ₖ P t

variable {A B C : ι → Type*}

/-- An entry of `spread P` within the block at `t`. -/
theorem spread_apply_self (P : ∀ t, Matrix (A t) (B t) R) (t : ι) (w w' : W t) (a : A t)
    (b : B t) : spread P ⟨t, w, a⟩ ⟨t, w', b⟩ = if w = w' then P t a b else 0 := by
  rw [spread, blockDiagonal'_apply_eq, kronecker_apply, one_apply]
  split_ifs <;> simp

/-- The entries of `spread P` between different blocks vanish. -/
theorem spread_apply_ne (P : ∀ t, Matrix (A t) (B t) R) {t t' : ι} (h : t ≠ t')
    (p : W t × A t) (q : W t' × B t') : spread P ⟨t, p⟩ ⟨t', q⟩ = 0 :=
  blockDiagonal'_apply_ne (fun t => (1 : Matrix (W t) (W t) R) ⊗ₖ P t) p q h

/-- Spreading identity matrices gives the identity matrix. -/
theorem spread_one [∀ t, DecidableEq (A t)] :
    spread (W := W) (fun t => (1 : Matrix (A t) (A t) R)) = 1 := by
  rw [spread]
  simp only [one_kronecker_one]
  exact blockDiagonal'_one

/-- Spreading is multiplicative. -/
theorem spread_mul {R : Type*} [CommSemiring R] [Fintype ι] [∀ t, Fintype (W t)]
    [∀ t, Fintype (B t)] (P : ∀ t, Matrix (A t) (B t) R) (Q : ∀ t, Matrix (B t) (C t) R) :
    spread (W := W) P * spread Q = spread fun t => P t * Q t := by
  rw [spread, spread, ← blockDiagonal'_mul, spread]
  simp only [← mul_kronecker_mul, one_mul]

end Matrix

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M]

/-- An object of the category of a fusion theory: a finite set for each label. -/
structure Obj (T : FusionTheory M) : Type (u + 1) where
  /-- The copies of each label. -/
  carrier : M → Type u
  [fintype : ∀ a, Fintype (carrier a)]
  [decEq : ∀ a, DecidableEq (carrier a)]

variable {T : FusionTheory M}

/-- The carrier of an object at each label is finite. -/
instance instFintypeObjCarrier (X : T.Obj) (a : M) : Fintype (X.carrier a) := X.fintype a

/-- The carrier of an object at each label has decidable equality. -/
instance instDecidableEqObjCarrier (X : T.Obj) (a : M) : DecidableEq (X.carrier a) := X.decEq a

/-- Objects of a fusion theory form a category, with composition by multiplying the matrices. -/
instance : Category T.Obj where
  Hom X Y := ∀ a, Matrix (X.carrier a) (Y.carrier a) ℂ
  id _ _ := 1
  comp f g a := f a * g a
  id_comp f := funext fun a => Matrix.one_mul (f a)
  comp_id f := funext fun a => Matrix.mul_one (f a)
  assoc f g h := funext fun a => Matrix.mul_assoc (f a) (g a) (h a)

/-- Morphisms that agree at every label are equal. -/
@[ext] theorem Obj.hom_ext {X Y : T.Obj} {f g : X ⟶ Y} (h : ∀ a, f a = g a) : f = g := funext h

/-- The identity morphism is the identity matrix at each label. -/
@[simp] theorem Obj.id_apply (X : T.Obj) (a : M) : (𝟙 X : X ⟶ X) a = 1 := rfl

/-- Composition multiplies the matrices at each label. -/
@[simp] theorem Obj.comp_apply {X Y Z : T.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (a : M) :
    (f ≫ g) a = f a * g a := rfl

variable (T) in
/-- The simple object of the label `a`. -/
def simpleObj (a : M) : T.Obj where
  carrier c := {_x : PUnit.{u + 1} // c = a}

/-- The product of two objects. -/
def tensor (X Y : T.Obj) : T.Obj where
  carrier u := Σ t : M × M, (X.carrier t.1 × Y.carrier t.2) × T.V t.1 t.2 u

/-- The product of two morphisms. -/
def tensorMap {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensor X₁ X₂ ⟶ tensor Y₁ Y₂ :=
  fun _ => Matrix.blockDiagonal' fun t => (f t.1 ⊗ₖ g t.2) ⊗ₖ (1 : Matrix _ _ ℂ)

/-- An entry of a product of morphisms within the block of one pair of labels. -/
theorem tensorMap_apply_self {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) {a b u : M}
    (x : X₁.carrier a) (y : X₂.carrier b) (i : T.V a b u) (x' : Y₁.carrier a) (y' : Y₂.carrier b)
    (i' : T.V a b u) : tensorMap f g u ⟨(a, b), (x, y), i⟩ ⟨(a, b), (x', y'), i'⟩ =
      if i = i' then f a x x' * g b y y' else 0 := by
  rw [tensorMap, Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- A product of morphisms vanishes between different pairs of labels. -/
theorem tensorMap_apply_ne {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) {u : M}
    {t t' : M × M} (h : t ≠ t') (p : (X₁.carrier t.1 × X₂.carrier t.2) × T.V t.1 t.2 u)
    (q : (Y₁.carrier t'.1 × Y₂.carrier t'.2) × T.V t'.1 t'.2 u) :
    tensorMap f g u ⟨t, p⟩ ⟨t', q⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun t : M × M => (f t.1 ⊗ₖ g t.2) ⊗ₖ
    (1 : Matrix (T.V t.1 t.2 u) (T.V t.1 t.2 u) ℂ)) p q h

/-- The product of identities is the identity. -/
theorem tensorMap_id (X Y : T.Obj) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) :=
  funext fun u => by
    simp only [tensorMap, Obj.id_apply, Matrix.one_kronecker_one]
    exact Matrix.blockDiagonal'_one

/-- The product of morphisms respects composition. -/
theorem tensorMap_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : T.Obj} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁)
    (g₂ : Y₂ ⟶ Z₂) :
    tensorMap f₁ f₂ ≫ tensorMap g₁ g₂ = tensorMap (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  funext fun u => by
    simp only [tensorMap, Obj.comp_apply]
    exact (Matrix.blockDiagonal'_mul _ _).symm.trans <| by
      simp only [← Matrix.mul_kronecker_mul, one_mul]

/-- The basis of a left-bracketed product of three objects, sorted by the three labels. -/
def leftEquiv (X Y Z : T.Obj) (u : M) : (tensor (tensor X Y) Z).carrier u ≃
    Σ t : M × M × M, (X.carrier t.1 × Y.carrier t.2.1 × Z.carrier t.2.2) ×
      Σ e, T.V t.1 t.2.1 e × T.V e t.2.2 u where
  toFun := fun ⟨(e, c), (⟨(a, b), (x, y), i⟩, z), j⟩ => ⟨(a, b, c), (x, y, z), e, i, j⟩
  invFun := fun ⟨(a, b, c), (x, y, z), e, i, j⟩ => ⟨(e, c), (⟨(a, b), (x, y), i⟩, z), j⟩
  left_inv := fun ⟨(_, _), (⟨(_, _), (_, _), _⟩, _), _⟩ => rfl
  right_inv := fun ⟨(_, _, _), (_, _, _), _, _, _⟩ => rfl

/-- The basis of a right-bracketed product of three objects, sorted by the three labels. -/
def rightEquiv (X Y Z : T.Obj) (u : M) : (tensor X (tensor Y Z)).carrier u ≃
    Σ t : M × M × M, (X.carrier t.1 × Y.carrier t.2.1 × Z.carrier t.2.2) ×
      Σ f, T.V t.1 f u × T.V t.2.1 t.2.2 f where
  toFun := fun ⟨(a, f), (x, ⟨(b, c), (y, z), j⟩), i⟩ => ⟨(a, b, c), (x, y, z), f, i, j⟩
  invFun := fun ⟨(a, b, c), (x, y, z), f, i, j⟩ => ⟨(a, f), (x, ⟨(b, c), (y, z), j⟩), i⟩
  left_inv := fun ⟨(_, _), (_, ⟨(_, _), (_, _), _⟩), _⟩ => rfl
  right_inv := fun ⟨(_, _, _), (_, _, _), _, _, _⟩ => rfl

variable (T) in
/-- The matrix of the associator on the trees with leaves `t` and total label `u`. -/
def treeF (u : M) (t : M × M × M) :
    Matrix (Σ e, T.V t.1 t.2.1 e × T.V e t.2.2 u) (Σ f, T.V t.1 f u × T.V t.2.1 t.2.2 f) ℂ :=
  Matrix.of (T.F t.1 t.2.1 t.2.2 u)

/-- The matrix of F-symbols on trees times its adjoint is the identity. -/
theorem treeF_mul_conjTranspose (u : M) (t : M × M × M) :
    treeF T u t * (treeF T u t).conjTranspose = 1 :=
  Matrix.ext fun l l' => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact T.F_mul_star t.1 t.2.1 t.2.2 u l l'

/-- The adjoint of the matrix of F-symbols on trees times that matrix is the identity. -/
theorem conjTranspose_treeF_mul (u : M) (t : M × M × M) :
    (treeF T u t).conjTranspose * treeF T u t = 1 :=
  Matrix.ext fun r r' => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact T.star_F_mul t.1 t.2.1 t.2.2 u r r'

/-- The associator. -/
def assocIso (X Y Z : T.Obj) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) where
  hom u := (Matrix.spread (treeF T u)).submatrix (leftEquiv X Y Z u) (rightEquiv X Y Z u)
  inv u := (Matrix.spread fun t => (treeF T u t).conjTranspose).submatrix
    (rightEquiv X Y Z u) (leftEquiv X Y Z u)
  hom_inv_id := funext fun u => by
    simp only [Obj.comp_apply, Obj.id_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.spread_mul]
    simp only [treeF_mul_conjTranspose, Matrix.spread_one]
    exact Matrix.submatrix_one_equiv _
  inv_hom_id := funext fun u => by
    simp only [Obj.comp_apply, Obj.id_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.spread_mul]
    simp only [conjTranspose_treeF_mul, Matrix.spread_one]
    exact Matrix.submatrix_one_equiv _

/-- A product bracketed to the left is a block matrix over triples of labels. -/
theorem tensorMap_tensorMap_left {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : X₃ ⟶ Y₃) (u : M) :
    tensorMap (tensorMap f g) h u = (Matrix.blockDiagonal' fun t : M × M × M =>
      (f t.1 ⊗ₖ (g t.2.1 ⊗ₖ h t.2.2)) ⊗ₖ
        (1 : Matrix (Σ e, T.V t.1 t.2.1 e × T.V e t.2.2 u) _ ℂ)).submatrix
          (leftEquiv X₁ X₂ X₃ u) (leftEquiv Y₁ Y₂ Y₃ u) := by
  ext i j
  obtain ⟨⟨⟨a, b, c⟩, ⟨x, y, z⟩, e, v, w⟩, rfl⟩ := (leftEquiv X₁ X₂ X₃ u).symm.surjective i
  obtain ⟨⟨⟨a', b', c'⟩, ⟨x', y', z'⟩, e', v', w'⟩, rfl⟩ :=
    (leftEquiv Y₁ Y₂ Y₃ u).symm.surjective j
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases ht : (a, b, c) = (a', b', c')
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases he : e = e'
    · subst he
      refine (tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_
      refine (if_congr Iff.rfl (congrArg (· * _) (tensorMap_apply_self _ _ _ _ _ _ _ _)) rfl).trans ?_
      split_ifs <;> simp_all [mul_assoc]
    · refine (tensorMap_apply_ne _ _ (fun h => he (congrArg Prod.fst h)) _ _).trans ?_
      simp [he]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ ht]
    by_cases he : (e, c) = (e', c')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine (tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_
      refine (if_congr Iff.rfl (congrArg (· * _)
        (tensorMap_apply_ne _ _ (by simpa using ht) _ _)) rfl).trans ?_
      simp
    · exact tensorMap_apply_ne _ _ he _ _

/-- A product bracketed to the right is a block matrix over triples of labels. -/
theorem tensorMap_tensorMap_right {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : X₃ ⟶ Y₃) (u : M) :
    tensorMap f (tensorMap g h) u = (Matrix.blockDiagonal' fun t : M × M × M =>
      (f t.1 ⊗ₖ (g t.2.1 ⊗ₖ h t.2.2)) ⊗ₖ
        (1 : Matrix (Σ e, T.V t.1 e u × T.V t.2.1 t.2.2 e) _ ℂ)).submatrix
          (rightEquiv X₁ X₂ X₃ u) (rightEquiv Y₁ Y₂ Y₃ u) := by
  ext i j
  obtain ⟨⟨⟨a, b, c⟩, ⟨x, y, z⟩, e, v, w⟩, rfl⟩ := (rightEquiv X₁ X₂ X₃ u).symm.surjective i
  obtain ⟨⟨⟨a', b', c'⟩, ⟨x', y', z'⟩, e', v', w'⟩, rfl⟩ :=
    (rightEquiv Y₁ Y₂ Y₃ u).symm.surjective j
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases ht : (a, b, c) = (a', b', c')
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    rw [Matrix.blockDiagonal'_apply_eq]
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases he : e = e'
    · subst he
      refine (tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_
      refine (if_congr Iff.rfl (congrArg (_ * ·) (tensorMap_apply_self _ _ _ _ _ _ _ _)) rfl).trans ?_
      split_ifs <;> simp_all
    · refine (tensorMap_apply_ne _ _ (fun h => he (congrArg Prod.snd h)) _ _).trans ?_
      simp [he]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ ht]
    by_cases he : (a, e) = (a', e')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine (tensorMap_apply_self _ _ _ _ _ _ _ _).trans ?_
      refine (if_congr Iff.rfl (congrArg (_ * ·)
        (tensorMap_apply_ne _ _ (by simpa using ht) _ _)) rfl).trans ?_
      simp
    · exact tensorMap_apply_ne _ _ he _ _

/-- The associativity isomorphism is natural in its three arguments. -/
theorem assocIso_natural {X₁ Y₁ X₂ Y₂ X₃ Y₃ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) :
    tensorMap (tensorMap f g) h ≫ (assocIso Y₁ Y₂ Y₃).hom =
      (assocIso X₁ X₂ X₃).hom ≫ tensorMap f (tensorMap g h) :=
  funext fun u => by
    simp only [Obj.comp_apply, assocIso, tensorMap_tensorMap_left, tensorMap_tensorMap_right,
      Matrix.submatrix_mul_equiv, Matrix.spread, ← Matrix.blockDiagonal'_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A row of the associator, paired with a function on its columns. -/
theorem assocIso_row {X Y Z : T.Obj} {u a b c : M} (v : X.carrier a × Y.carrier b × Z.carrier c)
    (l : Σ e, T.V a b e × T.V e c u) (φ : (tensor X (tensor Y Z)).carrier u → ℂ) :
    (∑ k, (assocIso X Y Z).hom u ((leftEquiv X Y Z u).symm ⟨(a, b, c), v, l⟩) k * φ k) =
      ∑ r, T.F a b c u l r * φ ((rightEquiv X Y Z u).symm ⟨(a, b, c), v, r⟩) := by
  rw [← (rightEquiv X Y Z u).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single (a, b, c)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_
      simp only [assocIso, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.spread_apply_self]
      rfl
    · intro v' _ hv
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [assocIso, Matrix.spread_apply_self, hv.symm]
    · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [assocIso, Matrix.spread_apply_ne _ ht.symm]
  · simp

/-- A row of a composite that begins with the associator. -/
theorem assocIso_comp_apply {X Y Z W : T.Obj} (g : tensor X (tensor Y Z) ⟶ W) {u a b c : M}
    (v : X.carrier a × Y.carrier b × Z.carrier c) (l : Σ e, T.V a b e × T.V e c u)
    (j : W.carrier u) :
    ((assocIso X Y Z).hom ≫ g) u ((leftEquiv X Y Z u).symm ⟨(a, b, c), v, l⟩) j =
      ∑ r, T.F a b c u l r * g u ((rightEquiv X Y Z u).symm ⟨(a, b, c), v, r⟩) j :=
  Matrix.mul_apply.trans (assocIso_row v l _)

/-- A row of a composite that begins with a morphism in the first factor. -/
theorem tensorMap_id_comp_apply {X Y Z W : T.Obj} (f : X ⟶ Y) (g : tensor Y Z ⟶ W) {u a c : M}
    (x : X.carrier a) (z : Z.carrier c) (i : T.V a c u) (j : W.carrier u) :
    (tensorMap f (𝟙 Z) ≫ g) u ⟨(a, c), (x, z), i⟩ j =
      ∑ y, f a x y * g u ⟨(a, c), (y, z), i⟩ j := by
  refine Matrix.mul_apply.trans ?_
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a, c) ?_ (by simp)).trans ?_)
  · exact fun t _ ht => Finset.sum_eq_zero fun q _ => by
      rw [show tensorMap f (𝟙 Z) u ⟨(a, c), (x, z), i⟩ ⟨t, q⟩ = 0 from
        tensorMap_apply_ne _ _ ht.symm _ _, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => (Finset.sum_eq_single z ?_ (by simp)).trans
    ((Finset.sum_eq_single i ?_ (by simp)).trans ?_)
  · exact fun z' _ hz => Finset.sum_eq_zero fun i' _ => mul_eq_zero_of_left
      ((tensorMap_apply_self f (𝟙 Z) x z i y z' i').trans (by simp [hz.symm])) _
  · exact fun i' _ hi => mul_eq_zero_of_left
      ((tensorMap_apply_self f (𝟙 Z) x z i y z i').trans (if_neg hi.symm)) _
  · exact congrArg (· * _) ((tensorMap_apply_self f (𝟙 Z) x z i y z i).trans (by simp))

/-- A row of a composite that begins with a morphism in the second factor. -/
theorem id_tensorMap_comp_apply {X Y Z W : T.Obj} (f : X ⟶ Y) (g : tensor Z Y ⟶ W) {u a c : M}
    (z : Z.carrier c) (x : X.carrier a) (i : T.V c a u) (j : W.carrier u) :
    (tensorMap (𝟙 Z) f ≫ g) u ⟨(c, a), (z, x), i⟩ j =
      ∑ y, f a x y * g u ⟨(c, a), (z, y), i⟩ j := by
  refine Matrix.mul_apply.trans ?_
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (c, a) ?_ (by simp)).trans ?_)
  · exact fun t _ ht => Finset.sum_eq_zero fun q _ => by
      rw [show tensorMap (𝟙 Z) f u ⟨(c, a), (z, x), i⟩ ⟨t, q⟩ = 0 from
        tensorMap_apply_ne _ _ ht.symm _ _, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => (Finset.sum_eq_single z ?_ (by simp)).trans
    ((Finset.sum_eq_single i ?_ (by simp)).trans ?_)
  · exact fun z' _ hz => Finset.sum_eq_zero fun i' _ => mul_eq_zero_of_left
      ((tensorMap_apply_self (𝟙 Z) f z x i z' y i').trans (by simp [hz.symm])) _
  · exact fun i' _ hi => mul_eq_zero_of_left
      ((tensorMap_apply_self (𝟙 Z) f z x i z y i').trans (if_neg hi.symm)) _
  · exact congrArg (· * _) ((tensorMap_apply_self (𝟙 Z) f z x i z y i).trans (by simp))

/-- The pentagon equation, paired with a function on the trees `x (y (z w))`. -/
theorem sum_pentagon (a b c d u p e : M) (i₁ : T.V a b p) (i₂ : T.V p c e) (i₃ : T.V e d u)
    (φ : ∀ s, T.V a s u → ∀ t, T.V b t s → T.V c d t → ℂ) :
    (∑ R : (Σ r, T.V a r e × T.V b c r), T.F a b c e ⟨p, i₁, i₂⟩ R *
        ∑ S : (Σ s, T.V a s u × T.V R.1 d s), T.F a R.1 d u ⟨e, R.2.1, i₃⟩ S *
          ∑ K : (Σ t, T.V b t S.1 × T.V c d t), T.F b c d S.1 ⟨R.1, R.2.2, S.2.2⟩ K *
            φ S.1 S.2.1 K.1 K.2.1 K.2.2) =
      ∑ R : (Σ t, T.V p t u × T.V c d t), T.F p c d u ⟨e, i₂, i₃⟩ R *
        ∑ S : (Σ s, T.V a s u × T.V b R.1 s), T.F a b R.1 u ⟨p, i₁, R.2.1⟩ S *
          φ S.1 S.2.1 R.1 S.2.2 R.2.2 := by
  refine Eq.trans (b := ∑ R : (Σ r, T.V a r e × T.V b c r), T.F a b c e ⟨p, i₁, i₂⟩ R *
      ∑ s, ∑ a₁ : T.V a s u, ∑ j : T.V R.1 d s, T.F a R.1 d u ⟨e, R.2.1, i₃⟩ ⟨s, a₁, j⟩ *
        ∑ t, ∑ b₁ : T.V b t s, ∑ c₁ : T.V c d t,
          T.F b c d s ⟨R.1, R.2.2, j⟩ ⟨t, b₁, c₁⟩ * φ s a₁ t b₁ c₁) ?_ ?_
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Eq.trans (b := ∑ t, ∑ g : T.V p t u, ∑ c₁ : T.V c d t, T.F p c d u ⟨e, i₂, i₃⟩ ⟨t, g, c₁⟩ *
      ∑ s, ∑ a₁ : T.V a s u, ∑ b₁ : T.V b t s,
        T.F a b t u ⟨p, i₁, g⟩ ⟨s, a₁, b₁⟩ * φ s a₁ t b₁ c₁) ?_ ?_
  swap
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, ← mul_assoc]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  conv_lhs => enter [2, r, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, t, 2, g]; rw [Finset.sum_comm]
  conv_rhs => enter [2, t]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => enter [2, r, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, t, 2, g]; rw [Finset.sum_comm]
  conv_rhs => enter [2, t]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  conv_lhs => enter [2, r, 2, h, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => enter [2, r, 2, h, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, g]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  conv_lhs => enter [2, r, 2, h, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  simp only [← Finset.sum_mul]
  exact congrArg (· * _) (T.pentagon a b c d u p e s t i₁ i₂ i₃ a₁ b₁ c₁).symm


/-- The associativity isomorphism satisfies the pentagon. -/
theorem assocIso_pentagon (X Y Z W : T.Obj) :
    tensorMap (assocIso X Y Z).hom (𝟙 W) ≫ (assocIso X (tensor Y Z) W).hom ≫
        tensorMap (𝟙 X) (assocIso Y Z W).hom =
      (assocIso (tensor X Y) Z W).hom ≫ (assocIso X Y (tensor Z W)).hom := by
  rw [← Category.comp_id (tensorMap (𝟙 X) _), ← Category.comp_id (assocIso X Y (tensor Z W)).hom]
  ext u i j
  obtain ⟨⟨⟨e, d⟩, ⟨⟨⟨p, c⟩, ⟨⟨⟨a, b⟩, ⟨x, y⟩, i₁⟩, z⟩, i₂⟩, w⟩, i₃⟩, rfl⟩ : ∃ k, k = i := ⟨i, rfl⟩
  obtain ⟨⟨⟨a', q⟩, ⟨x', ⟨⟨b', r⟩, ⟨y', ⟨⟨c', d'⟩, ⟨z', w'⟩, j₁⟩⟩, j₂⟩⟩, j₃⟩, rfl⟩ :
    ∃ k, k = j := ⟨j, rfl⟩
  refine (tensorMap_id_comp_apply _ _ _ _ _ _).trans ?_
  refine (assocIso_row (x, y, z) ⟨p, i₁, i₂⟩ _).trans ?_
  refine (Finset.sum_congr rfl fun (R : Σ r, T.V a r e × T.V b c r) _ => congrArg (_ * ·)
    ((assocIso_comp_apply (X := X) (Y := tensor Y Z) (Z := W) _ (x, ⟨(b, c), (y, z), R.2.2⟩, w) ⟨e, R.2.1, i₃⟩ _).trans
      (Finset.sum_congr rfl fun (S : Σ s, T.V a s u × T.V R.1 d s) _ => congrArg (_ * ·)
        ((id_tensorMap_comp_apply _ _ _ _ _ _).trans
          (assocIso_row (y, z, w) ⟨R.1, R.2.2, S.2.2⟩ _))))).trans ?_
  refine Eq.trans ?_ ((assocIso_comp_apply (X := tensor X Y) (Y := Z) (Z := W) _ (⟨(a, b), (x, y), i₁⟩, z, w) ⟨e, i₂, i₃⟩ _).trans
    (Finset.sum_congr rfl fun (R : Σ t, T.V p t u × T.V c d t) _ => congrArg (_ * ·)
      (assocIso_comp_apply (X := X) (Y := Y) (Z := tensor Z W) _ (x, y, ⟨(c, d), (z, w), R.2.2⟩) ⟨p, i₁, R.2.1⟩ _))).symm
  exact sum_pentagon a b c d u p e i₁ i₂ i₃ fun s a₁ t b₁ c₁ =>
    (𝟙 _ : tensor X (tensor Y (tensor Z W)) ⟶ _) u
      ⟨(a, s), (x, ⟨(b, t), (y, ⟨(c, d), (z, w), c₁⟩), b₁⟩), a₁⟩ _

/-- The row of the F-move with the vacuum in the middle has one nonzero entry. -/
theorem F_one_middle (a c u : M) (ψ : T.V a c u) (r : Σ f, T.V a f u × T.V T.one c f) :
    T.F a T.one c u ⟨a, T.unitL a, ψ⟩ r = if r = ⟨c, ψ, T.unitR c⟩ then 1 else 0 := by
  split_ifs with h
  · exact h ▸ T.triangle a c u ψ
  · have hsum := T.F_mul_star a T.one c u ⟨a, T.unitL a, ψ⟩ ⟨a, T.unitL a, ψ⟩
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨c, ψ, T.unitR c⟩), T.triangle,
      star_one, one_mul, add_eq_left] at hsum
    have h0 := congrArg Complex.re hsum
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re,
      Complex.zero_re] at h0
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Complex.normSq_nonneg _).1 h0 r (Finset.mem_erase.2 ⟨h, Finset.mem_univ r⟩))

/-- The product with the unit on the left has the same basis. -/
def leftUnitEquiv (X : T.Obj) (u : M) : (tensor (simpleObj T T.one) X).carrier u ≃ X.carrier u where
  toFun := fun ⟨(_, b), (⟨_, h⟩, x), i⟩ => (T.vacuum_left b u (h ▸ i)) ▸ x
  invFun x := ⟨(T.one, u), (⟨PUnit.unit, rfl⟩, x), T.unitR u⟩
  left_inv := fun ⟨(a, b), (⟨⟨⟩, h⟩, x), i⟩ => by
    revert h
    rintro (rfl : a = T.one)
    obtain rfl := T.vacuum_left b u i
    obtain rfl := T.unitR_unique b i
    rfl
  right_inv _ := rfl

/-- The product with the unit on the right has the same basis. -/
def rightUnitEquiv (X : T.Obj) (u : M) : (tensor X (simpleObj T T.one)).carrier u ≃ X.carrier u where
  toFun := fun ⟨(a, _), (x, ⟨_, h⟩), i⟩ => (T.vacuum_right a u (h ▸ i)) ▸ x
  invFun x := ⟨(u, T.one), (x, ⟨PUnit.unit, rfl⟩), T.unitL u⟩
  left_inv := fun ⟨(a, b), (x, ⟨⟨⟩, h⟩), i⟩ => by
    revert h
    rintro (rfl : b = T.one)
    obtain rfl := T.vacuum_right a u i
    obtain rfl := T.unitL_unique a i
    rfl
  right_inv _ := rfl

/-- The isomorphism of two objects given by bijections of their bases. -/
def isoOfEquiv {X Y : T.Obj} (e : ∀ u, X.carrier u ≃ Y.carrier u) : X ≅ Y where
  hom u := (1 : Matrix (Y.carrier u) (Y.carrier u) ℂ).submatrix (e u) id
  inv u := (1 : Matrix (Y.carrier u) (Y.carrier u) ℂ).submatrix id (e u)
  hom_inv_id := funext fun u => by
    simp only [Obj.comp_apply, Obj.id_apply]
    exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans
      ((congrArg (fun A => Matrix.submatrix A _ _) (Matrix.mul_one 1)).trans
        (Matrix.submatrix_one_equiv _))
  inv_hom_id := funext fun u => by
    simp only [Obj.comp_apply, Obj.id_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]

/-- The entries of the morphism of a family of bijections are those of a permutation matrix. -/
theorem isoOfEquiv_hom_apply {X Y : T.Obj} (e : ∀ u, X.carrier u ≃ Y.carrier u) {u : M}
    (i : X.carrier u) (j : Y.carrier u) : (isoOfEquiv e).hom u i j = if e u i = j then 1 else 0 :=
  Matrix.one_apply

/-- Composing with the morphism of a bijection on the right relabels the columns. -/
theorem comp_isoOfEquiv_apply {W X Y : T.Obj} (f : W ⟶ X) (e : ∀ u, X.carrier u ≃ Y.carrier u)
    {u : M} (i : W.carrier u) (j : Y.carrier u) :
    (f ≫ (isoOfEquiv e).hom) u i j = f u i ((e u).symm j) :=
  Matrix.mul_apply.trans ((Finset.sum_eq_single ((e u).symm j)
    (fun k _ hk => mul_eq_zero_of_right _ ((isoOfEquiv_hom_apply e k j).trans
      (if_neg fun h => hk ((e u).eq_symm_apply.2 h)))) (by simp)).trans
    (by rw [isoOfEquiv_hom_apply, if_pos ((e u).apply_symm_apply j), mul_one]))

/-- Composing with the morphism of a bijection on the left relabels the rows. -/
theorem isoOfEquiv_comp_apply {W X Y : T.Obj} (e : ∀ u, X.carrier u ≃ Y.carrier u) (f : Y ⟶ W)
    {u : M} (i : X.carrier u) (j : W.carrier u) :
    ((isoOfEquiv e).hom ≫ f) u i j = f u (e u i) j :=
  Matrix.mul_apply.trans ((Finset.sum_eq_single (e u i)
    (fun k _ hk => mul_eq_zero_of_left ((isoOfEquiv_hom_apply e i k).trans (if_neg (Ne.symm hk))) _)
    (by simp)).trans (by rw [isoOfEquiv_hom_apply, if_pos rfl, one_mul]))

/-- The left unit isomorphism is natural. -/
theorem leftUnit_natural {X Y : T.Obj} (f : X ⟶ Y) :
    tensorMap (𝟙 (simpleObj T T.one)) f ≫ (isoOfEquiv (leftUnitEquiv Y)).hom =
      (isoOfEquiv (leftUnitEquiv X)).hom ≫ f := by
  ext u i j
  obtain ⟨x, rfl⟩ := (leftUnitEquiv X u).symm.surjective i
  rw [comp_isoOfEquiv_apply, isoOfEquiv_comp_apply, Equiv.apply_symm_apply]
  exact (tensorMap_apply_self (𝟙 (simpleObj T T.one)) f ⟨PUnit.unit, rfl⟩ x (T.unitR u)
    ⟨PUnit.unit, rfl⟩ j (T.unitR u)).trans (by
      rw [if_pos rfl]
      exact (congrArg (· * f u x j) (Matrix.one_apply_eq _)).trans (one_mul _))

/-- The right unit isomorphism is natural. -/
theorem rightUnit_natural {X Y : T.Obj} (f : X ⟶ Y) :
    tensorMap f (𝟙 (simpleObj T T.one)) ≫ (isoOfEquiv (rightUnitEquiv Y)).hom =
      (isoOfEquiv (rightUnitEquiv X)).hom ≫ f := by
  ext u i j
  obtain ⟨x, rfl⟩ := (rightUnitEquiv X u).symm.surjective i
  rw [comp_isoOfEquiv_apply, isoOfEquiv_comp_apply, Equiv.apply_symm_apply]
  exact (tensorMap_apply_self f (𝟙 (simpleObj T T.one)) x ⟨PUnit.unit, rfl⟩ (T.unitL u)
    j ⟨PUnit.unit, rfl⟩ (T.unitL u)).trans (by
      rw [if_pos rfl]
      exact (congrArg (f u x j * ·) (Matrix.one_apply_eq _)).trans (mul_one _))

/-- The associativity and unit isomorphisms satisfy the triangle. -/
theorem assocIso_triangle (X Y : T.Obj) :
    (assocIso X (simpleObj T T.one) Y).hom ≫
        tensorMap (𝟙 X) (isoOfEquiv (leftUnitEquiv Y)).hom =
      tensorMap (isoOfEquiv (rightUnitEquiv X)).hom (𝟙 Y) := by
  rw [← Category.comp_id (tensorMap (𝟙 X) _),
    ← Category.comp_id (tensorMap (isoOfEquiv (rightUnitEquiv X)).hom (𝟙 Y))]
  ext u i j
  obtain ⟨⟨e, c⟩, ⟨p, y⟩, ψ⟩ := i
  obtain ⟨x, rfl⟩ := (rightUnitEquiv X e).symm.surjective p
  refine (assocIso_comp_apply (X := X) (Y := simpleObj T T.one) (Z := Y) _ (a := e) (b := T.one) (c := c)
    (x, ⟨PUnit.unit, rfl⟩, y) ⟨e, T.unitL e, ψ⟩ j).trans ?_
  refine Eq.trans ?_ (tensorMap_id_comp_apply _ _ _ y ψ j).symm
  refine (Finset.sum_eq_single ⟨c, ψ, T.unitR c⟩ (fun r _ hr => by
    rw [F_one_middle, if_neg hr, zero_mul]) (by simp)).trans ?_
  rw [F_one_middle, if_pos rfl, one_mul]
  refine (id_tensorMap_comp_apply _ _ x _ ψ j).trans ?_
  simp only [isoOfEquiv_hom_apply]
  refine (Finset.sum_eq_single y (fun k _ hk => mul_eq_zero_of_left (if_neg (Ne.symm hk)) _)
    (by simp)).trans (Eq.trans ?_ (Finset.sum_eq_single x
      (fun k _ hk => mul_eq_zero_of_left (if_neg (Ne.symm hk)) _) (by simp)).symm)
  exact congrArg (· * _) (((isoOfEquiv_hom_apply _ _ _).trans (if_pos rfl)).trans
    (if_pos ((rightUnitEquiv X e).apply_symm_apply x)).symm)

/-- The product, associator and unit isomorphisms of the objects of a fusion theory. -/
noncomputable instance : MonoidalCategoryStruct T.Obj where
  tensorObj := tensor
  tensorUnit := simpleObj T T.one
  tensorHom f g := tensorMap f g
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  associator := assocIso
  leftUnitor X := isoOfEquiv (leftUnitEquiv X)
  rightUnitor X := isoOfEquiv (rightUnitEquiv X)

/-- The objects of a fusion theory form a monoidal category. -/
noncomputable instance : MonoidalCategory T.Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorMap_id)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorMap_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f g h => assocIso_natural f g h)
    (leftUnitor_naturality := fun f => leftUnit_natural f)
    (rightUnitor_naturality := fun f => rightUnit_natural f)
    (pentagon := assocIso_pentagon)
    (triangle := assocIso_triangle)

end FusionTheory
