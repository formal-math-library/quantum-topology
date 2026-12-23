/-
Finite free graded modules with homogeneous bases, and their copowers.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite free graded modules with homogeneous bases

The graded category of finite free graded modules over a commutative ring, each given by the degrees
of a homogeneous basis. The morphisms are all linear maps, written as matrices, and a matrix has
degree `s` when its entries lie between basis vectors whose degrees differ by `s`.

Over an algebra `R` over a field `k`, degrees `g V i` for the vectors of a chosen basis of each
finite-dimensional space `V` over `k` make `V` a graded space; tensoring with it is a functor of `V`
and of the graded module acted on.

## Main definitions

* `FurtherTheory.BasedGradedModule R`: the category, with its grading.
* `FurtherTheory.BasedGradedModule.tensor g`: tensoring with a space whose basis has degrees `g`.
* `FurtherTheory.BasedGradedModule.twistedTensor σ g`: tensoring, and then an endomorphism of the
  algebra applied to all entries.

## Main results

* `FurtherTheory.BasedGradedModule.exists_shifts`: the tensor product of `V` and `X` is the sum of
  the shifts of `X` by the degrees of `V`.
-/

open CategoryTheory Matrix Kronecker

universe w v

namespace FurtherTheory

/-- A finite free graded module with a homogeneous basis. -/
structure BasedGradedModule (R : Type v) where
  /-- The set that labels the basis. -/
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  /-- The degrees of the basis vectors. -/
  deg : ι → ℤ

namespace BasedGradedModule

variable {R : Type v} [CommRing R]

instance (X : BasedGradedModule R) : Fintype X.ι :=
  X.fintype

instance (X : BasedGradedModule R) : DecidableEq X.ι :=
  X.decidableEq

/-- The morphisms are the linear maps, as matrices with a row for each basis vector of the
source. -/
instance : Category.{v} (BasedGradedModule R) where
  Hom X Y := Matrix X.ι Y.ι R
  id _ := 1
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance : Preadditive (BasedGradedModule R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι R))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

instance {k : Type w} [CommRing k] [Algebra k R] : Linear k (BasedGradedModule R) where
  homModule X Y := inferInstanceAs (Module k (Matrix X.ι Y.ι R))
  smul_comp _ _ _ r f g := Matrix.smul_mul r f g
  comp_smul _ _ _ f r g := Matrix.mul_smul f r g

section Grading

variable (X Y : BasedGradedModule R)

/-- The matrices of degree `s`: an entry is zero unless the degrees of its basis vectors differ by
`s`. -/
def homDegree (s : ℤ) : AddSubgroup (Matrix X.ι Y.ι R) where
  carrier := {f | ∀ i j, Y.deg j - X.deg i ≠ s → f i j = 0}
  add_mem' {f g} hf hg i j h := by rw [Matrix.add_apply, hf i j h, hg i j h, add_zero]
  zero_mem' _ _ _ := rfl
  neg_mem' {f} hf i j h := by rw [Matrix.neg_apply, hf i j h, neg_zero]

/-- The part of degree `s` of a matrix. -/
def part (s : ℤ) : Matrix X.ι Y.ι R →+ Matrix X.ι Y.ι R where
  toFun f := Matrix.of fun i j => if Y.deg j - X.deg i = s then f i j else 0
  map_zero' := by ext; simp
  map_add' f g := by ext; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

variable {X Y}

theorem part_apply (s : ℤ) (f : Matrix X.ι Y.ι R) (i : X.ι) (j : Y.ι) :
    part X Y s f i j = if Y.deg j - X.deg i = s then f i j else 0 :=
  rfl

theorem part_mem (s : ℤ) (f : Matrix X.ι Y.ι R) : part X Y s f ∈ homDegree X Y s :=
  fun _ _ h => if_neg h

theorem part_of_mem {s t : ℤ} {f : Matrix X.ι Y.ι R} (hf : f ∈ homDegree X Y s) :
    part X Y t f = if s = t then f else 0 := by
  ext i j
  rw [part_apply]
  split_ifs with h h' h'
  · rfl
  · exact hf i j fun hs => h' (hs ▸ h)
  · exact (hf i j fun hs => h (hs.trans h')).symm
  · rfl

variable (X Y) in
theorem isInternal_homDegree : DirectSum.IsInternal (homDegree X Y) := by
  have hpart : ∀ (x : DirectSum ℤ fun s => homDegree X Y s) (t : ℤ),
      (x t : Matrix X.ι Y.ι R) = part X Y t (DirectSum.coeAddMonoidHom _ x) := fun x t => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of s y =>
      rw [DirectSum.coeAddMonoidHom_of, part_of_mem y.2]
      by_cases h : s = t
      · subst h; rw [DirectSum.of_eq_same, if_pos rfl]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), if_neg h]; rfl
    | add x y hx hy => rw [DirectSum.add_apply, AddSubgroup.coe_add, hx, hy, map_add, map_add]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun t => Subtype.ext ?_,
    fun f => ?_⟩
  · rw [hpart, hx, map_zero]; rfl
  · let S : Finset ℤ := Finset.univ.image fun p : X.ι × Y.ι => Y.deg p.2 - X.deg p.1
    refine ⟨∑ t ∈ S, DirectSum.of (fun s => homDegree X Y s) t ⟨_, part_mem t f⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    ext i j
    rw [Matrix.sum_apply]
    simp only [part_apply]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)]

theorem mul_mem_homDegree {Z : BasedGradedModule R} {s t : ℤ} {f : Matrix X.ι Y.ι R}
    {g : Matrix Y.ι Z.ι R} (hf : f ∈ homDegree X Y s) (hg : g ∈ homDegree Y Z t) :
    f * g ∈ homDegree X Z (s + t) := fun i l h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hs : Y.deg j - X.deg i = s
  · rw [hg j l fun ht => h (by rw [← hs, ← ht]; ring), mul_zero]
  · rw [hf i j hs, zero_mul]

end Grading

instance : GradedPreadditive (BasedGradedModule R) where
  homDeg := homDegree
  isInternal := isInternal_homDegree
  id_mem X i j h := Matrix.one_apply_ne fun hij => h (by rw [hij, sub_self])
  comp_mem := mul_mem_homDegree

section Tensor

variable {k : Type w} [Field k] [Algebra k R]

variable (R) in
/-- The matrix of a linear map in the chosen bases, with a row for each basis vector of the source
and with entries in `R`. -/
noncomputable def matrixOf {V W : FGModuleCat.{w} k} (a : V ⟶ W) :
    Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k W)) R :=
  (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W) a.hom.hom)ᵀ.map (algebraMap k R)

theorem matrixOf_id (V : FGModuleCat.{w} k) : matrixOf R (𝟙 V) = 1 := by
  change (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k V) LinearMap.id)ᵀ.map
    (algebraMap k R) = 1
  rw [LinearMap.toMatrix_id, Matrix.transpose_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem matrixOf_comp {U V W : FGModuleCat.{w} k} (a : U ⟶ V) (b : V ⟶ W) :
    matrixOf R (a ≫ b) = matrixOf R a * matrixOf R b := by
  change (LinearMap.toMatrix (Module.finBasis k U) (Module.finBasis k W)
    (b.hom.hom ∘ₗ a.hom.hom))ᵀ.map (algebraMap k R) = _
  rw [LinearMap.toMatrix_comp _ (Module.finBasis k V), Matrix.transpose_mul]
  exact Matrix.map_mul

theorem matrixOf_add {V W : FGModuleCat.{w} k} (a b : V ⟶ W) :
    matrixOf R (a + b) = matrixOf R a + matrixOf R b := by
  change (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W)
    (a.hom.hom + b.hom.hom))ᵀ.map (algebraMap k R) = _
  rw [map_add, Matrix.transpose_add]
  exact Matrix.map_add _ (map_add _) _ _

theorem matrixOf_smul {V W : FGModuleCat.{w} k} (r : k) (a : V ⟶ W) :
    matrixOf R (r • a) = r • matrixOf R a := by
  change (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W)
    (r • a.hom.hom))ᵀ.map (algebraMap k R) = _
  rw [map_smul, Matrix.transpose_smul]
  ext i j
  simp [matrixOf, Algebra.smul_def]

/-- Tensoring with a finite-dimensional space `V` whose chosen basis has the degrees `g V`. -/
noncomputable def tensor (g : ∀ V : FGModuleCat.{w} k, Fin (Module.finrank k V) → ℤ) :
    FGModuleCat.{w} k ⥤ BasedGradedModule R ⥤ BasedGradedModule R where
  obj V :=
    { obj := fun X => ⟨Fin (Module.finrank k V) × X.ι, fun p => g V p.1 + X.deg p.2⟩
      map := fun {X Y} f =>
        ((1 : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) R) ⊗ₖ
          (f : Matrix X.ι Y.ι R) :)
      map_id := fun X => Matrix.one_kronecker_one
      map_comp := fun {X Y Z} f g => by
        refine Eq.trans ?_ (Matrix.mul_kronecker_mul _ _ _ _)
        rw [Matrix.one_mul]
        rfl }
  map {V W} a :=
    { app := fun X => (matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R) :)
      naturality := fun X Y f => by
        refine (Matrix.mul_kronecker_mul _ _ _ _).symm.trans
          (Eq.trans ?_ (Matrix.mul_kronecker_mul _ _ _ _))
        rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] }
  map_id V := by
    ext X
    change matrixOf R (𝟙 V) ⊗ₖ (1 : Matrix X.ι X.ι R) = 1
    rw [matrixOf_id, Matrix.one_kronecker_one]
  map_comp {U V W} a b := by
    ext X
    change matrixOf R (a ≫ b) ⊗ₖ (1 : Matrix X.ι X.ι R) =
      (matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R)) * (matrixOf R b ⊗ₖ (1 : Matrix X.ι X.ι R))
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, matrixOf_comp]

variable (g : ∀ V : FGModuleCat.{w} k, Fin (Module.finrank k V) → ℤ)

/-- Tensoring is additive and linear in the space. -/
theorem tensor_flip_linear (X : BasedGradedModule R) :
    ((tensor g).flip.obj X).Additive ∧ ((tensor g).flip.obj X).Linear k := by
  refine ⟨⟨fun {V W a b} => ?_⟩, ⟨fun {V W} a r => ?_⟩⟩
  · change matrixOf R (a + b) ⊗ₖ (1 : Matrix X.ι X.ι R) =
      matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R) + matrixOf R b ⊗ₖ (1 : Matrix X.ι X.ι R)
    rw [← Matrix.add_kronecker, matrixOf_add]
  · change matrixOf R (r • a) ⊗ₖ (1 : Matrix X.ι X.ι R) =
      r • (matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R))
    rw [← Matrix.smul_kronecker, matrixOf_smul]

variable (k) in
/-- The chosen basis of the line has one vector. -/
noncomputable abbrev uniqueLine : Unique (Fin (Module.finrank k (FGModuleCat.of k k))) :=
  have h : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  { default := ⟨0, by omega⟩, uniq := fun i => Fin.ext (by have := i.2; simp only; omega) }

variable (k) in
/-- The chosen basis of the product of the line and a graded module has the same labels as that of
the module. -/
noncomputable abbrev lineProd (X : BasedGradedModule R) :
    Fin (Module.finrank k (FGModuleCat.of k k)) × X.ι ≃ X.ι :=
  have := uniqueLine k
  Equiv.uniqueProd X.ι (Fin (Module.finrank k (FGModuleCat.of k k)))

omit [Algebra k R] in
/-- Dropping the basis vector of the line from the labels commutes with every matrix. -/
theorem one_kronecker_mul {X Y : BasedGradedModule R} (f : Matrix X.ι Y.ι R) :
    ((1 : Matrix (Fin (Module.finrank k (FGModuleCat.of k k)))
        (Fin (Module.finrank k (FGModuleCat.of k k))) R) ⊗ₖ f) *
        (1 : Matrix Y.ι Y.ι R).submatrix (lineProd k Y) (Equiv.refl _) =
      (1 : Matrix X.ι X.ι R).submatrix (lineProd k X) (Equiv.refl _) * f := by
  have h : (1 : Matrix (Fin (Module.finrank k (FGModuleCat.of k k)))
      (Fin (Module.finrank k (FGModuleCat.of k k))) R) ⊗ₖ f =
      f.submatrix (lineProd k X) (lineProd k Y) := by
    have := uniqueLine k
    ext p q
    rw [Matrix.kronecker_apply, Subsingleton.elim p.1 q.1, Matrix.one_apply_eq, one_mul]
    rfl
  rw [h, Matrix.submatrix_mul_equiv, Matrix.mul_one]
  refine Eq.trans ?_ (Matrix.submatrix_mul_equiv (1 : Matrix X.ι X.ι R) f _ (Equiv.refl _)
    (Equiv.refl _)).symm
  rw [Matrix.one_mul]

/-- Tensoring with the line is the identity, up to a shift of degrees. -/
noncomputable def tensorUnitIso : (tensor g).obj (FGModuleCat.of k k) ≅ 𝟭 (BasedGradedModule R) :=
  NatIso.ofComponents
    (fun X =>
      { hom := ((1 : Matrix X.ι X.ι R).submatrix (lineProd k X) (Equiv.refl _) :)
        inv := ((1 : Matrix X.ι X.ι R).submatrix (Equiv.refl _) (lineProd k X) :)
        hom_inv_id := by
          refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
          rw [Matrix.one_mul]
          exact Matrix.submatrix_one_equiv _
        inv_hom_id := by
          refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
          rw [Matrix.one_mul]
          exact Matrix.submatrix_one_equiv _ })
    fun f => one_kronecker_mul f

/-- The tensor product of `V` and `X` is the sum of the shifts of `X` by the degrees of the chosen
basis of `V`. -/
theorem exists_shifts (V : FGModuleCat.{w} k) (X : BasedGradedModule R) :
    ∃ (inc : ∀ _ : Fin (Module.finrank k V), X ⟶ ((tensor g).obj V).obj X)
      (pr : ∀ _ : Fin (Module.finrank k V), ((tensor g).obj V).obj X ⟶ X),
      (∀ i, inc i ∈ GradedPreadditive.homDeg X _ (g V i)) ∧
      (∀ i, pr i ∈ GradedPreadditive.homDeg _ X (-g V i)) ∧
      (∀ i, inc i ≫ pr i = 𝟙 X) ∧ (∀ i j, i ≠ j → inc i ≫ pr j = 0) ∧
      ∑ i, pr i ≫ inc i = 𝟙 _ := by
  let I : Matrix (Fin (Module.finrank k V) × X.ι) (Fin (Module.finrank k V) × X.ι) R := 1
  have hmul : ∀ i j, I.submatrix (Prod.mk i) id * I.submatrix id (Prod.mk j) =
      I.submatrix (Prod.mk i) (Prod.mk j) := fun i j => by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
  have hsum : ∑ i, I.submatrix id (Prod.mk i) * I.submatrix (Prod.mk i) id = I := by
    ext p q
    refine Eq.trans ?_ (congrFun₂ (Matrix.one_mul I) p q)
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  refine ⟨fun i => I.submatrix (Prod.mk i) id, fun i => I.submatrix id (Prod.mk i),
    fun i x p h => Matrix.one_apply_ne fun hp => h ?_,
    fun i p x h => Matrix.one_apply_ne fun hp => h ?_,
    fun i => (hmul i i).trans (Matrix.submatrix_one _ (Prod.mk_right_injective i)),
    fun i j hij => (hmul i j).trans ?_, hsum⟩
  · obtain rfl : (i, x) = p := hp
    change g V i + X.deg x - X.deg x = _
    ring
  · obtain rfl : p = (i, x) := hp
    change X.deg x - (g V i + X.deg x) = _
    ring
  · exact Matrix.ext fun x y => Matrix.one_apply_ne fun h => hij (congrArg Prod.fst h)

section Twist

variable (σ : R →ₐ[k] R)

/-- Tensoring with a finite-dimensional space, and then the homomorphism `σ` applied to all entries.
On objects and on maps of spaces this is the same as tensoring. -/
noncomputable def twistedTensor : FGModuleCat.{w} k ⥤ BasedGradedModule R ⥤ BasedGradedModule R :=
  tensor g ⋙ (Functor.whiskeringRight _ _ _).obj
    { obj := fun X => X
      map := fun {X Y} f => ((f : Matrix X.ι Y.ι R).map σ :)
      map_id := fun _ => Matrix.map_one σ σ.map_zero σ.map_one
      map_comp := fun _ _ => Matrix.map_mul }

/-- Tensoring and applying `σ` is linear in the module. -/
theorem twistedTensor_linear (V : FGModuleCat.{w} k) :
    ((twistedTensor g σ).obj V).Additive ∧ ((twistedTensor g σ).obj V).Linear k := by
  let I : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) R := 1
  refine ⟨⟨fun {X Y f f'} => Matrix.ext fun p q => ?_⟩, ⟨fun {X Y} f r => Matrix.ext fun p q => ?_⟩⟩
  · change σ (I p.1 q.1 * ((f : Matrix X.ι Y.ι R) p.2 q.2 + (f' : Matrix X.ι Y.ι R) p.2 q.2)) =
      σ (I p.1 q.1 * (f : Matrix X.ι Y.ι R) p.2 q.2) +
        σ (I p.1 q.1 * (f' : Matrix X.ι Y.ι R) p.2 q.2)
    rw [mul_add, map_add]
  · change σ (I p.1 q.1 * r • (f : Matrix X.ι Y.ι R) p.2 q.2) =
      r • σ (I p.1 q.1 * (f : Matrix X.ι Y.ι R) p.2 q.2)
    rw [mul_smul_comm, map_smul]

theorem twistedTensor_map_smul_id (V : FGModuleCat.{w} k) (X : BasedGradedModule R) (r : R) :
    ((twistedTensor g σ).obj V).map (r • 𝟙 X) = σ r • 𝟙 _ := by
  have key : ∀ p q : Fin (Module.finrank k V) × X.ι,
      σ ((1 : Matrix _ _ R) p.1 q.1 * r * (1 : Matrix _ _ R) p.2 q.2) =
        σ r * (1 : Matrix (_ × X.ι) (_ × X.ι) R) p q := fun p q => by
    simp only [Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  refine Matrix.ext fun p q => Eq.trans ?_ (key p q)
  exact congrArg σ (mul_assoc _ _ _).symm

theorem twistedTensor_map_app {V W : FGModuleCat.{w} k} (a : V ⟶ W) (X : BasedGradedModule R) :
    ((twistedTensor g σ).map a).app X = ((tensor g).map a).app X := by
  change (matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R)).map σ = matrixOf R a ⊗ₖ (1 : Matrix X.ι X.ι R)
  ext i j
  simp [matrixOf, Matrix.one_apply, apply_ite σ]

end Twist

end Tensor

end BasedGradedModule

end FurtherTheory
