/-
The linear structure of the category of a fusion theory, splitting vectors and twists.
-/
import Canon.Lemmas.FusionTheory.BraidedCategory
import Canon.Lemmas.FusionTheory.Spin
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Splitting vectors and twists in the category of a fusion theory

The category `T.Obj` is linear over `ℂ`, and a basis vector of `T.V a b c` is a morphism from the
simple object of `c` to the product of those of `a` and `b`. A braiding gives the twist, which
acts on the copies of a label by its topological spin.

## Main definitions

* `FusionTheory.splitting`: the morphism of a basis vector of a space of splittings.
* `FusionTheory.Braiding.twist`: the twist, with `FusionTheory.Braiding.twist_tensor`.
-/

open CategoryTheory MonoidalCategory
open scoped Kronecker

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Morphisms between two objects form an abelian group, and composition is bilinear. -/
noncomputable instance : Preadditive T.Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ a, Matrix (X.carrier a) (Y.carrier a) ℂ))
  add_comp _ _ _ _ _ g := funext fun a => Matrix.add_mul _ _ (g a)
  comp_add _ _ _ f _ _ := funext fun a => Matrix.mul_add (f a) _ _

/-- The category of a fusion theory is linear over the complex numbers. -/
noncomputable instance : Linear ℂ T.Obj where
  homModule X Y := inferInstanceAs (Module ℂ (∀ a, Matrix (X.carrier a) (Y.carrier a) ℂ))
  smul_comp _ _ _ r f g := funext fun a => Matrix.smul_mul r (f a) (g a)
  comp_smul _ _ _ f r g := funext fun a => Matrix.mul_smul (f a) r (g a)

/-- Addition of morphisms is entrywise at each label. -/
@[simp] theorem Obj.add_apply {X Y : T.Obj} (f g : X ⟶ Y) (a : M) : (f + g) a = f a + g a := rfl

/-- The zero morphism is the zero matrix at each label. -/
@[simp] theorem Obj.zero_apply (X Y : T.Obj) (a : M) : (0 : X ⟶ Y) a = 0 := rfl

/-- Scalar multiplication of morphisms is entrywise at each label. -/
@[simp] theorem Obj.smul_apply {X Y : T.Obj} (r : ℂ) (f : X ⟶ Y) (a : M) :
    (r • f) a = r • f a := rfl

/-- A finite sum of morphisms is computed at each label. -/
@[simp] theorem Obj.sum_apply {ι : Type*} (s : Finset ι) {X Y : T.Obj} (f : ι → (X ⟶ Y)) (a : M) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  Finset.sum_apply a s f

/-- The product of morphisms is additive in each argument. -/
noncomputable instance : MonoidalPreadditive T.Obj where
  whiskerLeft_zero {X Y Z} := funext fun a => by
    change tensorMap (𝟙 X) (0 : Y ⟶ Z) a = 0
    simp only [tensorMap, Obj.zero_apply, Matrix.kronecker_zero, Matrix.zero_kronecker]
    exact Matrix.blockDiagonal'_zero
  zero_whiskerRight {X Y Z} := funext fun a => by
    change tensorMap (0 : Y ⟶ Z) (𝟙 X) a = 0
    simp only [tensorMap, Obj.zero_apply, Matrix.zero_kronecker]
    exact Matrix.blockDiagonal'_zero
  whiskerLeft_add {X Y Z} f g := funext fun a => by
    change tensorMap (𝟙 X) (f + g) a = tensorMap (𝟙 X) f a + tensorMap (𝟙 X) g a
    simp only [tensorMap, Obj.add_apply, Matrix.kronecker_add, Matrix.add_kronecker]
    exact Matrix.blockDiagonal'_add _ _
  add_whiskerRight {X Y Z} f g := funext fun a => by
    change tensorMap (f + g) (𝟙 X) a = tensorMap f (𝟙 X) a + tensorMap g (𝟙 X) a
    simp only [tensorMap, Obj.add_apply, Matrix.add_kronecker]
    exact Matrix.blockDiagonal'_add _ _

/-- The product of morphisms is linear in each argument. -/
noncomputable instance : MonoidalLinear ℂ T.Obj where
  whiskerLeft_smul X {Y Z} r f := funext fun a => by
    change tensorMap (𝟙 X) (r • f) a = r • tensorMap (𝟙 X) f a
    simp only [tensorMap, Obj.smul_apply, Matrix.kronecker_smul, Matrix.smul_kronecker]
    exact Matrix.blockDiagonal'_smul r _
  smul_whiskerRight r {Y Z} f X := funext fun a => by
    change tensorMap (r • f) (𝟙 X) a = r • tensorMap f (𝟙 X) a
    simp only [tensorMap, Obj.smul_apply, Matrix.smul_kronecker]
    exact Matrix.blockDiagonal'_smul r _

variable (T) in
/-- The basis vector of the simple object of `a`. -/
abbrev gen (a : M) : (simpleObj T a).carrier a :=
  ⟨PUnit.unit, rfl⟩

/-- The row with a single entry one. -/
noncomputable def basisRow {X : T.Obj} {c : M} (k j : X.carrier c) : ℂ :=
  if j = k then 1 else 0

/-- The morphism out of a simple object with a given row. -/
noncomputable def ofRow {X : T.Obj} (c : M) (v : X.carrier c → ℂ) : simpleObj T c ⟶ X :=
  fun _ i j => v (i.2 ▸ j)

/-- The morphism of a row has that row as its entries at the generator. -/
theorem ofRow_apply {X : T.Obj} (c : M) (v : X.carrier c → ℂ) (j : X.carrier c) :
    ofRow c v c (gen T c) j = v j :=
  rfl

/-- A morphism out of a simple object is determined by its row. -/
theorem simpleObj_hom_ext {X : T.Obj} {c : M} {f g : simpleObj T c ⟶ X}
    (h : ∀ j, f c (gen T c) j = g c (gen T c) j) : f = g := by
  ext a ⟨⟨⟩, ha⟩ j
  subst ha
  exact h j

/-- The morphism of a basis vector of the splittings of `c` into `a b`. -/
noncomputable def splitting {a b c : M} (i : T.V a b c) :
    simpleObj T c ⟶ simpleObj T a ⊗ simpleObj T b :=
  ofRow (X := tensor (simpleObj T a) (simpleObj T b)) c
    (basisRow (X := tensor (simpleObj T a) (simpleObj T b)) ⟨(a, b), (gen T a, gen T b), i⟩)

/-- The entries of a splitting morphism at the generator form the basis row of its index. -/
theorem splitting_apply {a b c : M} (i : T.V a b c)
    (k : (tensor (simpleObj T a) (simpleObj T b)).carrier c) :
    splitting i c (gen T c) k = basisRow (X := tensor (simpleObj T a) (simpleObj T b))
      ⟨(a, b), (gen T a, gen T b), i⟩ k :=
  rfl

/-- A row of a composite that begins with a splitting. -/
theorem splitting_comp_apply {a b c : M} {W : T.Obj} (i : T.V a b c)
    (g : simpleObj T a ⊗ simpleObj T b ⟶ W) (j : W.carrier c) :
    (splitting i ≫ g) c (gen T c) j = g c ⟨(a, b), (gen T a, gen T b), i⟩ j :=
  Matrix.mul_apply.trans ((Finset.sum_eq_single
    (⟨(a, b), (gen T a, gen T b), i⟩ : (tensor (simpleObj T a) (simpleObj T b)).carrier c)
    (fun k _ hk => mul_eq_zero_of_left ((splitting_apply i k).trans (if_neg hk)) _)
    fun h => absurd (Finset.mem_univ _) h).trans
    ((congrArg (· * _) ((splitting_apply i _).trans (if_pos rfl))).trans (one_mul _)))

/-- The exchange of a splitting is the combination given by the braiding matrix. -/
theorem Braiding.splitting_comp_exchange (R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ)
    {a b c : M} (i : T.V a b c) :
    splitting i ≫ exchange R (simpleObj T a) (simpleObj T b) =
      ∑ i', R a b c i i' • splitting i' := by
  refine simpleObj_hom_ext fun j => ?_
  rw [← Category.comp_id (exchange R _ _)]
  refine (splitting_comp_apply i _ j).trans ((exchange_comp_apply R _ _ _ i j).trans ?_)
  rw [Obj.sum_apply]
  refine Eq.trans ?_ (Finset.sum_apply _ _ _).symm |>.trans (congrFun
    (Finset.sum_apply (gen T c) _ (fun i' => (R a b c i i' • splitting i') c)).symm j)
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Category.comp_id (splitting i'), Obj.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact congrArg (_ * ·) (splitting_comp_apply i' (𝟙 _) j).symm

namespace Braiding

variable (B : T.Braiding)

/-- The twist of an object: the topological spin on the copies of each label. -/
noncomputable def twist (X : T.Obj) : X ≅ X where
  hom a := T.topologicalSpin B a • (1 : Matrix (X.carrier a) (X.carrier a) ℂ)
  inv a := star (T.topologicalSpin B a) • (1 : Matrix (X.carrier a) (X.carrier a) ℂ)
  hom_inv_id := funext fun a => by
    simp only [Obj.comp_apply, Obj.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, B.star_topologicalSpin_mul, one_smul]
  inv_hom_id := funext fun a => by
    simp only [Obj.comp_apply, Obj.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, B.star_topologicalSpin_mul, mul_comm (T.topologicalSpin B a), one_smul]

/-- The twist is natural. -/
theorem twist_natural {X Y : T.Obj} (f : X ⟶ Y) :
    f ≫ (B.twist Y).hom = (B.twist X).hom ≫ f :=
  funext fun a => by simp [twist]

/-- The twist of a simple object is the scalar `θ_a`. -/
theorem twist_simpleObj (a : M) :
    (B.twist (simpleObj T a)).hom = T.topologicalSpin B a • 𝟙 (simpleObj T a) := by
  ext c ⟨⟨⟩, hc⟩ j
  subst hc
  simp [twist]

/-- The product of two twists multiplies a basis element by the two topological spins. -/
theorem tensorMap_twist_apply {X Y : T.Obj} {u a b : M} (x : X.carrier a) (y : Y.carrier b)
    (i : T.V a b u) (j : (tensor X Y).carrier u) :
    tensorMap (B.twist X).hom (B.twist Y).hom u ⟨(a, b), (x, y), i⟩ j =
      T.topologicalSpin B a * T.topologicalSpin B b *
        (1 : Matrix ((tensor X Y).carrier u) _ ℂ) ⟨(a, b), (x, y), i⟩ j := by
  obtain ⟨⟨a', b'⟩, ⟨x', y'⟩, i'⟩ := j
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h
    refine (tensorMap_apply_self _ _ x y i x' y' i').trans ?_
    change (if i = i' then (T.topologicalSpin B a • (1 : Matrix (X.carrier a) _ ℂ) x x') *
      (T.topologicalSpin B b • (1 : Matrix (Y.carrier b) _ ℂ) y y') else 0) = _
    by_cases hk : (x, y) = (x', y') ∧ i = i'
    · obtain ⟨hxy, rfl⟩ := hk
      obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using hxy
      refine Eq.trans ?_ ((congrArg (_ * ·) (Matrix.one_apply_eq _)).trans (mul_one _)).symm
      simp [Matrix.one_apply_eq]
    · refine Eq.trans ?_ ((congrArg (_ * ·) (Matrix.one_apply_ne fun hij => hk ?_)).trans
        (mul_zero _)).symm
      · split_ifs with hi
        · by_cases hx : x = x'
          · have hy : y ≠ y' := fun hy => hk ⟨Prod.ext hx hy, hi⟩
            simp [hy]
          · simp [hx]
        · rfl
      · exact Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hij).2)
  · refine (tensorMap_apply_ne _ _ h _ _).trans ?_
    refine ((congrArg (_ * ·) (Matrix.one_apply_ne fun hij => h ?_)).trans (mul_zero _)).symm
    exact (Sigma.mk.inj_iff.1 hij).1

/-- Balancing: the twist of a product is the monodromy times the two twists. -/
theorem twist_tensor (X Y : T.Obj) :
    (B.twist (tensor X Y)).hom =
      exchange B.R X Y ≫ exchange B.R Y X ≫ tensorMap (B.twist X).hom (B.twist Y).hom := by
  ext u ⟨⟨a, b⟩, ⟨x, y⟩, i⟩ j
  refine Eq.trans ?_ ((exchange_comp_apply B.R _ x y i j).trans
    (Finset.sum_congr rfl fun i' _ => congrArg (_ * ·) ((exchange_comp_apply B.R _ y x i' j).trans
      (Finset.sum_congr rfl fun i'' _ => congrArg (_ * ·)
        (B.tensorMap_twist_apply x y i'' j))))).symm
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i'' _ => congrArg (fun z => z * _ * _ * _)
    ((Matrix.mul_apply).symm.trans (congrFun (congrFun (B.R_mul_R a b u) i) i'')).symm)
  refine Eq.trans ?_ (Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)).symm
  · have hθ := mul_ne_zero (B.topologicalSpin_ne_zero a) (B.topologicalSpin_ne_zero b)
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_assoc (_ / _),
      div_mul_cancel₀ _ hθ]
    rfl
  · simp [Matrix.one_apply_ne hk.symm]

end Braiding

end FusionTheory
