/-
Loops around an object of the Drinfeld centre on `Hom(X, 𝟙)`: the generalized Frobenius–Schur
indicators `ν^X_{0,l}(V)` are algebraic integers.
-/
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The loop operators of the generalized Frobenius–Schur indicators

Let `C` be a pivotal monoidal category and `X` an object of its Drinfeld centre.  For `m = 0`
the rotation `FrobeniusSchur.genIndicator.rotate X V 0` of the generalized Frobenius–Schur
indicators puts a closed loop labelled `V` around `X`, on the morphisms `X ⟶ 𝟙`.

* `FrobeniusSchur.genIndicator.rotate_zero_tensor`: the loop of `V ⊗ W` is the loop of `V`
  followed by the loop of `W`.
* `FrobeniusSchur.genIndicator.loopAt_comp_comm`: a loop is cyclic in the morphisms written on
  its strand; hence `rotate_zero_congr`, the loop depends on `V` up to isomorphism only, and
  `rotate_zero_eq_sum`, the loop of a direct sum is the sum of the loops of the summands.
* `FrobeniusSchur.genIndicator.loopOp k X V`: the loop as an operator on the `k`-module
  `Hom(X, 𝟙)`, with `loopOp_tensor`, `loopOp_eq_sum`, `loopOp_congr`, `loopOp_tensorPow_succ`
  and `loopOp_rightDual_tensorPow_succ`.
* `FrobeniusSchur.genIndicator.isIntegral_loopOp`: in a semisimple locally finite category with
  finitely many classes of simple objects the loop operators are integral over `ℤ`.
* `FrobeniusSchur.genIndicator_zero_natCast_eq_trace`, `genIndicator_zero_neg_natCast_eq_trace`:
  `ν^X_{0,n}(V)` and `ν^X_{0,-n}(V)` are the traces of the `n`-th powers of the loop operators
  of `V` and of its dual.
* `FrobeniusSchur.isIntegral_genIndicator_zero`: over an algebraically closed field the
  indicators `ν^X_{0,l}(V)` are integral over `ℤ`.
-/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep

namespace genIndicator

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The loop of `V` around an object `X` of the centre, closed by arbitrary morphisms
`c : 𝟙 ⟶ V' ⊗ V` and `e : V' ⊗ V ⟶ 𝟙`, applied to a morphism `f : X ⟶ 𝟙`. -/
def loopWith (X : Center C) {V V' : C} (c : 𝟙_ C ⟶ V' ⊗ V) (e : V' ⊗ V ⟶ 𝟙_ C)
    (f : X.1 ⟶ 𝟙_ C) : X.1 ⟶ 𝟙_ C :=
  (λ_ X.1).inv ≫ c ▷ X.1 ≫ (α_ V' V X.1).hom ≫
    V' ◁ ((X.2.β V).inv ≫ f ▷ V ≫ (λ_ V).hom) ≫ e

/-- A morphism on the dual strand of a loop can be moved from the cup to the cap. -/
theorem loopWith_comp_whiskerRight (X : Center C) {V V' V'' : C} (c : 𝟙_ C ⟶ V'' ⊗ V)
    (φ : V'' ⟶ V') (e : V' ⊗ V ⟶ 𝟙_ C) (f : X.1 ⟶ 𝟙_ C) :
    loopWith X (c ≫ φ ▷ V) e f = loopWith X c (φ ▷ V ≫ e) f := by
  unfold loopWith
  calc
    _ = (λ_ X.1).inv ≫ c ▷ X.1 ≫ (α_ V'' V X.1).hom ≫
          (φ ▷ (V ⊗ X.1) ≫ V' ◁ ((X.2.β V).inv ≫ f ▷ V ≫ (λ_ V).hom)) ≫ e := by
      simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
    _ = _ := by
      rw [← whisker_exchange]
      simp only [Category.assoc]

/-- A morphism on the strand of a loop can be moved from the cup to the cap, across `X`. -/
theorem loopWith_comp_whiskerLeft (X : Center C) {V W V' : C} (c : 𝟙_ C ⟶ V' ⊗ V)
    (a : V ⟶ W) (e : V' ⊗ W ⟶ 𝟙_ C) (f : X.1 ⟶ 𝟙_ C) :
    loopWith X (c ≫ V' ◁ a) e f = loopWith X c (V' ◁ a ≫ e) f := by
  have hnat : a ▷ X.1 ≫ (X.2.β W).inv = (X.2.β V).inv ≫ X.1 ◁ a := by
    rw [Iso.comp_inv_eq, Category.assoc, X.2.naturality, Iso.inv_hom_id_assoc]
  unfold loopWith
  calc
    _ = (λ_ X.1).inv ≫ c ▷ X.1 ≫ (α_ V' V X.1).hom ≫
          V' ◁ ((a ▷ X.1 ≫ (X.2.β W).inv) ≫ f ▷ W ≫ (λ_ W).hom) ≫ e := by
      simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp,
        associator_naturality_middle_assoc]
    _ = (λ_ X.1).inv ≫ c ▷ X.1 ≫ (α_ V' V X.1).hom ≫
          V' ◁ ((X.2.β V).inv ≫ (X.1 ◁ a ≫ f ▷ W) ≫ (λ_ W).hom) ≫ e := by
      rw [hnat]
      simp only [Category.assoc]
    _ = (λ_ X.1).inv ≫ c ▷ X.1 ≫ (α_ V' V X.1).hom ≫
          V' ◁ ((X.2.β V).inv ≫ (f ▷ V ≫ 𝟙_ C ◁ a) ≫ (λ_ W).hom) ≫ e := by
      rw [whisker_exchange]
    _ = _ := by
      simp only [Category.assoc, whiskerLeft_comp, leftUnitor_naturality]

/-- Two nested loops around `X` are one loop of the tensor product. -/
theorem loopWith_loopWith (X : Center C) {V V' W W' : C} (cV : 𝟙_ C ⟶ V' ⊗ V)
    (eV : V' ⊗ V ⟶ 𝟙_ C) (cW : 𝟙_ C ⟶ W' ⊗ W) (eW : W' ⊗ W ⟶ 𝟙_ C) (f : X.1 ⟶ 𝟙_ C) :
    loopWith X cW eW (loopWith X cV eV f) =
      loopWith X (V := V ⊗ W) (V' := W' ⊗ V')
        (cW ≫ W' ◁ ((λ_ W).inv ≫ cV ▷ W ≫ (α_ V' V W).hom) ≫ (α_ W' V' (V ⊗ W)).inv)
        ((α_ W' V' (V ⊗ W)).hom ≫ W' ◁ ((α_ V' V W).inv ≫ eV ▷ W ≫ (λ_ W).hom) ≫ eW) f := by
  unfold loopWith
  rw [HalfBraiding.β_tensor_inv]
  calc
    _ = (λ_ X.1).inv ≫ cW ▷ X.1 ⊗≫
          W' ◁ (𝟙_ C ◁ (X.2.β W).inv ≫ cV ▷ (X.1 ⊗ W)) ⊗≫
          W' ◁ V' ◁ (X.2.β V).inv ▷ W ⊗≫ W' ◁ V' ◁ f ▷ V ▷ W ⊗≫ W' ◁ eV ▷ W ⊗≫ eW := by
      monoidal
    _ = (λ_ X.1).inv ≫ cW ▷ X.1 ⊗≫
          W' ◁ (cV ▷ (W ⊗ X.1) ≫ (V' ⊗ V) ◁ (X.2.β W).inv) ⊗≫
          W' ◁ V' ◁ (X.2.β V).inv ▷ W ⊗≫ W' ◁ V' ◁ f ▷ V ▷ W ⊗≫ W' ◁ eV ▷ W ⊗≫ eW := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end Generic

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open PivotalCategoryB

/-- For `m = 0` the rotation is the loop closed by the cup of the pivotal structure and the
evaluation of `V`. -/
theorem rotate_zero_eq_loopWith (X : Center C) (V : C) (f : X.1 ⟶ 𝟙_ C) :
    rotate X V 0 f =
      loopWith X (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv)
        (ε_ V (Vᘁ : C)) f := by
  have hs : (tensorPowShift V 0).hom = (λ_ V).hom ≫ (ρ_ V).inv := rfl
  unfold rotate loopWith
  rw [hs]
  show (λ_ X.1).inv ≫
      (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv) ▷ X.1 ≫
      (α_ (Vᘁ : C) V X.1).hom ≫
      (Vᘁ : C) ◁ ((X.2.β V).inv ≫ f ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv) ≫
      (α_ (Vᘁ : C) V (𝟙_ C)).inv ≫ ε_ V (Vᘁ : C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
  monoidal

/-- **Loops are multiplicative.**  For `m = 0`, the loop of `V ⊗ W` around `X` is the loop of
`V` followed by the loop of `W`. -/
theorem rotate_zero_tensor (X : Center C) (V W : C) (f : X.1 ⟶ 𝟙_ C) :
    rotate X (V ⊗ W) 0 f = rotate X W 0 (rotate X V 0 f) := by
  rw [rotate_zero_eq_loopWith, rotate_zero_eq_loopWith, rotate_zero_eq_loopWith,
    loopWith_loopWith]
  have hε : ε_ (V ⊗ W) ((V ⊗ W)ᘁ : C) =
      (rightDualTensorIso V W).hom ▷ (V ⊗ W) ≫ ε_ (V ⊗ W) ((Wᘁ : C) ⊗ (Vᘁ : C)) :=
    (rightDualIso_hom_whiskerRight_evaluation _ _).symm
  have hη := leftDualPairing_tensor_coevaluation V W
  rw [leftDualPairing_coevaluation] at hη
  rw [hε, ← loopWith_comp_whiskerRight, hη]
  let _ := leftDualPairing V
  let _ := leftDualPairing W
  congr 1
  · rw [ExactPairing.tensor_coevaluation, leftDualPairing_coevaluation,
      leftDualPairing_coevaluation]
    monoidal
  · rw [ExactPairing.tensor_evaluation]
    monoidal

/-- The loop of `V` around `X` with an endomorphism `a` of `V` on the strand. -/
def loopAt (X : Center C) {V : C} (a : V ⟶ V) (f : X.1 ⟶ 𝟙_ C) : X.1 ⟶ 𝟙_ C :=
  loopWith X (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv)
    ((Vᘁ : C) ◁ a ≫ ε_ V (Vᘁ : C)) f

/-- The loop with the identity on the strand is the loop of `V` around `X` without twisting. -/
theorem loopAt_id (X : Center C) (V : C) (f : X.1 ⟶ 𝟙_ C) :
    loopAt X (𝟙 V) f = rotate X V 0 f := by
  rw [rotate_zero_eq_loopWith, loopAt, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The pivotal cup turns the mate of a morphism on the dual strand into the morphism. -/
theorem pivotalCup_comp_rightAdjointMate {V W : C} (h : W ⟶ V) :
    (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv) ≫ (hᘁ) ▷ V =
      (η_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ≫ (Wᘁ : C) ◁ (pivotalIso W).inv) ≫ (Wᘁ : C) ◁ h := by
  have hnat : (pivotalIso W).inv ≫ h = ((hᘁ)ᘁ) ≫ (pivotalIso V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, pivotalIso_naturality]
  calc
    _ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (hᘁ) ▷ ((Vᘁ : C)ᘁ : C) ≫
          (Wᘁ : C) ◁ (pivotalIso V).inv := by
      rw [Category.assoc, whisker_exchange]
    _ = η_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ≫ (Wᘁ : C) ◁ ((hᘁ)ᘁ) ≫
          (Wᘁ : C) ◁ (pivotalIso V).inv := by
      rw [← Category.assoc, ← coevaluation_comp_rightAdjointMate, Category.assoc]
    _ = _ := by
      rw [← whiskerLeft_comp, ← hnat, whiskerLeft_comp, Category.assoc]

/-- **Loops are cyclic** in the morphism on the strand. -/
theorem loopAt_comp_comm (X : Center C) {V W : C} (g : V ⟶ W) (h : W ⟶ V) (f : X.1 ⟶ 𝟙_ C) :
    loopAt X (g ≫ h) f = loopAt X (h ≫ g) f := by
  unfold loopAt
  rw [whiskerLeft_comp, Category.assoc, ← loopWith_comp_whiskerLeft,
    ← rightAdjointMate_comp_evaluation h, ← loopWith_comp_whiskerRight,
    ← loopWith_comp_whiskerLeft X _ (h ≫ g)]
  congr 1
  calc
    _ = (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (pivotalIso V).inv) ≫ (hᘁ) ▷ V ≫
          (Wᘁ : C) ◁ g := by
      rw [← whisker_exchange]
      simp only [Category.assoc]
    _ = ((η_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ≫ (Wᘁ : C) ◁ (pivotalIso W).inv) ≫ (Wᘁ : C) ◁ h) ≫
          (Wᘁ : C) ◁ g := by
      rw [← Category.assoc, pivotalCup_comp_rightAdjointMate]
    _ = _ := by
      rw [Category.assoc, ← whiskerLeft_comp]

/-- For `m = 0` the loop depends on the object `V` only up to isomorphism. -/
theorem rotate_zero_congr (X : Center C) {V W : C} (e : V ≅ W) (f : X.1 ⟶ 𝟙_ C) :
    rotate X V 0 f = rotate X W 0 f := by
  rw [← loopAt_id, ← e.hom_inv_id, loopAt_comp_comm, e.inv_hom_id, loopAt_id]

end Pivotal

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

open CategoryTheory.Semisimple

/-- The loop is additive in the endomorphism on the strand. -/
theorem loopAt_add (X : Center C) {V : C} (a b : V ⟶ V) (f : X.1 ⟶ 𝟙_ C) :
    loopAt X (a + b) f = loopAt X a f + loopAt X b f := by
  simp [loopAt, loopWith]

/-- The loop with the zero endomorphism on the strand is zero. -/
theorem loopAt_zero (X : Center C) (V : C) (f : X.1 ⟶ 𝟙_ C) :
    loopAt X (0 : V ⟶ V) f = 0 := by
  simp [loopAt, loopWith]

/-- The loop of a finite sum of endomorphisms on the strand is the sum of the loops. -/
theorem loopAt_sum (X : Center C) {V : C} {J : Type*} (s : Finset J) (a : J → (V ⟶ V))
    (f : X.1 ⟶ 𝟙_ C) : loopAt X (∑ j ∈ s, a j) f = ∑ j ∈ s, loopAt X (a j) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loopAt_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, loopAt_add, ih]

/-- **Loops are additive.**  For `m = 0`, the loop of a direct sum around `X` is the sum of the
loops of the summands. -/
theorem rotate_zero_eq_sum (X : Center C) {I : Type*} {S : I → C} {V : C}
    (D : Decomposition S V) (f : X.1 ⟶ 𝟙_ C) :
    rotate X V 0 f = ∑ j, rotate X (S (D.idx j)) 0 f := by
  rw [← loopAt_id, ← D.total, loopAt_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [loopAt_comp_comm, D.ι_π, loopAt_id]

end Additive

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

open CategoryTheory.Semisimple

/-- The loop operator of `V` on `Hom(X, 𝟙)`: the rotation operator for `m = 0`, which puts a
closed loop labelled `V` around `X`. -/
def loopOp (X : Center C) (V : C) : Module.End k (X.1 ⟶ 𝟙_ C) :=
  rotation k X V 0

/-- The loop operator of a tensor product is the product of the loop operators of the
factors. -/
theorem loopOp_tensor (X : Center C) (V W : C) :
    loopOp k X (V ⊗ W) = loopOp k X W * loopOp k X V :=
  LinearMap.ext fun f => rotate_zero_tensor X V W f

/-- The loop operator of a direct sum is the sum of the loop operators of the summands. -/
theorem loopOp_eq_sum (X : Center C) {I : Type*} {S : I → C} {V : C}
    (D : Decomposition S V) :
    loopOp k X V = ∑ j, loopOp k X (S (D.idx j)) := by
  ext f
  rw [LinearMap.sum_apply]
  exact rotate_zero_eq_sum X D f

/-- In a semisimple locally finite category with finitely many classes of simple objects, the
loop operators on `Hom(X, 𝟙)` are integral over `ℤ`: together with the identity, the loop
operators of the simple objects span a subring that is finitely generated as an abelian
group. -/
theorem isIntegral_loopOp [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C]
    [Finite (TensorCat.SimpleClass C)] (X : Center C) (V : C) :
    IsIntegral ℤ (loopOp k X V) := by
  classical
  let ρ : TensorCat.SimpleClass C → Module.End k (X.1 ⟶ 𝟙_ C) := fun a => loopOp k X a.out
  let s : Set (Module.End k (X.1 ⟶ 𝟙_ C)) := insert 1 (Set.range ρ)
  have hmem : ∀ W : C, loopOp k X W ∈ Submodule.span ℤ s := by
    intro W
    obtain ⟨D⟩ := TensorCat.nonempty_decomposition_out k W
    rw [loopOp_eq_sum k X D]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (Or.inr ⟨D.idx j, rfl⟩)
  have hmul : ∀ x y, x ∈ Submodule.span ℤ s → y ∈ Submodule.span ℤ s →
      x * y ∈ Submodule.span ℤ s := by
    intro x y hx hy
    have h1 : x * y ∈ Submodule.span ℤ s * Submodule.span ℤ s := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨a, ha, b, hb, rfl⟩
    show a * b ∈ Submodule.span ℤ s
    rcases ha with rfl | ⟨i, rfl⟩
    · rw [one_mul]
      exact Submodule.subset_span hb
    rcases hb with rfl | ⟨j, rfl⟩
    · rw [mul_one]
      exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · show loopOp k X i.out * loopOp k X j.out ∈ Submodule.span ℤ s
      rw [← loopOp_tensor]
      exact hmem _
  have hfg : (Submodule.span ℤ s).FG :=
    Submodule.fg_span ((Set.finite_range ρ).insert 1)
  exact IsIntegral.of_mem_of_fg
    ((Submodule.span ℤ s).toSubalgebra (Submodule.subset_span (Or.inl rfl)) hmul)
    (by rwa [Submodule.toSubalgebra_toSubmodule]) _ (hmem V)

/-- Isomorphic objects have the same loop operator. -/
theorem loopOp_congr (X : Center C) {V W : C} (e : V ≅ W) : loopOp k X V = loopOp k X W :=
  LinearMap.ext fun f => rotate_zero_congr X e f

/-- The loop operator of a tensor power `V^{⊗(n+1)}` is the `(n+1)`-st power of the loop
operator of `V`. -/
theorem loopOp_tensorPow_succ (X : Center C) (V : C) (n : ℕ) :
    loopOp k X (tensorPow V (n + 1)) = loopOp k X V ^ (n + 1) := by
  induction n with
  | zero =>
    rw [pow_one]
    exact loopOp_congr k X (ρ_ V)
  | succ n ih =>
    show loopOp k X (V ⊗ tensorPow V (n + 1)) = _
    rw [loopOp_tensor, ih]
    exact (pow_succ _ _).symm

/-- The loop operator of the dual of a tensor power `V^{⊗(n+1)}` is the `(n+1)`-st power of
the loop operator of the dual of `V`. -/
theorem loopOp_rightDual_tensorPow_succ (X : Center C) (V : C) (n : ℕ) :
    loopOp k X ((tensorPow V (n + 1))ᘁ : C) = loopOp k X (Vᘁ : C) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [pow_one]
    have e : ((V ⊗ 𝟙_ C)ᘁ : C) ≅ (Vᘁ : C) :=
      ⟨(ρ_ V).invᘁ, (ρ_ V).homᘁ, by rw [← comp_rightAdjointMate, Iso.hom_inv_id,
        rightAdjointMate_id], by rw [← comp_rightAdjointMate, Iso.inv_hom_id,
        rightAdjointMate_id]⟩
    exact loopOp_congr k X e
  | succ n ih =>
    show loopOp k X ((V ⊗ tensorPow V (n + 1))ᘁ : C) = _
    rw [loopOp_congr k X (rightDualTensorIso V (tensorPow V (n + 1))), loopOp_tensor, ih]
    exact (pow_succ' _ _).symm

end Linear

end genIndicator

end FrobeniusSchur

/-- The trace of an endomorphism of a vector space over an algebraically closed field is
integral over `ℤ` when the endomorphism is: its eigenvalues are roots of the same monic
polynomial. -/
theorem LinearMap.isIntegral_trace_of_isIntegral {K W : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] {E : Module.End K W} (hE : IsIntegral ℤ E) :
    IsIntegral ℤ (LinearMap.trace K W E) := by
  by_cases hfin : Module.Finite K W
  · rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits E.charpoly)]
    refine IsIntegral.multiset_sum fun μ hμ => ?_
    have hroot : E.charpoly.IsRoot μ :=
      (Polynomial.mem_roots (LinearMap.charpoly_monic E).ne_zero).1 hμ
    obtain ⟨v, hv⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly E μ).2 hroot).exists_hasEigenvector
    obtain ⟨p, hp, hpE⟩ := hE
    refine ⟨p, hp, ?_⟩
    have h1 := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ K)) hv
    have h2 : Polynomial.aeval E (p.map (algebraMap ℤ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact hpE
    rw [h2, LinearMap.zero_apply] at h1
    rcases smul_eq_zero.1 h1.symm with h | h
    · rwa [Polynomial.eval_map] at h
    · exact absurd h hv.2
  · rw [LinearMap.trace, dif_neg, LinearMap.zero_apply]
    · exact isIntegral_zero
    · rintro ⟨s, ⟨b⟩⟩
      exact hfin (Module.Finite.of_basis b)

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory BraidRep genIndicator

section Trace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- For `n ≥ 0`, `ν^X_{0,n}(V)` is the trace of the `n`-th power of the loop operator of
`V`. -/
theorem genIndicator_zero_natCast_eq_trace (X : Center C) (V : C) (n : ℕ) :
    genIndicator k X V 0 n = LinearMap.trace k (X.1 ⟶ 𝟙_ C) (loopOp k X V ^ n) := by
  show LinearMap.trace k (X.1 ⟶ 𝟙_ C) (rotationPow k X V 0 n) = _
  rw [rotationPow, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
  rfl

/-- For `n ≥ 0`, `ν^X_{0,-n}(V)` is the trace of the `n`-th power of the loop operator of the
dual of `V`. -/
theorem genIndicator_zero_neg_natCast_eq_trace (X : Center C) (V : C) (n : ℕ) :
    genIndicator k X V 0 (-(n : ℤ)) =
      LinearMap.trace k (X.1 ⟶ 𝟙_ C) (loopOp k X (Vᘁ : C) ^ n) := by
  rcases n with _ | n
  · have h0 := genIndicator_zero_natCast_eq_trace k X V 0
    rw [Nat.cast_zero, pow_zero] at h0
    rw [Nat.cast_zero, neg_zero, pow_zero, h0]
  · have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    show LinearMap.trace k (X.1 ⟶ 𝟙_ C) (rotationPow k X V 0 (-((n + 1 : ℕ) : ℤ))) = _
    rw [rotationPow, if_neg hneg, neg_neg, Int.toNat_natCast]
    have h' : rotationInv k X V 0 = loopOp k X (Vᘁ : C) :=
      LinearMap.ext fun f => rotateInv_zero_eq_rotate_rightDual X V f
    rw [h']
    rfl

/-- **Integrality for `m = 0`.**  In a semisimple locally finite category over an algebraically
closed field with finitely many classes of simple objects, every generalized indicator
`ν^X_{0,l}(V)` is integral over `ℤ`: it is the trace of a power of the loop operator of `V`, or
of its dual when `l < 0`. -/
theorem isIntegral_genIndicator_zero [IsAlgClosed k] [TensorCat.IsLocallyFinite k C]
    [TensorCat.IsSemisimple C] [Finite (TensorCat.SimpleClass C)] (X : Center C) (V : C) (l : ℤ) :
    IsIntegral ℤ (genIndicator k X V 0 l) := by
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [genIndicator_zero_natCast_eq_trace]
    exact LinearMap.isIntegral_trace_of_isIntegral ((isIntegral_loopOp k X V).pow n)
  · rw [genIndicator_zero_neg_natCast_eq_trace]
    exact LinearMap.isIntegral_trace_of_isIntegral ((isIntegral_loopOp k X (Vᘁ : C)).pow n)

end Trace

end FrobeniusSchur
