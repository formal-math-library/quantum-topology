/-
The contraction rules of the open-closed state sum.
-/
import Canon.Lemmas.CategoryTheory.SymmetricWordMulti
import Canon.Lemmas.Frobenius.OpenClosed.Identities

/-!
# Contraction rules of the open-closed state sum

For a knowledgeable Frobenius object `(A, C, ι, ι*)` the morphisms with named arguments into `A`
and into `C` form monoids with zero, and the five ways in which two boundary pieces of a surface
can be glued become identities of products in these monoids.

## Main results

* `OpenClosedTFT.StateSum.contract_circles_ne`, `OpenClosedTFT.StateSum.contract_circles_same`.
* `OpenClosedTFT.StateSum.contract_intervals_ne`,
  `OpenClosedTFT.StateSum.contract_intervals_cycles`,
  `OpenClosedTFT.StateSum.contract_intervals_cycle`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj SymmetricWord
open scoped CategoryTheory.Obj

universe w w' v u

namespace SymmetricWord.Multi

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {ν : Type w} [DecidableEq ν] {X : ν → V} {M N : V}

/-- A product avoids a name which both factors avoid. -/
theorem Avoids.mul [MonObj M] {x : ν} {f g : Multi X M} (hf : Avoids x f) (hg : Avoids x g) :
    Avoids x (f * g) := (hf.tensor hg).map _

/-- The unit avoids every name. -/
theorem avoids_one [MonObj M] (x : ν) : Avoids x (1 : Multi X M) := avoids_point x _

/-- Contraction of a product where the second factor avoids both names. -/
theorem contract_mul_left [MonObj M] {a b : ν} (c : 𝟙_ V ⟶ X a ⊗ X b) (f : Multi X M)
    {g : Multi X M} (ha : Avoids a g) (hb : Avoids b g) :
    contract a b c (f * g) = contract a b c f * g := by
  rw [mul_def, contract_map, contract_tensor_left a b c f ha hb, mul_def]

/-- Contraction of a product where the first factor avoids both names. -/
theorem contract_mul_right [MonObj M] {a b : ν} (c : 𝟙_ V ⟶ X a ⊗ X b) {f : Multi X M}
    (g : Multi X M) (ha : Avoids a f) (hb : Avoids b f) :
    contract a b c (f * g) = f * contract a b c g := by
  rw [mul_def, contract_map, contract_tensor_right a b c g ha hb, mul_def]

/-- Contraction of two arguments which stand in front of an element. -/
theorem contract_atom_atom_tensor {a b : ν} (hab : a ≠ b) (c : 𝟙_ V ⟶ X a ⊗ X b)
    {g : Multi X N} (ha : Avoids a g) (hb : Avoids b g) :
    contract a b c (tensor (atom a) (tensor (atom b) g)) = Multi.map (insertPair c N) g := by
  rw [← tensor_assoc, contract_map, contract_tensor_left a b c _ ha hb,
    contract_atom_atom a b c hab, point_tensor, map_map]
  simp [insertPair]

/-- Contraction of two arguments which stand between two elements. -/
theorem contract_tensor_atom_atom_tensor {a b : ν} (hab : a ≠ b) (c : 𝟙_ V ⟶ X a ⊗ X b)
    {f : Multi X M} {g : Multi X N} (hfa : Avoids a f) (hfb : Avoids b f) (hga : Avoids a g)
    (hgb : Avoids b g) :
    contract a b c (tensor (tensor f (atom a)) (tensor (atom b) g)) =
      Multi.map (M ◁ insertPair c N ≫ (α_ M (X a) (X b ⊗ N)).inv) (tensor f g) := by
  have h : tensor (tensor f (atom a)) (tensor (atom b) g) =
      Multi.map (α_ M (X a) (X b ⊗ N)).inv (tensor f (tensor (atom a) (tensor (atom b) g))) := by
    rw [← tensor_assoc f, map_map]; simp
  rw [h, contract_map, contract_tensor_right a b c _ hfa hfb,
    contract_atom_atom_tensor hab c hga hgb, tensor_map, map_map]

end SymmetricWord.Multi

namespace OpenClosedTFT.StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- The unit object is a commutative monoid. -/
instance isCommMonObj_tensorUnit : IsCommMonObj (𝟙_ V) where
  mul_comm := by
    change (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom
    rw [braiding_tensorUnit_left]
    monoidal

variable (K : KnowledgeableFrobenius V) {γ : Type w} {α : Type w'}

/-- The object of a named piece: `C` for a circle, `A` for an interval. -/
@[implicit_reducible]
def pieceObj : γ ⊕ α → V
  | Sum.inl _ => K.C
  | Sum.inr _ => K.A

variable [DecidableEq γ] [DecidableEq α]

/-- The argument of a circle. -/
noncomputable abbrev circleArg (x : γ) : Multi (pieceObj K (γ := γ) (α := α)) K.C :=
  (Multi.atom (Sum.inl x : γ ⊕ α) : Multi (pieceObj K) (pieceObj K (Sum.inl x)))

/-- The argument of an interval. -/
noncomputable abbrev intervalArg (x : α) : Multi (pieceObj K (γ := γ) (α := α)) K.A :=
  (Multi.atom (Sum.inr x : γ ⊕ α) : Multi (pieceObj K) (pieceObj K (Sum.inr x)))

/-- Plugging the copairing of `C` into two circles. -/
noncomputable abbrev glueCirclesMap (x y : γ) {M : V} :
    Multi (pieceObj K (γ := γ) (α := α)) M → Multi (pieceObj K (γ := γ) (α := α)) M :=
  Multi.contract (Sum.inl x) (Sum.inl y) (copairing K.C)

/-- Plugging the copairing of `A` into two intervals. -/
noncomputable abbrev glueIntervalsMap (x y : α) {M : V} :
    Multi (pieceObj K (γ := γ) (α := α)) M → Multi (pieceObj K (γ := γ) (α := α)) M :=
  Multi.contract (Sum.inr x) (Sum.inr y) (copairing K.A)

variable {ν : Type*} [DecidableEq ν] {X : ν → V}

/-- The values of `ι`. -/
noncomputable abbrev push (u : Multi X K.C) : Multi X K.A := Multi.map K.ι u

/-- The values of `ι*`. -/
noncomputable abbrev pull (f : Multi X K.A) : Multi X K.C := Multi.map K.ιStar f

/-- The values of the counit of `C`. -/
noncomputable abbrev counitC (u : Multi X K.C) : Multi X (𝟙_ V) := Multi.map ε[K.C] u

/-- The values of the counit of `A`. -/
noncomputable abbrev counitA (f : Multi X K.A) : Multi X (𝟙_ V) := Multi.map ε[K.A] f

/-- The handle. -/
noncomputable abbrev handleElement : Multi X K.C := Multi.point (handle K.C)

/-- The image of the closed algebra is central. -/
theorem push_mul_comm (u : Multi X K.C) (f : Multi X K.A) :
    push K u * f = f * push K u := by
  rw [Multi.mul_def, Multi.mul_def, ← Multi.tensor_comm (push K u) f, Multi.map_map, push,
    Multi.map_tensor, Multi.map_map, Multi.map_map,
    IsKnowledgeable.knowledge (A := K.A) (C := K.C) (ι := K.ι) (ιStar := K.ιStar)]

/-- Adjointness. -/
theorem counitC_mul_pull (u : Multi X K.C) (f : Multi X K.A) :
    counitC K (u * pull K f) = counitA K (push K u * f) := by
  simp only [counitC, counitA, pull, push, Multi.mul_def, Multi.tensor_map, Multi.map_tensor,
    Multi.map_map, Category.assoc,
    IsKnowledgeable.duality (A := K.A) (C := K.C) (ι := K.ι) (ιStar := K.ιStar)]

/-- The adjoint is a trace. -/
theorem pull_mul_comm (f g : Multi X K.A) : pull K (f * g) = pull K (g * f) := by
  have h : (β_ K.A K.A).hom ≫ μ[K.A] ≫ K.ιStar = μ[K.A] ≫ K.ιStar := by
    refine pairing_cancel K.C ?_
    simp only [comp_whiskerRight, Category.assoc, duality_braided K.ι K.ιStar]
    have hk : (β_ K.A K.C).hom ≫ K.ι ▷ K.A ≫ μ[K.A] = K.A ◁ K.ι ≫ μ[K.A] := by
      rw [IsKnowledgeable.knowledge (A := K.A) (C := K.C) (ι := K.ι) (ιStar := K.ιStar),
        ← BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
    have e : μ[K.A] ▷ K.C ≫ K.A ◁ K.ι ≫ pairing K.A =
        𝟙 _ ⊗≫ K.A ◁ (K.A ◁ K.ι ≫ μ[K.A]) ≫ pairing K.A := by
      rw [← whisker_exchange_assoc, pairing, MonObj.mul_assoc_assoc]; monoidal
    rw [e]
    calc _ = (β_ K.A K.A).hom ▷ K.C ⊗≫ (K.A ◁ (K.A ◁ K.ι ≫ μ[K.A]) ≫ (β_ K.A K.A).hom) ≫
          pairing K.A := by
          rw [Category.assoc _ (β_ K.A K.A).hom, show (β_ K.A K.A).hom ≫ pairing K.A =
            pairing K.A from IsSymmetricFrobeniusObj.braiding_mul_counit K.A]
          monoidal
      _ = 𝟙 _ ⊗≫ ((β_ K.A K.A).hom ≫ (β_ K.A K.A).hom) ▷ K.C ⊗≫ K.A ◁ (β_ K.A K.C).hom ⊗≫
          (K.A ◁ K.ι) ▷ K.A ≫ μ[K.A] ▷ K.A ≫ pairing K.A := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
      _ = 𝟙 _ ⊗≫ K.A ◁ ((β_ K.A K.C).hom ≫ K.ι ▷ K.A ≫ μ[K.A]) ≫ pairing K.A := by
        rw [SymmetricCategory.symmetry, pairing, MonObj.mul_assoc_assoc]; monoidal
      _ = _ := by rw [hk]
  rw [pull, pull, Multi.mul_def, Multi.mul_def, ← Multi.tensor_comm g f, Multi.map_map,
    Multi.map_map, Multi.map_map, h]

/-- Gluing an argument of each of two pairings gives the pairing of the rest. -/
theorem contract_counit_counit {M : V} [FrobeniusObj M] [IsSymmetricFrobeniusObj M] {a b : ν}
    {c : 𝟙_ V ⟶ X a ⊗ X b} (ia : X a ⟶ M) (ib : X b ⟶ M) (hc : c ≫ (ia ⊗ₘ ib) = copairing M)
    (hab : a ≠ b) {F G : Multi X M} (hFa : F.Avoids a) (hFb : F.Avoids b) (hGa : G.Avoids a)
    (hGb : G.Avoids b) :
    Multi.contract a b c (Multi.map ε[M] (F * Multi.map ia (Multi.atom a)) *
        Multi.map ε[M] (G * Multi.map ib (Multi.atom b))) = Multi.map ε[M] (F * G) := by
  have hcomm : Multi.map ε[M] (G * Multi.map ib (Multi.atom b)) =
      Multi.map ε[M] (Multi.map ib (Multi.atom b) * G) := by
    rw [Multi.mul_def, Multi.mul_def, ← Multi.tensor_comm _ G, Multi.map_map, Multi.map_map,
      Multi.map_map, IsSymmetricFrobeniusObj.braiding_mul_counit]
  rw [hcomm]
  simp only [Multi.mul_def, Multi.map_tensor, Multi.tensor_map, Multi.map_map]
  rw [Multi.contract_map, Multi.contract_tensor_atom_atom_tensor hab _ hFa hFb hGa hGb,
    Multi.map_map]
  congr 1
  have e := pairing_glue M
  rw [← hc] at e
  rw [← cancel_epi ((ρ_ M).hom ▷ M)]
  simp only [pairing] at e
  rw [← e, Multi.insertPair]
  simp only [show μ[𝟙_ V] = (λ_ (𝟙_ V)).hom from rfl, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (M ◁ (c ≫ ia ▷ X b)) ▷ M ⊗≫
        (pairing M ▷ (X b ⊗ M) ≫ 𝟙_ V ◁ (ib ▷ M)) ⊗≫ pairing M ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A commutative Frobenius object is symmetric. -/
theorem isSymmetricFrobeniusObj_closed : IsSymmetricFrobeniusObj K.C :=
  ⟨by rw [IsCommMonObj.mul_comm_assoc]⟩

attribute [local instance] isSymmetricFrobeniusObj_closed

/-- Gluing circles of two components merges them. -/
theorem contract_circles_ne {x y : γ} (h : x ≠ y)
    {F G : Multi (pieceObj K (γ := γ) (α := α)) K.C} (hFx : F.Avoids (.inl x))
    (hFy : F.Avoids (.inl y)) (hGx : G.Avoids (.inl x)) (hGy : G.Avoids (.inl y)) :
    glueCirclesMap K x y (counitC K (F * circleArg K x) * counitC K (G * circleArg K y)) =
      counitC K (F * G) := by
  have := contract_counit_counit (X := pieceObj K) (M := K.C) (a := Sum.inl x)
    (b := Sum.inl y) (c := copairing K.C) (𝟙 K.C) (𝟙 K.C)
    (by erw [id_tensorHom_id, Category.comp_id]) (fun e => h (Sum.inl.inj e)) hFx hFy hGx hGy
  erw [Multi.map_id, Multi.map_id] at this
  exact this

/-- Gluing two circles of one component adds a handle. -/
theorem contract_circles_same {x y : γ} (h : x ≠ y)
    {F : Multi (pieceObj K (γ := γ) (α := α)) K.C} (hFx : F.Avoids (.inl x))
    (hFy : F.Avoids (.inl y)) :
    glueCirclesMap K x y (F * circleArg K x * circleArg K y) = F * handleElement K := by
  rw [_root_.mul_assoc, glueCirclesMap, Multi.contract_mul_right _ _ hFx hFy,
    Multi.mul_def (circleArg K x), Multi.contract_map, Multi.contract_atom_atom _ _ _ (fun e => h (Sum.inl.inj e))]
  simp [handleElement, Multi.point]

/-- Gluing intervals of two components merges the components and the boundary cycles. -/
theorem contract_intervals_ne {x y : α} (h : x ≠ y)
    {F G : Multi (pieceObj K (γ := γ) (α := α)) K.C}
    {P Q : Multi (pieceObj K (γ := γ) (α := α)) K.A}
    (hFx : F.Avoids (.inr x)) (hFy : F.Avoids (.inr y)) (hGx : G.Avoids (.inr x))
    (hGy : G.Avoids (.inr y)) (hPx : P.Avoids (.inr x)) (hPy : P.Avoids (.inr y))
    (hQx : Q.Avoids (.inr x)) (hQy : Q.Avoids (.inr y)) :
    glueIntervalsMap K x y (counitC K (F * pull K (P * intervalArg K x)) *
        counitC K (G * pull K (Q * intervalArg K y))) =
      counitC K (F * G * pull K (P * Q)) := by
  rw [counitC_mul_pull, counitC_mul_pull, ← _root_.mul_assoc, ← _root_.mul_assoc]
  refine Eq.trans (b := counitA K (push K F * P * (push K G * Q))) ?_ ?_
  · have := contract_counit_counit (X := pieceObj K) (M := K.A) (a := Sum.inr x)
      (b := Sum.inr y) (c := copairing K.A) (𝟙 K.A) (𝟙 K.A)
      (by erw [id_tensorHom_id, Category.comp_id]) (fun e => h (Sum.inr.inj e))
      ((hFx.map K.ι).mul hPx) ((hFy.map K.ι).mul hPy) ((hGx.map K.ι).mul hQx)
      ((hGy.map K.ι).mul hQy)
    erw [Multi.map_id, Multi.map_id] at this
    exact this
  · rw [counitC_mul_pull, push, push, push, Multi.map_mul, _root_.mul_assoc, ← _root_.mul_assoc P,
      ← push_mul_comm K G P, _root_.mul_assoc, _root_.mul_assoc]

/-- Gluing intervals on two boundary cycles of one component gives one cycle and a handle. -/
theorem contract_intervals_cycles {x y : α} (h : x ≠ y)
    {P Q : Multi (pieceObj K (γ := γ) (α := α)) K.A}
    (hPx : P.Avoids (.inr x)) (hPy : P.Avoids (.inr y))
    (hQx : Q.Avoids (.inr x)) (hQy : Q.Avoids (.inr y)) :
    glueIntervalsMap K x y (pull K (P * intervalArg K x) * pull K (Q * intervalArg K y)) =
      pull K (P * Q) * handleElement K := by
  rw [pull_mul_comm K Q]
  simp only [pull, Multi.mul_def, Multi.map_tensor, Multi.tensor_map, Multi.map_map, glueIntervalsMap,
    handleElement, Multi.tensor_point, intervalArg]
  rw [Multi.contract_map, Multi.contract_tensor_atom_atom_tensor (fun e => h (Sum.inr.inj e)) _
    hPx hPy hQx hQy, Multi.map_map]
  congr 1
  have e := glue_differentCycles K.ι K.ιStar
  rw [← cancel_epi ((ρ_ K.A).hom ▷ K.A)]
  simp only [Category.assoc] at e ⊢
  rw [← e, Multi.insertPair]
  simp only [pieceObj, tensorHom_def]
  monoidal

/-- Gluing intervals on one boundary cycle cuts it in two. -/
theorem contract_intervals_cycle {x y : α} (h : x ≠ y)
    {P Q : Multi (pieceObj K (γ := γ) (α := α)) K.A}
    (hPx : P.Avoids (.inr x)) (hPy : P.Avoids (.inr y))
    (hQx : Q.Avoids (.inr x)) (hQy : Q.Avoids (.inr y)) :
    glueIntervalsMap K x y (pull K (P * intervalArg K x * Q * intervalArg K y)) =
      pull K P * pull K Q := by
  have hx : Multi.map (β_ K.A K.A).hom (Multi.tensor (intervalArg K y) Q) =
      Multi.tensor Q (intervalArg K y) := Multi.tensor_comm _ _
  rw [_root_.mul_assoc, _root_.mul_assoc, glueIntervalsMap, pull, Multi.contract_map,
    Multi.contract_mul_right _ _ hPx hPy, Multi.mul_def (intervalArg K x), Multi.mul_def Q,
    ← hx]
  simp only [Multi.map_map, Multi.tensor_map]
  rw [Multi.contract_map, Multi.contract_atom_atom_tensor (fun e => h (Sum.inr.inj e)) _ hQx hQy]
  simp only [pull, Multi.mul_def, Multi.tensor_map, Multi.map_tensor, Multi.map_map]
  congr 1
  have e := glue_sameCycle K.ι K.ιStar
  simp only [whiskerLeft_comp, Category.assoc, Multi.insertPair, pieceObj] at e ⊢
  rw [e, tensorHom_def', Category.assoc]
  simp [whisker_exchange_assoc]

end OpenClosedTFT.StateSum
