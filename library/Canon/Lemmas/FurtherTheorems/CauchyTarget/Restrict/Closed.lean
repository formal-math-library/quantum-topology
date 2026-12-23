/-
Finite semisimple categories are closed under the completed tensor product.
-/
import Canon.Lemmas.DeligneMonoidal.UnitObject
import Canon.Lemmas.HandleCalculus.Dualizable.UnitScalar
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Cells
import Canon.Lemmas.Semisimple.SimpleRepresentatives
import Canon.Lemmas.TensorCat.DeligneGaussSum

/-!
# Completed tensor products of finite semisimple categories

Over an algebraically closed field the completed tensor product of two finite semisimple categories
is finite semisimple, its simple objects being the pure tensors of simple objects, and so is the
unit category of a completed tensor structure.

## Main results

* `TensorCat.IsKaroubiDeligneProduct.isFiniteSemisimpleCategory`: the product of two finite
  semisimple categories is finite semisimple.
* `FurtherTheorems.CauchyTarget.isFiniteSemisimpleCategory_tensorObj`: so is the tensor product of two
  finite semisimple objects of a completed tensor structure.
* `FurtherTheorems.CauchyTarget.isFiniteSemisimpleCategory_unit`: so is the unit category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple
open scoped TensorProduct

universe w v u u₁ u₂ u₃

/-- Morphisms between direct summands of finite direct sums form a finite-dimensional space when
those between the members of the sums do. -/
theorem CategoryTheory.finiteDimensional_hom_of_retract {k : Type w} [Field k] {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] {Z W : E} {n m : ℕ} {S : Fin n → E}
    {S' : Fin m → E} {into : ∀ i, Z ⟶ S i} {back : ∀ i, S i ⟶ Z} {into' : ∀ j, W ⟶ S' j}
    {back' : ∀ j, S' j ⟶ W} (hZ : ∑ i, into i ≫ back i = 𝟙 Z)
    (hW : ∑ j, into' j ≫ back' j = 𝟙 W) (h : ∀ i j, FiniteDimensional k (S i ⟶ S' j)) :
    FiniteDimensional k (Z ⟶ W) := by
  let F : (Z ⟶ W) →ₗ[k] ∀ (i : Fin n) (j : Fin m), S i ⟶ S' j :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (Linear.leftComp k _ (back i)).comp (Linear.rightComp k _ (into' j))
  refine FiniteDimensional.of_injective F fun f g hfg => ?_
  have key : ∀ f : Z ⟶ W, f = ∑ i, ∑ j, into i ≫ F f i j ≫ back' j := fun f => by
    have hF : ∀ i j, F f i j = back i ≫ f ≫ into' j := fun i j => rfl
    simp only [hF, Category.assoc]
    calc f = 𝟙 Z ≫ f ≫ 𝟙 W := by simp
      _ = _ := by
        simp only [← hZ, ← hW, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        exact Finset.sum_comm
  rw [key f, key g, hfg]

namespace TensorCat.IsKaroubiDeligneProduct

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} (h : IsKaroubiDeligneProduct k T)

include h

/-- There are no morphisms between pure tensors when there are none between the factors on one
side. -/
theorem eq_zero {X X' : C} {Y Y' : D} (h0 : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), f = 0 ∨ g = 0)
    (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero e
  | tmul f g => rcases h0 f g with h0 | h0 <;> simp [h0]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- The pure tensor of two objects with scalar endomorphisms has scalar endomorphisms. -/
theorem exists_eq_smul_id {X : C} {Y : D} (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hY : ∀ g : Y ⟶ Y, ∃ c : k, g = c • 𝟙 Y) (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) :
    ∃ c : k, φ = c • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul f g =>
    obtain ⟨a, rfl⟩ := hX f
    obtain ⟨b, rfl⟩ := hY g
    refine ⟨a * b, ?_⟩
    rw [TensorProduct.smul_tmul_smul, map_smul, he]
    exact congrArg _ (T.map_id (X, Y))
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩

/-- The pure tensor of two non-zero objects is not zero. -/
theorem id_ne_zero {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) : 𝟙 (T.obj (X, Y)) ≠ 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  intro h0
  have h1 : e (𝟙 X ⊗ₜ[k] 𝟙 Y) = 0 := (he _ _).trans ((T.map_id (X, Y)).trans h0)
  exact TensorProduct.tmul_ne_zero_of_field hX hY (e.map_eq_zero_iff.mp h1)

/-- The morphism spaces of a completed product are finite-dimensional when those of the factors
are. -/
theorem finiteDimensional_hom (hC : ∀ X X' : C, FiniteDimensional k (X ⟶ X'))
    (hD : ∀ Y Y' : D, FiniteDimensional k (Y ⟶ Y')) (Z W : E) : FiniteDimensional k (Z ⟶ W) := by
  obtain ⟨n, X, Y, into, back, hZ⟩ := h.exists_retract Z
  obtain ⟨m, X', Y', into', back', hW⟩ := h.exists_retract W
  refine finiteDimensional_hom_of_retract hZ hW fun i j => ?_
  obtain ⟨e, -⟩ := h.exists_homEquiv (X i) (X' j) (Y i) (Y' j)
  have := hC (X i) (X' j)
  have := hD (Y i) (Y' j)
  exact Module.Finite.equiv e

/-- **The completed product of finite semisimple categories** over an algebraically closed field is
finite semisimple. -/
theorem isFiniteSemisimpleCategory [IsAlgClosed k] [IsFiniteSemisimpleCategory C k]
    [IsFiniteSemisimpleCategory D k] : IsFiniteSemisimpleCategory E k := by
  obtain ⟨I, _, X, oX, hX0, hXs, dX⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := C) k
  obtain ⟨J, _, Y, oY, hY0, hYs, dY⟩ :=
    IsFiniteSemisimpleCategory.exists_homOrthogonal_family (C := D) k
  have := h.hasFiniteBiproducts
  let S : I × J → E := fun p => T.obj (X p.1, Y p.2)
  have o : HomOrthogonal S := fun p q hpq => ⟨fun φ ψ => by
    have h : ∀ φ : S p ⟶ S q, φ = 0 := h.eq_zero fun f g => by
      by_cases h1 : p.1 = q.1
      · exact Or.inr (oY.eq_zero (fun h2 => hpq (Prod.ext h1 h2)) g)
      · exact Or.inl (oX.eq_zero h1 f)
    rw [h φ, h ψ]⟩
  have hs : ∀ p (φ : S p ⟶ S p), ∃ c : k, φ = c • 𝟙 (S p) := fun p =>
    h.exists_eq_smul_id (hXs p.1) (hYs p.2)
  refine isFiniteSemisimpleCategory_of_family
    (h.finiteDimensional_hom IsFiniteSemisimpleCategory.finiteDimensional_hom
      IsFiniteSemisimpleCategory.finiteDimensional_hom)
    o (fun p => h.id_ne_zero (hX0 p.1) (hY0 p.2)) hs fun Z => ?_
  obtain ⟨n, A, B, into, back, hsum⟩ := h.exists_retract Z
  let DA := fun i => (dX (A i)).some
  let DB := fun i => (dY (B i)).some
  have key : ∀ i, ∑ t : Fin (DA i).n × Fin (DB i).n,
      T.map (Prod.mkHom ((DA i).π t.1) ((DB i).π t.2)) ≫
        T.map (Prod.mkHom ((DA i).ι t.1) ((DB i).ι t.2)) = 𝟙 (T.obj (A i, B i)) := by
    intro i
    obtain ⟨e, he⟩ := h.exists_homEquiv (A i) (A i) (B i) (B i)
    have h1 : ∀ t : Fin (DA i).n × Fin (DB i).n,
        T.map (Prod.mkHom ((DA i).π t.1) ((DB i).π t.2)) ≫
          T.map (Prod.mkHom ((DA i).ι t.1) ((DB i).ι t.2)) =
        e (((DA i).π t.1 ≫ (DA i).ι t.1) ⊗ₜ ((DB i).π t.2 ≫ (DB i).ι t.2)) := fun t => by
      rw [he, ← T.map_comp]
      rfl
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← map_sum, Fintype.sum_prod_type]
    simp_rw [← TensorProduct.tmul_sum, (DB i).total]
    rw [← TensorProduct.sum_tmul, (DA i).total, he]
    exact T.map_id (A i, B i)
  refine Decomposition.nonempty_of_sum_comp_eq_id o hs
    (T := Σ i : Fin n, Fin (DA i).n × Fin (DB i).n)
    (fun t => ((DA t.1).idx t.2.1, (DB t.1).idx t.2.2))
    (fun t => into t.1 ≫ T.map (Prod.mkHom ((DA t.1).π t.2.1) ((DB t.1).π t.2.2)))
    (fun t => T.map (Prod.mkHom ((DA t.1).ι t.2.1) ((DB t.1).ι t.2.2)) ≫ back t.1) ?_
  rw [Fintype.sum_sigma, ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Category.id_comp (back i), ← key i, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun t _ => by simp only [Category.assoc]

end TensorCat.IsKaroubiDeligneProduct

namespace FurtherTheorems.CauchyTarget

open HandleCalculus.CompletedTensor
open CategoryTheory.FinSemisimpleLinCat.Deligne (Line one unitCat smul_id_one_bijective)

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k)

/-- The tensor product of two finite semisimple objects of a completed tensor structure is finite
semisimple. -/
theorem isFiniteSemisimpleCategory_tensorObj [IsAlgClosed k] {C D : TwoVect.{u, u, u + 1} k}
    (hC : IsFiniteSemisimpleCategory (Ob C) k) (hD : IsFiniteSemisimpleCategory (Ob D) k) :
    IsFiniteSemisimpleCategory (Ob (V.monoidal.tensorObj C D)) k :=
  (V.box.isCompletedProduct C D).isFiniteSemisimpleCategory

/-- The generator of the unit category is not zero. -/
theorem id_unitObj_ne_zero : 𝟙 V.unitObj ≠ 0 := fun h0 => by
  let L : SemisimpleLinCat k := unitCat k
  let x : Ob (incl L) := one k
  have hx : (𝟙 x : x ⟶ x) ≠ 0 := fun h => one_ne_zero ((smul_id_one_bijective.{u, u + 1} k).1
    (show (1 : k) • 𝟙 (one.{u, u + 1} k) = (0 : k) • 𝟙 _ by
      rw [one_smul, zero_smul]; exact h))
  obtain ⟨e, he⟩ := (V.box.isCompletedProduct V.monoidal.tensorUnit.unit (incl L)).exists_homEquiv
    V.unitObj V.unitObj x x
  have h1 : 𝟙 (V.box.pure V.unitObj x) = 0 := by
    refine ((V.box.box _ (incl L)).map_id (V.unitObj, x)).symm.trans ((he _ _).symm.trans ?_)
    rw [h0, TensorProduct.zero_tmul, map_zero]
  have := linFunctor_additive (V.monoidal.tensorUnit.lApp (incl L))
  have h2 : 𝟙 ((linFunctor (V.monoidal.tensorUnit.lApp (incl L))).obj (V.box.pure V.unitObj x)) =
      0 := by
    refine ((linFunctor (V.monoidal.tensorUnit.lApp (incl L))).map_id _).symm.trans ?_
    rw [h1]
    exact Functor.map_zero _ _ _
  refine hx ?_
  rw [← (V.leftPure x).inv_hom_id, ← Category.id_comp (V.leftPure x).hom, h2, Limits.zero_comp,
    Limits.comp_zero]

/-- The endomorphisms of the generator of the unit category are the scalars. -/
theorem smul_id_unitObj_bijective : Function.Bijective fun a : k => a • 𝟙 V.unitObj :=
  ⟨TensorCat.smul_id_injective k (id_unitObj_ne_zero V), fun f =>
    (V.exists_smul_unitObj f).imp fun _ e => e.symm⟩

/-- Every object of the unit category is a finite direct sum of copies of the generator. -/
theorem nonempty_decomposition_unitObj (z : Ob V.monoidal.tensorUnit.unit) :
    Nonempty (Decomposition (fun _ : PUnit.{1} => V.unitObj) z) := by
  obtain ⟨n, into, back, h⟩ := V.unitObj_generates z
  exact Decomposition.nonempty_of_sum_comp_eq_id (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => V.exists_smul_unitObj) (fun _ : Fin n => PUnit.unit) into back h

/-- The unit category is finite semisimple. -/
theorem isFiniteSemisimpleCategory_unit :
    IsFiniteSemisimpleCategory (Ob V.monoidal.tensorUnit.unit) k := by
  refine isFiniteSemisimpleCategory_of_family (fun z w => ?_) (X := fun _ : PUnit.{1} => V.unitObj)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => id_unitObj_ne_zero V)
    (fun _ => V.exists_smul_unitObj) (nonempty_decomposition_unitObj V)
  obtain ⟨n, into, back, hz⟩ := V.unitObj_generates z
  obtain ⟨m, into', back', hw⟩ := V.unitObj_generates w
  exact finiteDimensional_hom_of_retract hz hw fun _ _ => Module.Finite.of_surjective
    (LinearMap.toSpanSingleton k _ (𝟙 V.unitObj)) (smul_id_unitObj_bijective V).2

end FurtherTheorems.CauchyTarget
