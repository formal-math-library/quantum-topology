/-
Multiplicities of simple objects in a linear category with finitely many simple objects.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiplicities of simple objects

A simple basis of a linear category is a finite family of nonzero objects without maps between
two different ones such that every object is a finite sum of them.  The multiplicity of a member
in an object is additive, is monotone along monomorphisms, and the multiplicities in the image
under an additive functor are given by a matrix.

## Main definitions and results

* `FusionFieldTheory.Dualizable.SimpleBasis`: a simple basis.
* `FusionFieldTheory.Dualizable.SimpleBasis.mult`: the multiplicity of a member in an object.
* `FusionFieldTheory.Dualizable.SimpleBasis.mult_map`: multiplicities in the image under an
  additive functor.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits Module

universe w v u v' u'

/-- A simple basis of a linear category with finite-dimensional spaces of morphisms: finitely
many nonzero objects, with no nonzero maps between two different ones, of which every object is a
finite sum. -/
structure SimpleBasis (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] where
  /-- The index set. -/
  Index : Type
  /-- It is finite. -/
  [fintype : Fintype Index]
  /-- The members. -/
  obj : Index → C
  hom_finite : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  id_ne_zero : ∀ s, 𝟙 (obj s) ≠ 0
  eq_zero : ∀ {s t}, s ≠ t → ∀ f : obj s ⟶ obj t, f = 0
  exists_decomposition : ∀ X : C, ∃ (n : ℕ) (σ : Fin n → Index) (i : ∀ q, obj (σ q) ⟶ X)
    (p : ∀ q, X ⟶ obj (σ q)), (∀ q, i q ≫ p q = 𝟙 _) ∧ (∀ q r, q ≠ r → i q ≫ p r = 0) ∧
      ∑ q, p q ≫ i q = 𝟙 X

instance SimpleBasis.instFintypeIndex {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (S : SimpleBasis k C) : Fintype S.Index :=
  S.fintype

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The dimension of the maps into a finite sum is the sum of the dimensions of the maps into the
summands. -/
theorem finrank_hom_eq_sum {n : ℕ} {X T : C} {Y : Fin n → C} (i : ∀ q, Y q ⟶ X)
    (p : ∀ q, X ⟶ Y q) (hip : ∀ q, i q ≫ p q = 𝟙 _)
    (hne : ∀ q r, q ≠ r → i q ≫ p r = 0) (hsum : ∑ q, p q ≫ i q = 𝟙 X)
    [∀ q, Module.Finite k (T ⟶ Y q)] :
    finrank k (T ⟶ X) = ∑ q, finrank k (T ⟶ Y q) := by
  classical
  have e : (T ⟶ X) ≃ₗ[k] ∀ q, T ⟶ Y q :=
    { toFun := fun f q => f ≫ p q
      map_add' := fun f g => funext fun q => Preadditive.add_comp _ _ _ f g _
      map_smul' := fun c f => funext fun q => Linear.smul_comp _ _ _ c f _
      invFun := fun f => ∑ q, f q ≫ i q
      left_inv := fun f => by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, hsum, Category.comp_id]
      right_inv := fun f => funext fun r => by
        simp only [Preadditive.sum_comp, Category.assoc]
        rw [Finset.sum_eq_single r]
        · rw [hip, Category.comp_id]
        · intro q _ hq
          rw [hne q r hq, comp_zero]
        · simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

namespace SimpleBasis

variable (S : SimpleBasis k C)

/-- The dimension of the endomorphisms of a member is positive. -/
theorem finrank_end_pos (s : S.Index) : 0 < finrank k (S.obj s ⟶ S.obj s) := by
  have := S.hom_finite (S.obj s) (S.obj s)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨𝟙 _, S.id_ne_zero s⟩

/-- The multiplicity of a member in an object. -/
noncomputable def mult (s : S.Index) (X : C) : ℕ :=
  finrank k (S.obj s ⟶ X) / finrank k (S.obj s ⟶ S.obj s)

/-- The multiplicity of a member times the dimension of its endomorphisms is the dimension of the
maps from it. -/
theorem mult_mul (s : S.Index) (X : C) :
    S.mult s X * finrank k (S.obj s ⟶ S.obj s) = finrank k (S.obj s ⟶ X) := by
  classical
  obtain ⟨n, σ, i, p, hip, hne, hsum⟩ := S.exists_decomposition X
  have := fun q => S.hom_finite (S.obj s) (S.obj (σ q))
  have h : finrank k (S.obj s ⟶ X) =
      (∑ q, if s = σ q then 1 else 0) * finrank k (S.obj s ⟶ S.obj s) := by
    rw [finrank_hom_eq_sum i p hip hne hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [← hq, one_mul]
    · have : Subsingleton (S.obj s ⟶ S.obj (σ q)) :=
        ⟨fun a b => (S.eq_zero hq a).trans (S.eq_zero hq b).symm⟩
      rw [zero_mul, Module.finrank_zero_of_subsingleton]
  rw [mult, h, Nat.mul_div_cancel _ (S.finrank_end_pos s)]

/-- A member has multiplicity one in itself. -/
theorem mult_self (s : S.Index) : S.mult s (S.obj s) = 1 :=
  Nat.div_self (S.finrank_end_pos s)

/-- A member does not occur in another one. -/
theorem mult_of_ne {s t : S.Index} (h : s ≠ t) : S.mult s (S.obj t) = 0 := by
  have : Subsingleton (S.obj s ⟶ S.obj t) :=
    ⟨fun a b => (S.eq_zero h a).trans (S.eq_zero h b).symm⟩
  rw [mult, Module.finrank_zero_of_subsingleton, Nat.zero_div]

/-- Isomorphic objects have the same multiplicities. -/
theorem mult_congr (s : S.Index) {X Y : C} (e : X ≅ Y) : S.mult s X = S.mult s Y := by
  rw [mult, mult, (Linear.homCongr k (Iso.refl (S.obj s)) e).finrank_eq]

/-- Multiplicities are monotone along monomorphisms. -/
theorem mult_le_of_mono (s : S.Index) {X Y : C} (f : X ⟶ Y) [Mono f] :
    S.mult s X ≤ S.mult s Y := by
  have := S.hom_finite (S.obj s) Y
  refine Nat.div_le_div_right
    (LinearMap.finrank_le_finrank_of_injective (f := Linear.rightComp k (S.obj s) f) ?_)
  intro a b h
  exact (cancel_mono f).mp h

/-- A member with a nonzero map to an object occurs in it. -/
theorem mult_pos_of_ne_zero {s : S.Index} {X : C} (f : S.obj s ⟶ X) (hf : f ≠ 0) :
    0 < S.mult s X := by
  have := S.hom_finite (S.obj s) X
  refine Nat.pos_of_mul_pos_right (b := finrank k (S.obj s ⟶ S.obj s)) ?_
  rw [S.mult_mul]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩

/-- A member that occurs in an object has a nonzero map to it. -/
theorem exists_ne_zero_of_mult_pos {s : S.Index} {X : C} (h : 0 < S.mult s X) :
    ∃ f : S.obj s ⟶ X, f ≠ 0 := by
  have := S.hom_finite (S.obj s) X
  refine Module.finrank_pos_iff_exists_ne_zero (R := k).mp ?_
  rw [← S.mult_mul]
  exact Nat.mul_pos h (S.finrank_end_pos s)

/-- A nonzero map to an object out of another factors through a member occurring in the source. -/
theorem exists_component_ne_zero {X Y : C} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ (s : S.Index) (i : S.obj s ⟶ X), i ≫ f ≠ 0 := by
  obtain ⟨n, σ, i, p, -, -, hsum⟩ := S.exists_decomposition X
  by_contra h
  push Not at h
  refine hf ?_
  rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun q _ => by rw [Category.assoc, h (σ q) (i q), comp_zero]

/-- A member to which an object has a nonzero map occurs in that object. -/
theorem mult_pos_of_hom_to {s : S.Index} {X : C} (f : X ⟶ S.obj s) (hf : f ≠ 0) :
    0 < S.mult s X := by
  obtain ⟨t, i, hi⟩ := S.exists_component_ne_zero f hf
  obtain rfl : t = s := by
    by_contra h
    exact hi (S.eq_zero h _)
  exact S.mult_pos_of_ne_zero i fun h => hi (by rw [h, zero_comp])

/-- An object in which no member occurs is zero. -/
theorem id_eq_zero_of_mult_eq_zero {X : C} (h : ∀ s, S.mult s X = 0) : 𝟙 X = 0 := by
  by_contra hX
  obtain ⟨s, i, hi⟩ := S.exists_component_ne_zero (𝟙 X) hX
  exact (S.mult_pos_of_ne_zero i fun h' => hi (by rw [h', zero_comp])).ne' (h s)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- The multiplicities in the image of an object under an additive functor are given by those in
the images of the members. -/
theorem mult_map (T : SimpleBasis k D) (F : C ⥤ D) [F.Additive] (u : T.Index) (X : C) :
    T.mult u (F.obj X) = ∑ s, S.mult s X * T.mult u (F.obj (S.obj s)) := by
  classical
  obtain ⟨n, σ, i, p, hip, hne, hsum⟩ := S.exists_decomposition X
  have := T.hom_finite
  have hS : ∀ s, S.mult s X = ∑ q, if s = σ q then 1 else 0 := by
    intro s
    have := fun q => S.hom_finite (S.obj s) (S.obj (σ q))
    refine Nat.eq_of_mul_eq_mul_right (S.finrank_end_pos s) ?_
    rw [S.mult_mul, finrank_hom_eq_sum i p hip hne hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← S.mult_mul s (S.obj (σ q))]
    split_ifs with hq
    · rw [← hq, S.mult_self]
    · rw [S.mult_of_ne hq]
  have hT : T.mult u (F.obj X) = ∑ q, T.mult u (F.obj (S.obj (σ q))) := by
    refine Nat.eq_of_mul_eq_mul_right (T.finrank_end_pos u) ?_
    rw [T.mult_mul, Finset.sum_mul,
      finrank_hom_eq_sum (fun q => F.map (i q)) (fun q => F.map (p q))
        (fun q => by rw [← F.map_comp, hip, F.map_id])
        (fun q r h => by rw [← F.map_comp, hne q r h, F.map_zero])
        (by simp_rw [← F.map_comp]; rw [← F.map_sum, hsum, F.map_id])]
    exact Finset.sum_congr rfl fun q _ => (T.mult_mul _ _).symm
  rw [hT]
  simp_rw [hS, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end SimpleBasis

end FusionFieldTheory.Dualizable
