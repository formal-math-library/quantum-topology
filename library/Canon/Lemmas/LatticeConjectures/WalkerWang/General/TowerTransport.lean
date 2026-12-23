import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels

/-!
# The junctions of a bundle as morphisms between labels

The morphism between two labels is the identity or zero, and a morphism between simple objects
has a scalar, which is multiplicative. The matrix of a morphism between junctions is such a
scalar, and a sum over junctions inserts the identity of a bundle.

## Main definitions

* `LatticeConjectures.simpleMap`, `LatticeConjectures.scalarOf`.

## Main results

* `LatticeConjectures.sum_scalarOf_junction`, `LatticeConjectures.junctionMap_eq_scalarOf`.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- The morphism between simple objects: the identity at equal labels, zero otherwise. -/
noncomputable def simpleMap (a b : M) : simpleObj T a ⟶ simpleObj T b :=
  if h : a = b then eqToHom (congrArg (simpleObj T) h) else 0

/-- The scalar of a morphism between simple objects. -/
noncomputable def scalarOf {a b : M} (h : simpleObj T a ⟶ simpleObj T b) : ℂ :=
  ∑ x : (simpleObj T b).carrier a, h a (gen T a) x

/-- The morphism between equal labels is the identity. -/
@[simp] theorem simpleMap_self (a : M) : simpleMap T a a = 𝟙 (simpleObj T a) :=
  (dif_pos rfl).trans (eqToHom_refl _ _)

/-- The morphism between different labels is zero. -/
theorem simpleMap_of_ne {a b : M} (h : a ≠ b) : simpleMap T a b = 0 :=
  dif_neg h

/-- The scalar of an endomorphism is its entry. -/
theorem scalarOf_eq_apply {a : M} (h : simpleObj T a ⟶ simpleObj T a) :
    scalarOf h = h a (gen T a) (gen T a) :=
  Fintype.sum_eq_single (gen T a) fun _ hx => absurd rfl hx

/-- The scalar of zero. -/
@[simp] theorem scalarOf_zero {a b : M} : scalarOf (0 : simpleObj T a ⟶ simpleObj T b) = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- The scalar is linear in sums. -/
theorem scalarOf_sum {ι : Type*} (s : Finset ι) {a b : M}
    (f : ι → (simpleObj T a ⟶ simpleObj T b)) :
    scalarOf (∑ i ∈ s, f i) = ∑ i ∈ s, scalarOf (f i) := by
  simp only [scalarOf, hom_sum_apply]
  exact Finset.sum_comm

/-- The scalar is linear in multiples. -/
theorem scalarOf_smul {a b : M} (r : ℂ) (h : simpleObj T a ⟶ simpleObj T b) :
    scalarOf (r • h) = r * scalarOf h := by
  simp only [scalarOf, hom_smul_apply, Finset.mul_sum]

/-- A morphism between simple objects is its scalar times the morphism between the labels. -/
theorem eq_scalarOf_smul {a b : M} (h : simpleObj T a ⟶ simpleObj T b) :
    h = scalarOf h • simpleMap T a b := by
  by_cases e : a = b
  · subst e
    rw [simpleMap_self, scalarOf_eq_apply]
    exact eq_scalar_smul_id h
  · rw [hom_simpleObj_eq_zero e h]
    simp

/-- The scalar is multiplicative. -/
theorem scalarOf_comp {a b c : M} (h : simpleObj T a ⟶ simpleObj T b)
    (h' : simpleObj T b ⟶ simpleObj T c) : scalarOf (h ≫ h') = scalarOf h * scalarOf h' := by
  by_cases e : a = b
  · subst e
    rw [scalarOf_eq_apply h]
    conv_lhs => rw [eq_scalar_smul_id h, Linear.smul_comp, Category.id_comp, scalarOf_smul]
  · rw [hom_simpleObj_eq_zero e h]
    simp

/-- The scalar of an adjoint. -/
theorem scalarOf_adjointHom {a b : M} (h : simpleObj T a ⟶ simpleObj T b) :
    scalarOf (adjointHom h) = star (scalarOf h) := by
  by_cases e : a = b
  · subst e
    rw [scalarOf_eq_apply, scalarOf_eq_apply]
    rfl
  · rw [hom_simpleObj_eq_zero e h, hom_simpleObj_eq_zero (Ne.symm e) (adjointHom _)]
    simp

/-- The scalar at a summand is the entry of a morphism out of a simple object. -/
theorem scalarOf_comp_coordinate {X : T.Obj} {a : M} (g : simpleObj T a ⟶ X)
    (x : X.carrier a) : scalarOf (g ≫ coordinate x) = g a (gen T a) x := by
  rw [scalarOf_eq_apply]
  conv_lhs => rw [hom_eq_sum_component g]
  simp only [Preadditive.sum_comp, Linear.smul_comp, component_comp_coordinate, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (congrArg (_ * ·) (Matrix.one_apply_eq _)).trans (mul_one _)

/-- The morphisms between labels are adjoint to each other. -/
theorem adjointHom_simpleMap (a b : M) : adjointHom (simpleMap T a b) = simpleMap T b a := by
  by_cases h : a = b
  · subst h
    rw [simpleMap_self, adjointHom_id]
  · rw [simpleMap_of_ne h, simpleMap_of_ne (Ne.symm h)]
    funext c
    exact Matrix.conjTranspose_zero

variable {X Y : T.Obj}

/-- Morphisms out of simple objects through the junctions of a bundle compose. -/
theorem sum_scalarOf_junction {t t' : M} (g : ∀ a, simpleObj T t ⟶ X ⊗ simpleObj T a)
    (h : ∀ a, X ⊗ simpleObj T a ⟶ simpleObj T t') :
    ∑ k : Junction T X, scalarOf (g k.2.1 ≫ coordinate k.2.2) *
        scalarOf (component k.2.2 ≫ h k.2.1) = scalarOf (∑ a, g a ≫ h a) := by
  simp only [← scalarOf_comp, Category.assoc]
  rw [Fintype.sum_sigma, scalarOf_sum]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Category.id_comp (h a), ← sum_coordinate_comp_component (X ⊗ simpleObj T a)]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, scalarOf_sum, Category.assoc]

/-- The matrix of a morphism between junctions as a scalar. -/
theorem junctionMap_eq_scalarOf (f : X ⟶ Y) (j : Junction T X) (j' : Junction T Y) :
    junctionMap f j j' = scalarOf
      (component j.2.2 ≫ (f ⊗ₘ simpleMap T j.2.1 j'.2.1) ≫ coordinate j'.2.2) := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨b', b, y⟩ := j'
  by_cases hb : a = b
  · subst hb
    by_cases ha : a' = b'
    · subst ha
      rw [junctionMap_mk, simpleMap_self, tensorHom_id, ← Category.assoc,
        scalarOf_comp_coordinate, component_comp_apply]
    · rw [hom_simpleObj_eq_zero ha (component x ≫ _), scalarOf_zero]
      exact dif_neg fun h => ha h.1.symm
  · rw [simpleMap_of_ne hb, MonoidalPreadditive.tensor_zero, Limits.zero_comp,
      Limits.comp_zero, scalarOf_zero]
    exact dif_neg fun h => hb h.2.symm

end LatticeConjectures
