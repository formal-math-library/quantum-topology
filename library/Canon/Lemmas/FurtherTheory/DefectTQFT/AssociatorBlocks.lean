import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.TracePairing

/-!
# The partition functions of a tetrahedron and the associator

In bases of the spaces of triangles the entries of the partition functions of the two tetrahedra in
Barrett and Westbury's model of a spherical category are closed diagrams of the associator and of
its inverse.

## Main results

* `FurtherTheory.AssociatorBlocks.repr_neg`, `FurtherTheory.AssociatorBlocks.repr_pos`: the entries
  as closed diagrams.
* `FurtherTheory.AssociatorBlocks.repr_inverseOrZero_eq`: the entries of the tensor that represents
  a linear form under the trace pairing.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum
open scoped TensorProduct

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.AssociatorBlocks

/-- Of the colours of four faces with given edges a single one contributes to a sum. -/
theorem sum_ite_faces {α R : Type*} [Fintype α] [AddCommMonoid R] {T : α × α × α → Type*}
    [∀ x, Fintype (T x)] [DecidableEq (Σ x, T x)]
    (F : ∀ a b c d e f, T (d, f, b) → T (c, b, a) → T (d, e, c) → T (e, f, a) → R)
    (a b c d e f : α) (p : T (d, f, b)) (q : T (c, b, a)) (r : T (d, e, c)) (t : T (e, f, a)) :
    (∑ a', ∑ b', ∑ c', ∑ d', ∑ e', ∑ f', ∑ p', ∑ q', ∑ r', ∑ t',
      if (⟨(d, f, b), p⟩ : Σ x, T x) = ⟨(d', f', b'), p'⟩ ∧
          (⟨(c, b, a), q⟩ : Σ x, T x) = ⟨(c', b', a'), q'⟩ ∧
          (⟨(d, e, c), r⟩ : Σ x, T x) = ⟨(d', e', c'), r'⟩ ∧
          (⟨(e, f, a), t⟩ : Σ x, T x) = ⟨(e', f', a'), t'⟩ then
        F a' b' c' d' e' f' p' q' r' t'
      else 0) = F a b c d e f p q r t := by
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b, Fintype.sum_eq_single c,
    Fintype.sum_eq_single d, Fintype.sum_eq_single e, Fintype.sum_eq_single f,
    Fintype.sum_eq_single p, Fintype.sum_eq_single q, Fintype.sum_eq_single r,
    Fintype.sum_eq_single t, if_pos ⟨rfl, rfl, rfl, rfl⟩]
  all_goals
    intro x hx
    repeat refine Finset.sum_eq_zero fun _ _ => ?_
    refine if_neg fun h => hx ?_
    simp only [Sigma.ext_iff, Prod.mk.injEq] at h
    grind

/-- A sum over the colours of four faces that vanishes unless they agree on the six edges. -/
theorem sum_ite_faces_mul {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {T : α × α × α → Type*} [∀ x, Fintype (T x)] [DecidableEq (Σ x, T x)]
    (F : ∀ a b c d e f, T (d, f, b) → T (c, b, a) → T (d, e, c) → T (e, f, a) → R)
    (G : (Fin 4 → Σ x, T x) → R) :
    (∑ s : Fin 4 → Σ x, T x, (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ p, ∑ q, ∑ r, ∑ t,
      if s 1 = ⟨(d, f, b), p⟩ ∧ s 3 = ⟨(c, b, a), q⟩ ∧ s 0 = ⟨(d, e, c), r⟩ ∧
          s 2 = ⟨(e, f, a), t⟩ then
        F a b c d e f p q r t
      else 0) * G s) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ p, ∑ q, ∑ r, ∑ t, F a b c d e f p q r t *
        G ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] := by
  simp only [Finset.sum_mul]
  iterate 10 refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
  refine (Finset.sum_eq_single _ (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ _) h).trans
    (congrArg (· * _) (if_pos ⟨rfl, rfl, rfl, rfl⟩))
  rw [if_neg, zero_mul]
  rintro ⟨h1, h3, h0, h2⟩
  refine hs (funext fun i => ?_)
  fin_cases i
  exacts [h0, h1, h2, h3]

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The families `b` and `b'` are dual for the trace pairing. -/
def IsTraceDual {X Y : C} {ι : Type*} [DecidableEq ι] (b : ι → (X ⟶ Y)) (b' : ι → (Y ⟶ X)) :
    Prop :=
  ∀ i j, sphericalTrace k X (b i ≫ b' j) = if i = j then 1 else 0

section

variable {X Y : C} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a non-degenerate category a basis has a dual family. -/
theorem exists_isTraceDual (hC : IsNonDegenerate C) (b : Module.Basis ι k (X ⟶ Y)) :
    ∃ b' : ι → (Y ⟶ X), IsTraceDual (k := k) b b' := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  obtain ⟨e, e', he⟩ := exists_isDualPair_tracePairing k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC X Y
  obtain ⟨b', -, h⟩ := he.exists_dual_of_basis b
  refine ⟨b', fun i j => ?_⟩
  rw [sphericalTrace_eq_scalarTraceForm]
  refine (h (b i) j).trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply]

variable {b : Module.Basis ι k (X ⟶ Y)} {b' : ι → (Y ⟶ X)} (hb : IsTraceDual (k := k) b b')

include hb

/-- The trace with a member of the dual family is a coordinate. -/
theorem trace_comp_eq_repr (x : X ⟶ Y) (j : ι) : sphericalTrace k X (x ≫ b' j) = b.repr x j := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, hb _ j, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The dual family spans. -/
theorem isDualPair (hC : IsNonDegenerate C) :
    IsDualPair (tracePairing (sphericalTrace k) X Y) b b' := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [tracePairing_apply, trace_comp_eq_repr hb]
    exact b.sum_repr x
  · rw [← sub_eq_zero]
    refine eq_zero_of_scalarTraceForm_comp_eq_zero' k
      (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC _ fun x => ?_
    rw [← sphericalTrace_eq_scalarTraceForm, Preadditive.comp_sub, map_sub, sub_eq_zero]
    conv_rhs => rw [← b.sum_repr x]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
      map_sum, map_smul, smul_eq_mul, tracePairing_apply, trace_comp_eq_repr hb, mul_comm]

end

section Coordinates

variable {X Y Z W : C}

variable (k X Y) in
/-- The two trace pairings of a pair of objects are bijective together. -/
theorem bijective_tracePairing_comm :
    Function.Bijective (tracePairing (sphericalTrace k) Y X) ↔
      Function.Bijective (tracePairing (sphericalTrace k) X Y) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  have h : tracePairing (sphericalTrace k) Y X = (tracePairing (sphericalTrace k) X Y).flip :=
    LinearMap.ext₂ fun f g => sphericalTrace_comp_comm k f g
  rw [h]
  exact LinearMap.flip_bijective_iff₁

/-- The trace with the morphism that represents a linear form is the value of the form. -/
theorem tracePairing_inverseOrZero (h : Function.Bijective (tracePairing (sphericalTrace k) Y X))
    (φ : Module.Dual k (X ⟶ Y)) (x : X ⟶ Y) :
    tracePairing (sphericalTrace k) X Y x (inverseOrZero (tracePairing (sphericalTrace k) Y X) φ) =
      φ x := by
  rw [tracePairing_apply, sphericalTrace_comp_comm, inverseOrZero, dif_pos h]
  exact congrArg (fun ψ : Module.Dual k (X ⟶ Y) => ψ x)
    ((LinearEquiv.ofBijective _ h).apply_symm_apply φ)

/-- The entries of the tensor that represents a linear form are the values of the form on the
morphisms that represent the coordinates.  The category may be degenerate: both sides are zero where
a trace pairing is not bijective. -/
theorem repr_inverseOrZero_eq {ι κ : Type*} (b : Module.Basis ι k (X ⟶ Y))
    (b' : Module.Basis κ k (Z ⟶ W)) (φ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z))) (i : ι) (j : κ) :
    (b.tensorProduct b').repr (inverseOrZero (tracePairing₂ (sphericalTrace k) X Y Z W) φ) (i, j) =
      φ (inverseOrZero (tracePairing (sphericalTrace k) Y X) (b.coord i) ⊗ₜ[k]
        inverseOrZero (tracePairing (sphericalTrace k) W Z) (b'.coord j)) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  by_cases h : Function.Bijective (tracePairing₂ (sphericalTrace k) X Y Z W)
  · have : Nontrivial ((X ⟶ Y) ⊗[k] (Z ⟶ W)) :=
      ⟨⟨b.tensorProduct b' (i, j), 0, (b.tensorProduct b').ne_zero _⟩⟩
    obtain ⟨h₁, h₂⟩ := bijective_of_dualDistrib_map_bijective _ _ h
    rw [repr_tensorProduct_eq_tracePairing₂ (sphericalTrace k) b b'
      (fun i => inverseOrZero (tracePairing (sphericalTrace k) Y X) (b.coord i))
      (fun j => inverseOrZero (tracePairing (sphericalTrace k) W Z) (b'.coord j))
      (fun x _ => tracePairing_inverseOrZero ((bijective_tracePairing_comm k X Y).2 h₁) _ x)
      (fun x _ => tracePairing_inverseOrZero ((bijective_tracePairing_comm k Z W).2 h₂) _ x),
      inverseOrZero, dif_pos h]
    exact congrArg (fun ψ : Module.Dual k ((Y ⟶ X) ⊗[k] (W ⟶ Z)) => ψ _)
      ((LinearEquiv.ofBijective _ h).apply_symm_apply φ)
  · have h' : ¬ (Function.Bijective (tracePairing (sphericalTrace k) Y X) ∧
        Function.Bijective (tracePairing (sphericalTrace k) W Z)) := fun ⟨h₁, h₂⟩ =>
      h (dualDistrib_map_bijective _ _ ((bijective_tracePairing_comm k X Y).1 h₁)
        ((bijective_tracePairing_comm k Z W).1 h₂))
    rw [inverseOrZero, dif_neg h]
    rcases not_and_or.1 h' with h' | h'
    · have : inverseOrZero (tracePairing (sphericalTrace k) Y X) = 0 := dif_neg h'
      simp [this]
    · have : inverseOrZero (tracePairing (sphericalTrace k) W Z) = 0 := dif_neg h'
      simp [this]

end Coordinates

section Tetrahedron

variable (hC : IsNonDegenerate C) (a b c d e f : {X : C // IsSimpleObject k X}) {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

include hC

/-- **The entries of the negative tetrahedron.**  In bases and their dual families the partition
function of the negative tetrahedron is the closed diagram with the associator. -/
theorem repr_neg {β₁ : Module.Basis ι k (f.1 ⟶ d.1 ⊗ b.1)} {δ₁ : ι → (d.1 ⊗ b.1 ⟶ f.1)}
    (h₁ : IsTraceDual (k := k) β₁ δ₁) {β₃ : Module.Basis κ k (b.1 ⟶ c.1 ⊗ a.1)}
    {δ₃ : κ → (c.1 ⊗ a.1 ⟶ b.1)} (h₃ : IsTraceDual (k := k) β₃ δ₃) (x₀ : e.1 ⟶ d.1 ⊗ c.1)
    (x₂ : f.1 ⟶ e.1 ⊗ a.1) (p : ι) (q : κ) :
    (β₁.tensorProduct β₃).repr ((categoryModel k C).neg a b c d e f (x₀ ⊗ₜ[k] x₂)) (p, q) =
      sphericalTrace k f.1 (x₂ ≫ x₀ ▷ a.1 ≫ (α_ d.1 c.1 a.1).hom ≫ d.1 ◁ δ₃ q ≫ δ₁ p) :=
  (repr_inverseOrZero_tracePairing₂ _ β₁ β₃ δ₁ δ₃ (isDualPair h₁ hC) (isDualPair h₃ hC)
    (trace_comp_eq_repr h₁) (trace_comp_eq_repr h₃) _ p q).trans
    (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)

/-- **The entries of the positive tetrahedron.**  In bases and their dual families the partition
function of the positive tetrahedron is the closed diagram with the inverse of the associator. -/
theorem repr_pos {β₀ : Module.Basis ι k (e.1 ⟶ d.1 ⊗ c.1)} {δ₀ : ι → (d.1 ⊗ c.1 ⟶ e.1)}
    (h₀ : IsTraceDual (k := k) β₀ δ₀) {β₂ : Module.Basis κ k (f.1 ⟶ e.1 ⊗ a.1)}
    {δ₂ : κ → (e.1 ⊗ a.1 ⟶ f.1)} (h₂ : IsTraceDual (k := k) β₂ δ₂) (x₁ : f.1 ⟶ d.1 ⊗ b.1)
    (x₃ : b.1 ⟶ c.1 ⊗ a.1) (r : ι) (t : κ) :
    (β₀.tensorProduct β₂).repr ((categoryModel k C).pos a b c d e f (x₁ ⊗ₜ[k] x₃)) (r, t) =
      sphericalTrace k f.1 (x₁ ≫ d.1 ◁ x₃ ≫ (α_ d.1 c.1 a.1).inv ≫ δ₀ r ▷ a.1 ≫ δ₂ t) :=
  (repr_inverseOrZero_tracePairing₂ _ β₀ β₂ δ₀ δ₂ (isDualPair h₀ hC) (isDualPair h₂ hC)
    (trace_comp_eq_repr h₀) (trace_comp_eq_repr h₂) _ r t).trans
    (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)

end Tetrahedron

end FurtherTheory.AssociatorBlocks
