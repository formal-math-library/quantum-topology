import Canon.DefectTQFT.TrivialRT.SphericalDatum
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.PointWeights
import Canon.Lemmas.DefectTQFT.TuraevViro.UnitModel
import Canon.Lemmas.FurtherTheory.DefectTQFT.AssociatorBlocks

/-!
# The weights of the points as closed diagrams

The coordinates of the point labels of the orbifold datum of a spherical category are the closed
diagrams of the associator and of its inverse, and as tensors they do not depend on the bases.

## Main results

* `FurtherTheory.PointWeights.weight_one`, `FurtherTheory.PointWeights.weight_neg_one`: the weights.
* `FurtherTheory.PointWeights.sum_weight_one`, `FurtherTheory.PointWeights.sum_weight_neg_one`: the
  tensors.
* `FurtherTheory.PointWeights.weight_unit`: the weight of the unit object alone.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum DefectTQFT
open FurtherTheory.AssociatorBlocks
open scoped TensorProduct

universe u u₁ v₁

noncomputable section

namespace FurtherTheory.PointWeights

open Finset in
theorem sum_reverse {P Q R T M : Type*} [Fintype P] [Fintype Q] [Fintype R] [Fintype T]
    [AddCommMonoid M] (F : P → Q → R → T → M) :
    ∑ p, ∑ q, ∑ r, ∑ t, F p q r t = ∑ t, ∑ r, ∑ q, ∑ p, F p q r t :=
  (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans
    (sum_comm.trans (sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans
      (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))))

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i))

attribute [local instance] IsAdditiveSpherical.finite_hom

variable (k) in
/-- The basis of `Hom(S b, S a ⊗ S c)` in whose terms the weights are given. -/
abbrev basis (a b c : Fin N) :
    Module.Basis (Fin (Module.finrank k (S b ⟶ S a ⊗ S c))) k (S b ⟶ S a ⊗ S c) :=
  Module.finBasis k (S b ⟶ S a ⊗ S c)

variable {S} in
/-- The coordinate of vectors of the spaces `Hom(S b, S a ⊗ S c)` at a basis vector. -/
abbrev coord (w : ∀ x : Fin N × Fin N × Fin N, S x.2.1 ⟶ S x.1 ⊗ S x.2.2)
    (t : TriangleColour k S) : k :=
  (Module.finBasis k (S t.1.2.1 ⟶ S t.1.1 ⊗ S t.1.2.2)).repr (w t.1) t.2

variable {S} in
/-- The coordinate of vectors of the spaces `Hom(S a ⊗ S c, S b)` at the vector that is dual to a
basis vector for the trace pairing. -/
abbrev dualCoord (v : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1)
    (t : TriangleColour k S) : k :=
  sphericalTrace k _ (Module.finBasis k (S t.1.2.1 ⟶ S t.1.1 ⊗ S t.1.2.2) t.2 ≫ v t.1)

/-- A sum with the weights of a point is one over the colours of the six edges and the indices at
the four faces. -/
theorem sum_weight_mul (ε : ℤˣ) (G : (Fin 4 → TriangleColour k S) → k) :
    ∑ s, sphericalPointWeight S hS ε s * G s =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, ∑ p, ∑ q, ∑ r, ∑ t,
        sphericalPointWeight S hS ε
          ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] *
        G ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] := by
  refine (sum_ite_faces_mul (T := fun x => Fin (Module.finrank k (S x.2.1 ⟶ S x.1 ⊗ S x.2.2)))
      _ G).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
  refine Eq.symm ?_
  rw [sphericalPointWeight]
  exact sum_ite_faces (T := fun x => Fin (Module.finrank k ((StateSum.categoryModel k C).H
    ⟨S x.1, hS _⟩ ⟨S x.2.1, hS _⟩ ⟨S x.2.2, hS _⟩))) _ a b c d e f p q r t

variable {S} {δ : ∀ a b c, Fin (Module.finrank k (S b ⟶ S a ⊗ S c)) → (S a ⊗ S c ⟶ S b)}
  (hδ : ∀ a b c, IsTraceDual (k := k) (basis k S a b c) (δ a b c)) (hC : IsNonDegenerate C)

include hδ hC

/-- **The positive point.**  The weight is the closed diagram of the associator. -/
theorem weight_one (a b c d e f : Fin N) (p q r t) :
    sphericalPointWeight S hS 1
        ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] =
      sphericalTrace k (S f) (basis k S e f a t ≫ basis k S d e c r ▷ S a ≫
        (α_ (S d) (S c) (S a)).hom ≫ S d ◁ δ c b a q ≫ δ d f b p) := by
  rw [sphericalPointWeight]
  refine (sum_ite_faces
    (T := fun x => Fin (Module.finrank k ((StateSum.categoryModel k C).H
      ⟨S x.1, hS _⟩ ⟨S x.2.1, hS _⟩ ⟨S x.2.2, hS _⟩))) _ a b c d e f p q r t).trans ?_
  exact (if_pos rfl).trans (((repr_inverseOrZero_eq _ _ _ _ _).trans
    (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm.trans (repr_neg hC ⟨S a, hS a⟩ ⟨S b, hS b⟩
      ⟨S c, hS c⟩ ⟨S d, hS d⟩ ⟨S e, hS e⟩ ⟨S f, hS f⟩ (hδ d f b) (hδ c b a) _ _ p q))

/-- **The negative point.**  The weight is the closed diagram of the inverse associator. -/
theorem weight_neg_one (a b c d e f : Fin N) (p q r t) :
    sphericalPointWeight S hS (-1)
        ![⟨(d, e, c), r⟩, ⟨(d, f, b), p⟩, ⟨(e, f, a), t⟩, ⟨(c, b, a), q⟩] =
      sphericalTrace k (S f) (basis k S d f b p ≫ S d ◁ basis k S c b a q ≫
        (α_ (S d) (S c) (S a)).inv ≫ δ d e c r ▷ S a ≫ δ e f a t) := by
  rw [sphericalPointWeight]
  refine (sum_ite_faces
    (T := fun x => Fin (Module.finrank k ((StateSum.categoryModel k C).H
      ⟨S x.1, hS _⟩ ⟨S x.2.1, hS _⟩ ⟨S x.2.2, hS _⟩))) _ a b c d e f p q r t).trans ?_
  exact (if_neg (by decide)).trans (((repr_inverseOrZero_eq _ _ _ _ _).trans
    (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm.trans (repr_pos hC ⟨S a, hS a⟩ ⟨S b, hS b⟩
      ⟨S c, hS c⟩ ⟨S d, hS d⟩ ⟨S e, hS e⟩ ⟨S f, hS f⟩ (hδ d e c) (hδ e f a) _ _ r t))

omit hδ

/-- **The tensor of the positive point** does not depend on the bases: it is the sum of the closed
diagrams of the associator over the colours of the edges. -/
theorem sum_weight_one (w₀ w₂ : ∀ x : Fin N × Fin N × Fin N, S x.2.1 ⟶ S x.1 ⊗ S x.2.2)
    (v₁ v₃ : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS 1 s *
        (coord w₀ (s 0) * dualCoord v₁ (s 1) * (coord w₂ (s 2) * dualCoord v₃ (s 3))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, sphericalTrace k (S f) (w₂ (e, f, a) ≫ w₀ (d, e, c) ▷ S a ≫
        (α_ (S d) (S c) (S a)).hom ≫ S d ◁ v₃ (c, b, a) ≫ v₁ (d, f, b)) := by
  choose δ hδ using fun a b c : Fin N => exists_isTraceDual hC (basis k S a b c)
  rw [sum_weight_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  conv_rhs =>
    rw [← (basis k S e f a).sum_repr (w₂ (e, f, a)), ← (basis k S d e c).sum_repr (w₀ (d, e, c)),
      ← (isDualPair (hδ c b a) hC).2 (v₃ (c, b, a)), ← (isDualPair (hδ d f b) hC).2 (v₁ (d, f, b))]
  simp only [weight_one hS hδ hC]
  simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp, map_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
  change _ * (_ * sphericalTrace k (S f) (basis k S d f b p ≫ v₁ (d, f, b)) *
    (_ * sphericalTrace k (S b) (basis k S c b a q ≫ v₃ (c, b, a)))) = _
  simp only [tracePairing_apply]
  ring!


/-- **The tensor of the negative point** is that of the inverse associator. -/
theorem sum_weight_neg_one (w₁ w₃ : ∀ x : Fin N × Fin N × Fin N, S x.2.1 ⟶ S x.1 ⊗ S x.2.2)
    (v₀ v₂ : ∀ x : Fin N × Fin N × Fin N, S x.1 ⊗ S x.2.2 ⟶ S x.2.1) :
    ∑ s : Fin 4 → TriangleColour k S, sphericalPointWeight S hS (-1) s *
        (dualCoord v₀ (s 0) * coord w₁ (s 1) * (dualCoord v₂ (s 2) * coord w₃ (s 3))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, sphericalTrace k (S f) (w₁ (d, f, b) ≫ S d ◁ w₃ (c, b, a) ≫
        (α_ (S d) (S c) (S a)).inv ≫ v₀ (d, e, c) ▷ S a ≫ v₂ (e, f, a)) := by
  choose δ hδ using fun a b c : Fin N => exists_isTraceDual hC (basis k S a b c)
  rw [sum_weight_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  conv_rhs =>
    rw [← (isDualPair (hδ e f a) hC).2 (v₂ (e, f, a)),
      ← (isDualPair (hδ d e c) hC).2 (v₀ (d, e, c)), ← (basis k S c b a).sum_repr (w₃ (c, b, a)),
      ← (basis k S d f b).sum_repr (w₁ (d, f, b))]
  simp only [weight_neg_one hS hδ hC]
  simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp, map_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul, smul_eq_mul]
  simp only [Finset.mul_sum]
  refine (sum_reverse _).trans ?_
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  change _ * (sphericalTrace k (S e) (basis k S d e c r ≫ v₀ (d, e, c)) * _ *
    (sphericalTrace k (S f) (basis k S e f a t ≫ v₂ (e, f, a)) * _)) = _
  simp only [tracePairing_apply]
  ring!

section Unit

open PreAbstractSimplicialComplex

omit hC

variable (k C) in
/-- The unit object alone has a single colour of a triangle. -/
theorem subsingleton_colour : Subsingleton (TriangleColour k fun _ : Fin 1 => 𝟙_ C) := by
  refine ⟨?_⟩
  rintro ⟨p, i⟩ ⟨p', i'⟩
  obtain rfl : p = p' := Subsingleton.elim p p'
  have hi : (i : ℕ) < 1 := i.isLt.trans_eq (UnitModel.finrank_unitSpace k (C := C))
  have hi' : (i' : ℕ) < 1 := i'.isLt.trans_eq (UnitModel.finrank_unitSpace k (C := C))
  exact congrArg (Sigma.mk p) (Fin.ext (by omega))

/-- With the unit object alone both points weigh one. -/
theorem weight_unit (ε : ℤˣ) (s : Fin 4 → TriangleColour k fun _ : Fin 1 => 𝟙_ C) :
    sphericalPointWeight (fun _ : Fin 1 => 𝟙_ C) (fun _ => isSimpleObject_unit k) ε s = 1 := by
  classical
  have := subsingleton_colour k C
  let c : Colouring k (fun _ : Fin 1 => (⟨𝟙_ C, isSimpleObject_unit k⟩ :
      {Y : C // IsSimpleObject k Y})) (skeleton (Fin 5) 3) fun _ => Finset.univ :=
    ⟨fun _ => ⟨0, Finset.mem_univ _⟩,
      fun _ => ⟨0, Nat.one_pos.trans_eq (UnitModel.finrank_unitSpace k (C := C)).symm⟩⟩
  let P : Set (Fin 4 → Fin 5) := {_f | ε = -1}
  refine (sphericalPointWeight_eq_tetrahedronWeight (fun _ : Fin 1 => 𝟙_ C) _ c P (sphereTet 0)
    Iff.rfl s (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)).trans ?_
  exact UnitModel.tetrahedronWeight_unit k P _ _

end Unit

end FurtherTheory.PointWeights

end
