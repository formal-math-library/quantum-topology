/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Functional
import Canon.StateSum.SphericalTrace
import Canon.TensorCat.GFusion
import Canon.Lemmas.TensorNetwork.DualBases

/-!
# Labels and weights of the state sum of a graded category

The labels are the pairs of a degree and a representative of the simple objects of that degree.
`HQFT.StateSum.Reps` fixes the representatives and, for every triple of labels, a dual pair of
families of morphisms for the trace pairing, indexed by `ℕ` and zero beyond the rank, so that
one system of scalar weights serves every finite set of degrees.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum

variable (k : Type w) [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- Representatives of the simple objects in every degree, with dual pairs of families of
morphisms for every triple of them, indexed by `ℕ` and zero beyond the rank. -/
structure Reps (γ : Grading G C) where
  /-- The number of representatives of a degree. -/
  n : G → ℕ
  /-- The representatives. -/
  S : ∀ a, Fin (n a) → C
  isRepresentative : ∀ a, γ.IsRepresentativeSimples k a (S a)
  /-- The families of morphisms `S b ⟶ S a ⊗ S c`. -/
  B : ∀ a b c : (Σ g, Fin (n g)), ℕ → (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)
  /-- The families of morphisms `S a ⊗ S c ⟶ S b`. -/
  B' : ∀ a b c : (Σ g, Fin (n g)), ℕ → (S a.1 a.2 ⊗ S c.1 c.2 ⟶ S b.1 b.2)
  isDualPair : ∀ a b c, IsDualPair
    (_root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) (S b.1 b.2)
      (S a.1 a.2 ⊗ S c.1 c.2))
    (fun i : Fin (Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2)) => B a b c i)
    (fun i => B' a b c i)
  B_eq_zero : ∀ a b c i, Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2) ≤ i → B a b c i = 0
  B'_eq_zero : ∀ a b c i,
    Module.finrank k (S b.1 b.2 ⟶ S a.1 a.2 ⊗ S c.1 c.2) ≤ i → B' a b c i = 0

variable {k} {γ : Grading G C} (R : Reps k γ)

/-- A label: a degree and a representative of that degree; the degree is its first component. -/
abbrev Reps.Label : Type w' :=
  Σ g, Fin (R.n g)

/-- The object of a label. -/
def Reps.obj (j : R.Label) : C :=
  R.S j.1 j.2

/-- The number of states of a triangle with the labels `a`, `b`, `c`. -/
def Reps.rank (a b c : R.Label) : ℕ :=
  Module.finrank k (R.obj b ⟶ R.obj a ⊗ R.obj c)

/-- The weight of a label: the dimension of its object. -/
def Reps.weight (j : R.Label) : k :=
  _root_.StateSum.sphericalTrace k (R.obj j) (𝟙 _)

/-- The weight of the positive tetrahedron. -/
def Reps.gp : _root_.StateSum.TetWeights k R.Label ℕ := fun a b c d e f i0 i1 i2 i3 =>
  _root_.StateSum.posWeightₗ (_root_.StateSum.sphericalTrace k) (R.obj a) (R.obj b) (R.obj c)
    (R.obj d) (R.obj e) (R.obj f) (R.B d f b i1) (R.B c b a i3) (R.B' d e c i0) (R.B' e f a i2)

/-- The weight of the negative tetrahedron. -/
def Reps.gn : _root_.StateSum.TetWeights k R.Label ℕ := fun a b c d e f i0 i1 i2 i3 =>
  _root_.StateSum.negWeightₗ (_root_.StateSum.sphericalTrace k) (R.obj a) (R.obj b) (R.obj c)
    (R.obj d) (R.obj e) (R.obj f) (R.B d e c i0) (R.B e f a i2) (R.B' d f b i1) (R.B' c b a i3)

end HQFT.StateSum

end
