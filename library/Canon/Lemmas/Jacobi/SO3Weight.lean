import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.TensorSum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The weight system of the cross product on Jacobi diagrams on a skeleton

The state sum of the alternating tensor on three colours (the structure constants of the Lie
algebra of the cross product) extends from graphs to diagrams on a skeleton: every site
contributes a factor computed from the colours of its legs. With the trace of the product of the
matrices of the colours along a circle this gives a linear functional on the space of closed
diagrams, and with the product of the coordinates of a vector a linear functional on the space of
open diagrams. They serve to compute with classes of diagrams and to show that they do not
vanish.
-/

noncomputable section

namespace Jacobi

open Equiv

/-- The alternating tensor on three colours is a structure tensor. -/
theorem isStructureTensor_epsilon (R : Type*) [CommRing R] :
    IsStructureTensor (epsilon R) :=
  ⟨epsilon_swap12 R, epsilon_swap23 R, epsilon_jacobi R⟩

namespace TangleDiagram

variable {R : Type*} [CommRing R] {S : Type} [Fintype S] {κ : S → SiteKind}

/-- The state sum of a diagram on a skeleton for the alternating tensor on three colours: the sum
over the colourings of the edges of the product of the values of the tensor at the trivalent
vertices and of the factors `φ s` of the sites, each evaluated on the list of the colours of the
legs at the site. -/
def so3Sum (φ : S → List (Fin 3) → R) (D : TangleDiagram S) : R :=
  ∑ c : D.L → Fin 3, D.graph.stateSum (epsilon R) c * ∏ s, φ s ((D.legs s).map c)

/-- The state sum takes the same value on identified diagrams when each factor respects the
placement of the legs at its site. -/
theorem so3Sum_iso (φ : S → List (Fin 3) → R)
    (hφ : ∀ s l l', (κ s).SameLegs l l' → φ s l = φ s l') {D E : TangleDiagram S}
    (h : Iso κ D E) : so3Sum φ E = so3Sum φ D :=
  tensorSum_iso (epsilon R) φ hφ h

/-- AS for the state sum. -/
theorem so3Sum_swapSlots (φ : S → List (Fin 3) → R) (D : TangleDiagram S) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) : so3Sum φ (D.swapSlots v i j) = - so3Sum φ D :=
  tensorSum_swapSlots (isStructureTensor_epsilon R) φ D v hij

/-- IHX for the state sum. -/
theorem so3Sum_ihx (φ : S → List (Fin 3) → R) (D : TangleDiagram S) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    so3Sum φ D = so3Sum φ (D.ihxSwap v w 1 hD (by decide)) +
      so3Sum φ (D.ihxSwap v w 2 hD (by decide)) :=
  tensorSum_ihx (isStructureTensor_epsilon R) φ D hD hvw

/-- STU for the state sum, when the factor of the site turns the exchange of two neighbouring
colours into the contraction with the alternating tensor. -/
theorem so3Sum_fuse (φ : S → List (Fin 3) → R) (D : TangleDiagram S) {s : S}
    {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q) (hl : D.legs s = l₁ ++ p :: q :: l₂)
    (hφ : ∀ (m₁ m₂ : List (Fin 3)) (a b : Fin 3),
      ∑ e, epsilon R e b a * φ s (m₁ ++ e :: m₂) =
        φ s (m₁ ++ a :: b :: m₂) - φ s (m₁ ++ b :: a :: m₂)) :
    so3Sum φ (D.fuse p q hpq) = so3Sum φ D - so3Sum φ (D.permLegs (Equiv.swap p q)) :=
  tensorSum_fuse (epsilon R) φ D hpq hl hφ

/-- The state sum as a sum over the colourings of the edges: if `q` maps the half-edges onto a
set `K` so that two half-edges have the same image exactly when they are equal or partners, then
the admissible colourings are the colourings of `K`. -/
theorem so3Sum_eq_sum_comp {K : Type*} [Fintype K] [DecidableEq K] (φ : S → List (Fin 3) → R)
    (D : TangleDiagram S) (q : HalfEdge D.V D.L → K) (hq : Function.Surjective q)
    (hq' : ∀ x y, q x = q y ↔ y = x ∨ y = D.graph.pair x) :
    so3Sum φ D = ∑ k : K → Fin 3, Diagram.vertexProd (epsilon R) (k ∘ q) *
      ∏ s, φ s ((D.legs s).map fun l => k (q (Sum.inr l))) :=
  tensorSum_eq_sum_comp (epsilon R) φ D q hq hq'

/-- The state sum with integral site factors is the image of the integral state sum. -/
theorem so3Sum_intCast (φ : S → List (Fin 3) → ℤ) (D : TangleDiagram S) :
    so3Sum (fun s l => ((φ s l : ℤ) : R)) D = ((so3Sum φ D : ℤ) : R) := by
  unfold so3Sum
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Int.cast_mul, Int.cast_prod]
  congr 1
  have h1 := Diagram.stateSum_ringHom (Int.castRingHom R) epsilonInt D.graph c
  have h2 : epsilon ℤ = epsilonInt := by
    funext a b d
    exact Int.cast_id
  rw [h2]
  exact h1

end TangleDiagram

namespace TangleSpace

variable (R : Type*) [CommRing R] {S : Type} [Fintype S] (κ : S → SiteKind)

/-- The linear functional on a space of diagrams without link relations given by the state sum
of the alternating tensor on three colours with site factors `φ`: each factor must respect the
placement of the legs at its site and, at a site on the skeleton, turn the exchange of two
neighbouring colours into the contraction with the alternating tensor. -/
def so3Lift (φ : S → List (Fin 3) → R) (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hiso : ∀ s l l', (κ s).SameLegs l l' → φ s l = φ s l')
    (hstu : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle →
      ∀ (m₁ m₂ : List (Fin 3)) (a b : Fin 3),
        ∑ e, epsilon R e b a * φ s (m₁ ++ e :: m₂) =
          φ s (m₁ ++ a :: b :: m₂) - φ s (m₁ ++ b :: a :: m₂)) :
    TangleSpace R κ →ₗ[R] R :=
  tensorLift R κ (isStructureTensor_epsilon R) φ hκ hiso hstu

/-- The functional of a state sum on the class of a diagram is the state sum of the diagram. -/
theorem so3Lift_of (φ : S → List (Fin 3) → R) (hκ) (hiso) (hstu) (D : TangleDiagram S) :
    so3Lift R κ φ hκ hiso hstu (of R κ D) = D.so3Sum φ :=
  tensorLift_of R κ (isStructureTensor_epsilon R) φ hκ hiso hstu D

end TangleSpace

section matrices

variable (R : Type*) [CommRing R]

/-- The commutator identity of the alternating tensor on three colours. -/
theorem epsilonInt_commutator : ∀ a b i k : Fin 3,
    ∑ e, epsilonInt e b a * epsilonInt e i k =
      ∑ j, epsilonInt a i j * epsilonInt b j k - ∑ j, epsilonInt b i j * epsilonInt a j k := by
  decide

/-- The matrix of the alternating tensor with its first colour fixed: the cross product with
the basis vector `a`, up to sign. -/
def so3Matrix (a : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => epsilon R a i j

/-- The commutator of two of the matrices is the contraction with the alternating tensor. -/
theorem sum_epsilon_smul_so3Matrix (a b : Fin 3) :
    ∑ e, epsilon R e b a • so3Matrix R e =
      so3Matrix R a * so3Matrix R b - so3Matrix R b * so3Matrix R a := by
  ext i k
  have h := congrArg (Int.cast : ℤ → R) (epsilonInt_commutator a b i k)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, so3Matrix,
    Matrix.of_apply, smul_eq_mul]
  exact h

/-- The trace of a product of matrices does not change when the factors are rotated. -/
theorem trace_prod_rotate {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n R))
    (k : ℕ) : Matrix.trace (l.rotate k).prod = Matrix.trace l.prod := by
  induction k generalizing l with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
    rcases l with _ | ⟨a, l⟩
    · rw [List.rotate_nil]
    · rw [List.rotate_cons_succ, ih, List.prod_append, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one, Matrix.trace_mul_comm]

/-- The factor of a circle of the skeleton: the trace of the product of the matrices of the
colours met along the circle. -/
def so3Loop (l : List (Fin 3)) : R :=
  Matrix.trace (l.map (so3Matrix R)).prod

/-- The factor of a circle does not depend on where the reading of the colours starts. -/
theorem so3Loop_rotate {l l' : List (Fin 3)} (h : l.IsRotated l') : so3Loop R l = so3Loop R l' := by
  obtain ⟨k, rfl⟩ := h
  rw [so3Loop, so3Loop, List.map_rotate, trace_prod_rotate]

/-- The factor of a circle turns the exchange of two neighbouring colours into the contraction
with the alternating tensor. -/
theorem so3Loop_stu (m₁ m₂ : List (Fin 3)) (a b : Fin 3) :
    ∑ e, epsilon R e b a * so3Loop R (m₁ ++ e :: m₂) =
      so3Loop R (m₁ ++ a :: b :: m₂) - so3Loop R (m₁ ++ b :: a :: m₂) := by
  simp only [so3Loop, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← Matrix.trace_sub, ← mul_sub, ← mul_assoc, ← mul_assoc, ← sub_mul,
    ← sum_epsilon_smul_so3Matrix, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The factor of a circle over any ring is the image of the integral one. -/
theorem so3Loop_intCast (l : List (Fin 3)) : so3Loop R l = ((so3Loop ℤ l : ℤ) : R) := by
  have h : ∀ a, so3Matrix R a = (Int.castRingHom R).mapMatrix (so3Matrix ℤ a) := by
    intro a
    ext i j
    simp [so3Matrix, epsilon]
  have h2 : (l.map (so3Matrix R)).prod =
      (Int.castRingHom R).mapMatrix (l.map (so3Matrix ℤ)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => h a)
  rw [so3Loop, so3Loop, h2]
  simp [Matrix.trace, Matrix.diag]

end matrices

variable (R : Type*) [CommRing R]

/-- The weight system of the Lie algebra of the cross product on closed diagrams: the state sum
of the alternating tensor on three colours, with the trace of the product of the matrices of the
colours of the legs along the Wilson loop. -/
def so3Closed : ClosedSpace R →ₗ[R] R :=
  TangleSpace.so3Lift R (fun _ : Unit => SiteKind.circle) (fun _ => so3Loop R)
    (fun _ h => by cases h) (fun _ _ _ h => so3Loop_rotate R h)
    (fun _ _ => so3Loop_stu R)

/-- The weight system on the class of a closed diagram is its state sum. -/
theorem so3Closed_of (D : TangleDiagram Unit) :
    so3Closed R (TangleSpace.of R _ D) = D.so3Sum fun _ => so3Loop R :=
  TangleSpace.so3Lift_of R _ _ _ _ _ D

/-- The weight system on the class of a closed diagram is the image of its integral state
sum. -/
theorem so3Closed_of_intCast (D : TangleDiagram Unit) :
    so3Closed R (TangleSpace.of R _ D) = ((D.so3Sum (fun _ => so3Loop ℤ) : ℤ) : R) := by
  rw [so3Closed_of, ← TangleDiagram.so3Sum_intCast]
  congr 1
  funext _ l
  exact so3Loop_intCast R l

/-- The weight system of the Lie algebra of the cross product on open diagrams, with every leg
evaluated on the vector `x`: the state sum of the alternating tensor on three colours, with the
product of the coordinates of `x` at the colours of the legs. -/
def so3Open (x : Fin 3 → R) : OpenSpace R →ₗ[R] R :=
  TangleSpace.so3Lift R (fun _ : Unit => SiteKind.asterisk) (fun _ l => (l.map x).prod)
    (fun _ h => by cases h) (fun _ _ _ h => (List.Perm.map x h).prod_eq)
    (fun _ h => by rcases h with h | h <;> cases h)

/-- The weight system on the class of an open diagram is its state sum. -/
theorem so3Open_of (x : Fin 3 → R) (D : TangleDiagram Unit) :
    so3Open R x (TangleSpace.of R _ D) = D.so3Sum fun _ l => (l.map x).prod :=
  TangleSpace.so3Lift_of R _ _ _ _ _ D

/-- The weight system on the class of an open diagram, through the integral state sums of its
graph. -/
theorem so3Open_of_intCast (x : Fin 3 → R) (D : TangleDiagram Unit) :
    so3Open R x (TangleSpace.of R _ D) = ∑ c : D.L → Fin 3,
      ((D.graph.stateSum epsilonInt c : ℤ) : R) * ((D.legs ()).map fun l => x (c l)).prod := by
  rw [so3Open_of, TangleDiagram.so3Sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.prod_unique, List.map_map]
  congr 1
  exact Diagram.stateSum_ringHom (Int.castRingHom R) epsilonInt D.graph c

end Jacobi
