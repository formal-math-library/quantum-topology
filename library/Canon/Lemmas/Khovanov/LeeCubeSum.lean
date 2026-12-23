/-
The product of two cubes of resolutions with two circles merged: the cube of a connected sum.
-/
import Canon.Lemmas.Khovanov.LeeCubeProd
import Canon.Lemmas.Khovanov.LeeCubeSaddle

/-!
# The cube of a connected sum

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  A cube of resolutions with the states and the
points of the product of two cubes (`Canon/Lemmas/Khovanov/LeeCubeProd.lean`) is a *sum cube*
when, in every state, its circles are those of the product with the circle of the first factor
through a point `a` and the circle of the second factor through a point `b` merged
(`KhovanovB.LeeCube.IsSumCube`).  The saddle matrices between the product and the sum cube
(`Canon/Lemmas/Khovanov/LeeCubeSaddle.lean`) then give

* `KhovanovB.LeeCube.IsSumCube.mergeChain`: from a cycle of each factor, a cycle of the sum cube,
  of degree at least the sum of the degrees minus one, whose value at a colouring is the product
  of the values of the two cycles at its restrictions;
* `KhovanovB.LeeCube.IsSumCube.splitFunctional`: from a functional on each factor, a functional
  on the chains of the sum cube which vanishes on the boundaries if the two functionals do,
  vanishes in high degrees if they do, and whose value on the idempotent of a colouring is twice
  the product of the values on the idempotents of its restrictions.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n₁ n₂ : ℕ} {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
  {Circ₁ : (Fin n₁ → Bool) → Type*} {Circ₂ : (Fin n₂ → Bool) → Type*}
  [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)]
  {CircB : (Fin (n₁ + n₂) → Bool) → Type*} [∀ s, DecidableEq (CircB s)] [∀ s, Fintype (CircB s)]

/-- A cube of resolutions on the states and the points of the product of two cubes is a *sum
cube* when all three are cubes of merges and splits in which every circle has a point, and in
every state the circles of the third are those of the product with the circle through the point
`a` of the first cube and the circle through the point `b` of the second merged. -/
structure IsSumCube (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (cB : ∀ s, X₁ ⊕ X₂ → CircB s) (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂) (a : X₁) (b : X₂) :
    Prop where
  /-- Every circle of the first cube has a point. -/
  surj₁ : ∀ s, Function.Surjective (c₁ s)
  /-- Every circle of the second cube has a point. -/
  surj₂ : ∀ s, Function.Surjective (c₂ s)
  /-- Every circle of the sum cube has a point. -/
  surj : ∀ s, Function.Surjective (cB s)
  /-- The edges of the first cube are merges or splits. -/
  ms₁ : ∀ (s s' : Fin n₁ → Bool) (c : Fin n₁), s c = false → s' = Function.update s c true →
    MergeOrSplit (c₁ s) (c₁ s') (p₁ c) (q₁ c)
  /-- The edges of the second cube are merges or splits. -/
  ms₂ : ∀ (s s' : Fin n₂ → Bool) (c : Fin n₂), s c = false → s' = Function.update s c true →
    MergeOrSplit (c₂ s) (c₂ s') (p₂ c) (q₂ c)
  /-- The edges of the sum cube are merges or splits. -/
  ms : ∀ (s s' : Fin (n₁ + n₂) → Bool) (c : Fin (n₁ + n₂)), s c = false →
    s' = Function.update s c true →
    MergeOrSplit (cB s) (cB s') (prodPoint p₁ p₂ c) (prodPoint q₁ q₂ c)
  /-- The circles of the sum cube are those of the product with two circles merged. -/
  refines : ∀ s, Refines (prodCircleOf c₁ c₂ s) (cB s) (Sum.inl a) (Sum.inr b)

namespace IsSumCube

variable {c₁ : ∀ s, X₁ → Circ₁ s} {c₂ : ∀ s, X₂ → Circ₂ s} {cB : ∀ s, X₁ ⊕ X₂ → CircB s}
  {p₁ q₁ : Fin n₁ → X₁} {p₂ q₂ : Fin n₂ → X₂} {a : X₁} {b : X₂}

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] [∀ s, DecidableEq (CircB s)]
  [∀ s, Fintype (CircB s)] in
/-- The circle of the sum cube that contains a circle of the product. -/
noncomputable def circleMap (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b) (s : Fin (n₁ + n₂) → Bool)
    (C : ProdCirc Circ₁ Circ₂ s) : CircB s :=
  cB s (Function.surjInv (prodCircleOf_surjective h.surj₁ h.surj₂ s) C)

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] [∀ s, DecidableEq (CircB s)]
  [∀ s, Fintype (CircB s)] in
/-- The map of circles of a sum cube sends the circle of a point in the product cube to its
circle in the sum cube. -/
theorem circleMap_apply (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b) (s : Fin (n₁ + n₂) → Bool)
    (z : X₁ ⊕ X₂) : h.circleMap s (prodCircleOf c₁ c₂ s z) = cB s z :=
  (h.refines s).of_fine_eq (Function.surjInv_eq (prodCircleOf_surjective h.surj₁ h.surj₂ s) _)

/-- The colouring of the circles of the product cube induced by a colouring of the circles of
the sum cube. -/
noncomputable def pull (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) :
    Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool :=
  ⟨y.1, fun C => y.2 (h.circleMap y.1 C)⟩

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] [∀ s, DecidableEq (CircB s)]
  [∀ s, Fintype (CircB s)] in
/-- A colouring of the sum cube and the induced colouring of the product colour the points in
the same way. -/
theorem col_pull (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) :
    col (prodCircleOf c₁ c₂) (h.pull y) = col cB y :=
  funext fun z => congrArg y.2 (h.circleMap_apply y.1 z)

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] [∀ s, DecidableEq (CircB s)]
  [∀ s, Fintype (CircB s)] in
/-- The first component of the colouring induced by an alternating colouring of the sum cube is
alternating. -/
theorem col_prodFst_pull (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool}
    (hy : ∀ c, col cB y (prodPoint p₁ p₂ c) ≠ col cB y (prodPoint q₁ q₂ c)) (i : Fin n₁) :
    col c₁ (prodFst (h.pull y)) (p₁ i) ≠ col c₁ (prodFst (h.pull y)) (q₁ i) := by
  have h1 : ∀ z : X₁, col c₁ (prodFst (h.pull y)) z = col cB y (Sum.inl z) := fun z =>
    congrFun (h.col_pull y) (Sum.inl z)
  have h2 := hy (Fin.castAdd n₂ i)
  rw [prodPoint, prodPoint, Fin.addCases_left, Fin.addCases_left] at h2
  rw [h1, h1]
  exact h2

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] [∀ s, DecidableEq (CircB s)]
  [∀ s, Fintype (CircB s)] in
/-- The second component of the colouring induced by an alternating colouring of the sum cube is
alternating. -/
theorem col_prodSnd_pull (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool}
    (hy : ∀ c, col cB y (prodPoint p₁ p₂ c) ≠ col cB y (prodPoint q₁ q₂ c)) (j : Fin n₂) :
    col c₂ (prodSnd (h.pull y)) (p₂ j) ≠ col c₂ (prodSnd (h.pull y)) (q₂ j) := by
  have h1 : ∀ z : X₂, col c₂ (prodSnd (h.pull y)) z = col cB y (Sum.inr z) := fun z =>
    congrFun (h.col_pull y) (Sum.inr z)
  have h2 := hy (Fin.natAdd n₁ j)
  rw [prodPoint, prodPoint, Fin.addCases_right, Fin.addCases_right] at h2
  rw [h1, h1]
  exact h2

/-- The chain of the sum cube obtained from a chain of each factor: the image of their product
under the saddle matrix that merges the circles through `a` and `b`. -/
noncomputable def mergeChain (_h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (z₁ : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (z₂ : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) :
    (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℚ :=
  Matrix.vecMul (boxProd z₁ z₂)
    (saddleMatrix (prodCircleOf c₁ c₂) cB (Sum.inl a) (Sum.inr b))

/-- The chain built from two cycles is a cycle of the sum cube. -/
theorem vecMul_mergeChain_leeMatrix (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {z₁ : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ}
    {z₂ : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ}
    (hz₁ : Matrix.vecMul z₁ (leeMatrix c₁ p₁ q₁) = 0)
    (hz₂ : Matrix.vecMul z₂ (leeMatrix c₂ p₂ q₂) = 0) :
    Matrix.vecMul (h.mergeChain z₁ z₂)
      (leeMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂)) = 0 := by
  unfold mergeChain
  rw [Matrix.vecMul_vecMul, ← leeMatrix_mul_saddleMatrix (prodCircleOf c₁ c₂) cB
      (prodPoint p₁ p₂) (prodPoint q₁ q₂) (Sum.inl a) (Sum.inr b)
      (prodCircleOf_surjective h.surj₁ h.surj₂) h.surj
      (mergeOrSplit_prodCircleOf h.ms₁ h.ms₂) h.ms (fun s => Or.inl (h.refines s)),
    ← Matrix.vecMul_vecMul, vecMul_boxProd_leeMatrix c₁ c₂ p₁ q₁ p₂ q₂ h.surj₁ h.surj₂, hz₁, hz₂]
  have e1 : boxProd (Circ₁ := Circ₁) (Circ₂ := Circ₂) 0 z₂ = 0 := by
    funext x
    simp [boxProd]
  have e2 : boxProd (Circ₁ := Circ₁) (Circ₂ := Circ₂) (fun x => heightSign x * z₁ x) 0 = 0 := by
    funext x
    simp [boxProd]
  rw [e1, e2, add_zero, Matrix.zero_vecMul]

omit [∀ s, DecidableEq (CircB s)] in
/-- The chain built from two chains of degrees at least `m₁` and `m₂` has degree at least
`m₁ + m₂ - 1`. -/
theorem qDegree_of_mergeChain_ne_zero (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {z₁ : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ}
    {z₂ : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ} {m₁ m₂ : ℤ}
    (hz₁ : ∀ x, z₁ x ≠ 0 → m₁ ≤ CubeDegree.qDegree x)
    (hz₂ : ∀ x, z₂ x ≠ 0 → m₂ ≤ CubeDegree.qDegree x)
    {y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool} (hy : h.mergeChain z₁ z₂ y ≠ 0) :
    m₁ + m₂ - 1 ≤ CubeDegree.qDegree y := by
  unfold mergeChain at hy
  rw [Matrix.vecMul, dotProduct] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hx1 : boxProd z₁ z₂ x ≠ 0 := left_ne_zero_of_mul hx
  have hx2 := right_ne_zero_of_mul hx
  obtain ⟨-, hq⟩ := qDegree_of_saddleMatrix_ne_zero (prodCircleOf c₁ c₂) cB (Sum.inl a)
    (Sum.inr b) (prodCircleOf_surjective h.surj₁ h.surj₂) h.surj
    (fun s => Or.inl (h.refines s)) hx2
  have h1 := hz₁ _ (left_ne_zero_of_mul hx1)
  have h2 := hz₂ _ (right_ne_zero_of_mul hx1)
  rw [qDegree_prod x] at hq
  rcases hq with hq | hq <;> omega

/-- The value of the chain built from two chains at a colouring of the sum cube is the product of
the values of the two chains at the components of the induced colouring. -/
theorem coord_mergeChain (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (z₁ : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (z₂ : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ)
    (y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) :
    coord y (h.mergeChain z₁ z₂) =
      coord (prodFst (h.pull y)) z₁ * coord (prodSnd (h.pull y)) z₂ := by
  unfold mergeChain
  rw [coord_vecMul_saddleMatrix_of_refines (prodCircleOf c₁ c₂) cB (Sum.inl a) (Sum.inr b)
    (prodCircleOf_surjective h.surj₁ h.surj₂) h.surj (fun s => Or.inl (h.refines s)) y
    (h.refines y.1).1 (h.circleMap y.1) (h.circleMap_apply y.1)]
  exact coord_boxProd (h.pull y) z₁ z₂

/-- The functional on the chains of the sum cube obtained from a functional on the chains of each
factor: the product of the two functionals after the saddle matrix that splits the circle through
`a` and `b`. -/
noncomputable def splitFunctional (_h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ) :
    ((Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℚ) →ₗ[ℚ] ℚ :=
  boxFunctional φ₁ φ₂ ∘ₗ
    (saddleMatrix cB (prodCircleOf c₁ c₂) (Sum.inl a) (Sum.inr b)).vecMulLinear

/-- The functional built from two functionals that vanish on boundaries vanishes on the
boundaries of the sum cube. -/
theorem splitFunctional_vecMul_leeMatrix (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ}
    {φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ}
    (hφ₁ : ∀ g, φ₁ (Matrix.vecMul g (leeMatrix c₁ p₁ q₁)) = 0)
    (hφ₂ : ∀ g, φ₂ (Matrix.vecMul g (leeMatrix c₂ p₂ q₂)) = 0)
    (F : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℚ) :
    h.splitFunctional φ₁ φ₂
      (Matrix.vecMul F (leeMatrix cB (prodPoint p₁ p₂) (prodPoint q₁ q₂))) = 0 := by
  show boxFunctional φ₁ φ₂ (Matrix.vecMul (Matrix.vecMul F _) _) = 0
  rw [Matrix.vecMul_vecMul, leeMatrix_mul_saddleMatrix cB (prodCircleOf c₁ c₂)
      (prodPoint p₁ p₂) (prodPoint q₁ q₂) (Sum.inl a) (Sum.inr b) h.surj
      (prodCircleOf_surjective h.surj₁ h.surj₂) h.ms
      (mergeOrSplit_prodCircleOf h.ms₁ h.ms₂) (fun s => Or.inr (h.refines s)),
    ← Matrix.vecMul_vecMul]
  exact boxFunctional_vecMul_leeMatrix c₁ c₂ p₁ q₁ p₂ q₂ h.surj₁ h.surj₂ φ₁ φ₂ hφ₁ hφ₂ _

/-- The functional built from two functionals that vanish on the generators of degrees at least
`m₁` and `m₂` vanishes on the chains of the sum cube of degree at least `m₁ + m₂`. -/
theorem splitFunctional_eq_zero (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    {φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ}
    {φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ} {m₁ m₂ : ℤ}
    (hφ₁ : ∀ x, m₁ ≤ CubeDegree.qDegree x → φ₁ (Pi.single x 1) = 0)
    (hφ₂ : ∀ x, m₂ ≤ CubeDegree.qDegree x → φ₂ (Pi.single x 1) = 0)
    {F : (Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) → ℚ}
    (hF : ∀ y, F y ≠ 0 → m₁ + m₂ ≤ CubeDegree.qDegree y) :
    h.splitFunctional φ₁ φ₂ F = 0 := by
  show ∑ x, Matrix.vecMul F (saddleMatrix cB (prodCircleOf c₁ c₂) (Sum.inl a) (Sum.inr b)) x *
    (φ₁ (Pi.single (prodFst x) 1) * φ₂ (Pi.single (prodSnd x) 1)) = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : Matrix.vecMul F (saddleMatrix cB (prodCircleOf c₁ c₂) (Sum.inl a) (Sum.inr b)) x
      = 0
  · rw [hx, zero_mul]
  · rw [Matrix.vecMul, dotProduct] at hx
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨-, hq⟩ := qDegree_of_saddleMatrix_ne_zero cB (prodCircleOf c₁ c₂) (Sum.inl a)
      (Sum.inr b) h.surj (prodCircleOf_surjective h.surj₁ h.surj₂)
      (fun s => Or.inr (h.refines s)) (right_ne_zero_of_mul hy)
    have h1 := hF y (left_ne_zero_of_mul hy)
    rw [qDegree_prod x] at hq
    by_cases hd : m₁ ≤ CubeDegree.qDegree (prodFst x)
    · rw [hφ₁ _ hd, zero_mul, mul_zero]
    · have hd2 : m₂ ≤ CubeDegree.qDegree (prodSnd x) := by
        rcases hq with hq | hq <;> omega
      rw [hφ₂ _ hd2, mul_zero, mul_zero]

/-- The value of the functional built from two functionals on the idempotent of a colouring of
the sum cube: twice the product of the values of the two functionals on the idempotents of the
components of the induced colouring, up to the sign of the colour of the merged circle. -/
theorem splitFunctional_canonicalCycle (h : IsSumCube c₁ c₂ cB p₁ q₁ p₂ q₂ a b)
    (φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (y : Σ s : Fin (n₁ + n₂) → Bool, CircB s → Bool) :
    h.splitFunctional φ₁ φ₂ (canonicalCycle y) =
      2 * sg (y.2 (cB y.1 (Sum.inl a))) *
        (φ₁ (canonicalCycle (prodFst (h.pull y))) * φ₂ (canonicalCycle (prodSnd (h.pull y)))) := by
  obtain ⟨s, κ⟩ := y
  show boxFunctional φ₁ φ₂ (Matrix.vecMul (canonicalCycle ⟨s, κ⟩) _) = _
  rw [vecMul_canonicalCycle_saddleMatrix cB (prodCircleOf c₁ c₂) (Sum.inl a) (Sum.inr b) h.surj
    (prodCircleOf_surjective h.surj₁ h.surj₂) (fun s => Or.inr (h.refines s)) s
    (h.refines s).2.1 (h.circleMap s) (h.circleMap_apply s) κ, map_smul, smul_eq_mul]
  congr 1
  rw [← boxFunctional_boxProd, boxProd_canonicalCycle]
  rfl

end IsSumCube

end LeeCube

end KhovanovB
