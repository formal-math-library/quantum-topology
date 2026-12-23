/-
Canonical generators of the Lee homology of a cube of resolutions.
-/
import Canon.Lemmas.Khovanov.LeeCube
import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Canonical generators of Lee homology on an abstract cube of resolutions

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  In the basis of the points of `{1, -1}^circles`
Lee's differential preserves the colouring of the points of the diagram, and the enhanced states
whose two strands at every crossing carry different colours (the *alternating* ones) are neither
left nor entered by it.  Hence

* the value of a chain at an alternating colouring, `KhovanovB.LeeCube.coord`, vanishes on
  boundaries;
* the idempotent of an alternating colouring, `KhovanovB.LeeCube.canonicalCycle`, is a cycle;
* the values at the alternating colourings identify the homology with the functions on the
  alternating enhanced states (`KhovanovB.LeeCube.coordEquiv`), the classes of the idempotents
  being the dual basis;
* changing the label of the circle through a point multiplies the value at a colouring by the
  colour of that point (`KhovanovB.LeeCube.coord_flipMap`), so the canonical classes are the
  joint eigenvectors of these involutions.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

omit [∀ s, Fintype (Circ s)] in
/-- The weight matrix has no entry from an enhanced state whose two strands at every crossing
carry different colours. -/
theorem wMatrix_eq_zero_of_alternating_left (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {u : Σ s : Fin n → Bool, Circ s → Bool}
    (hu : ∀ c, col circleOf u (p c) ≠ col circleOf u (q c))
    (y : Σ s : Fin n → Bool, Circ s → Bool) : wMatrix circleOf p q u y = 0 := by
  by_contra hW
  obtain ⟨c₁, hc₁⟩ := exists_wEntry_ne_zero circleOf p q hW
  obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c₁ u y).1 hc₁
  exact hu c₁ (col_eq_of_mergeOrSplit (hMS u.1 y.1 c₁ a1 a2) (congrFun a3))

omit [∀ s, Fintype (Circ s)] in
/-- The weight matrix has no entry into an enhanced state whose two strands at every crossing
carry different colours. -/
theorem wMatrix_eq_zero_of_alternating_right (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {u : Σ s : Fin n → Bool, Circ s → Bool}
    (hu : ∀ c, col circleOf u (p c) ≠ col circleOf u (q c))
    (y : Σ s : Fin n → Bool, Circ s → Bool) : wMatrix circleOf p q y u = 0 := by
  by_contra hW
  obtain ⟨c₁, hc₁⟩ := exists_wEntry_ne_zero circleOf p q hW
  obtain ⟨a1, a2, a3⟩ := (wEntry_ne_zero_iff circleOf p q c₁ y u).1 hc₁
  have h1 := col_eq_of_mergeOrSplit (hMS y.1 u.1 c₁ a1 a2) (congrFun a3)
  apply hu c₁
  rw [a3]
  exact h1

/-- The value of a chain at the colouring `x` of the circles of a state: the coordinate of the
chain at `x` in the basis of the idempotents. -/
def coord (x : Σ s : Fin n → Bool, Circ s → Bool) :
    ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj x ∘ₗ (charMatrix Circ).vecMulLinear

/-- The coordinate of a vector at a generator is its entry in the product with the character
matrix. -/
theorem coord_eq (x : Σ s : Fin n → Bool, Circ s → Bool)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    coord x f = Matrix.vecMul f (charMatrix Circ) x :=
  rfl

/-- The value of a chain at a colouring is the sum of its coefficients at the labellings of the
same state, with the signs of the character table. -/
theorem coord_apply (x : Σ s : Fin n → Bool, Circ s → Bool)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    coord x f = ∑ ε : Circ x.1 → Bool, f ⟨x.1, ε⟩ * chi ε x.2 := by
  obtain ⟨s, κ⟩ := x
  rw [coord_eq, Matrix.vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp only [charMatrix, Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro ε _
    rw [charMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ ht, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- The value of a boundary at an alternating colouring is zero. -/
theorem coord_vecMul_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {x : Σ s : Fin n → Bool, Circ s → Bool}
    (hx : ∀ c, col circleOf x (p c) ≠ col circleOf x (q c))
    (g : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    coord x (Matrix.vecMul g (leeMatrix circleOf p q)) = 0 := by
  rw [coord_eq, Matrix.vecMul_vecMul, leeMatrix_mul_charMatrix circleOf p q hsurj hMS,
    ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
  exact Finset.sum_eq_zero fun y _ => by
    rw [wMatrix_eq_zero_of_alternating_right circleOf p q hMS hx, mul_zero]

/-- The idempotent of the colouring `x` of the circles of a state, as a chain: the row of the
inverse character table at `x`. -/
def canonicalCycle (x : Σ s : Fin n → Bool, Circ s → Bool) :
    (Σ s : Fin n → Bool, Circ s → Bool) → ℚ :=
  fun y => charInv Circ x y

/-- In the basis of the idempotents, the idempotent of `x` is the basis vector at `x`. -/
theorem vecMul_canonicalCycle_charMatrix (x : Σ s : Fin n → Bool, Circ s → Bool) :
    Matrix.vecMul (canonicalCycle x) (charMatrix Circ) = Pi.single x 1 := by
  have h : canonicalCycle x = Matrix.vecMul (Pi.single x 1) (charInv Circ) := by
    funext y
    rw [Matrix.single_one_vecMul]
    rfl
  rw [h, Matrix.vecMul_vecMul, charInv_mul_charMatrix, Matrix.vecMul_one]

/-- The value of the idempotent of `x` at a colouring `y` is `1` if `y = x` and `0` otherwise. -/
theorem coord_canonicalCycle (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    coord y (canonicalCycle x) = if y = x then 1 else 0 := by
  rw [coord_eq, vecMul_canonicalCycle_charMatrix, Pi.single_apply]

/-- The idempotent of an alternating colouring is a cycle of Lee's differential. -/
theorem vecMul_canonicalCycle_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {x : Σ s : Fin n → Bool, Circ s → Bool}
    (hx : ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)) :
    Matrix.vecMul (canonicalCycle x) (leeMatrix circleOf p q) = 0 := by
  have h : Matrix.vecMul (Matrix.vecMul (canonicalCycle x) (leeMatrix circleOf p q))
      (charMatrix Circ) = 0 := by
    rw [Matrix.vecMul_vecMul, leeMatrix_mul_charMatrix circleOf p q hsurj hMS,
      ← Matrix.vecMul_vecMul, vecMul_canonicalCycle_charMatrix, Matrix.single_one_vecMul]
    funext y
    exact wMatrix_eq_zero_of_alternating_left circleOf p q hMS hx y
  have h2 := congrArg (fun v => Matrix.vecMul v (charInv Circ)) h
  simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, charMatrix_mul_charInv, Matrix.mul_one,
    Matrix.zero_vecMul] at h2
  exact h2

/-- The values of a cycle of Lee's differential at the alternating colourings. -/
def coordAlternating (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) :
    LinearMap.ker (leeMatrix circleOf p q).vecMulLinear →ₗ[ℚ]
      ({x : Σ s : Fin n → Bool, Circ s → Bool //
        ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)} → ℚ) :=
  LinearMap.pi fun x => coord x.1 ∘ₗ (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear).subtype

/-- The coordinates of a cycle at the alternating generators are its coordinates `coord`. -/
theorem coordAlternating_apply (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (z : LinearMap.ker (leeMatrix circleOf p q).vecMulLinear)
    (x : {x : Σ s : Fin n → Bool, Circ s → Bool //
      ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)}) :
    coordAlternating circleOf p q z x = coord x.1 (z : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :=
  rfl

/-- The values of a boundary at the alternating colourings vanish. -/
theorem range_le_ker_coordAlternating (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    (LinearMap.range (leeMatrix circleOf p q).vecMulLinear).submoduleOf
      (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear) ≤
      LinearMap.ker (coordAlternating circleOf p q) := by
  rintro z ⟨g, hg⟩
  rw [LinearMap.mem_ker]
  funext x
  rw [coordAlternating_apply]
  have hg' : Matrix.vecMul g (leeMatrix circleOf p q) =
      (z : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) := hg
  rw [← hg', coord_vecMul_leeMatrix circleOf p q hsurj hMS x.2]
  rfl

/-- Every function on the alternating colourings is the family of values of a cycle, a
combination of idempotents. -/
theorem coordAlternating_surjective (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    Function.Surjective (coordAlternating circleOf p q) := by
  intro g
  refine ⟨⟨∑ x, g x • canonicalCycle x.1, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, Matrix.vecMulLinear_apply,
      vecMul_canonicalCycle_leeMatrix circleOf p q hsurj hMS x.2, smul_zero]
  · funext y
    rw [coordAlternating_apply]
    show coord y.1 (∑ x, g x • canonicalCycle x.1) = g y
    rw [map_sum, Finset.sum_eq_single y]
    · rw [map_smul, coord_canonicalCycle, if_pos rfl, smul_eq_mul, mul_one]
    · intro x _ hx
      rw [map_smul, coord_canonicalCycle, if_neg (fun h => hx (Subtype.ext h).symm), smul_zero]
    · intro h
      exact absurd (mem_univ _) h

/-- **Canonical coordinates on Lee homology.** The homology of Lee's differential on a cube of
resolutions is the space of functions on the alternating enhanced states: a class goes to the
values of any of its cycles at the alternating colourings. -/
noncomputable def coordEquiv (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) :
    (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear ⧸
      (LinearMap.range (leeMatrix circleOf p q).vecMulLinear).submoduleOf
        (LinearMap.ker (leeMatrix circleOf p q).vecMulLinear)) ≃ₗ[ℚ]
      ({x : Σ s : Fin n → Bool, Circ s → Bool //
        ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)} → ℚ) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (coordAlternating circleOf p q)
      (range_le_ker_coordAlternating circleOf p q hsurj hMS))
    (by
      have hs : Function.Surjective (Submodule.liftQ _ (coordAlternating circleOf p q)
          (range_le_ker_coordAlternating circleOf p q hsurj hMS)) := by
        intro g
        obtain ⟨z, hz⟩ := coordAlternating_surjective circleOf p q hsurj hMS g
        exact ⟨Submodule.Quotient.mk z, hz⟩
      refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
      rw [finrank_homology_leeMatrix circleOf p q hsurj hMS, Module.finrank_fintype_fun_eq_card]
      rfl)

/-- The canonical coordinates of the class of a cycle are its values at the alternating
colourings. -/
theorem coordEquiv_mk (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (z : LinearMap.ker (leeMatrix circleOf p q).vecMulLinear)
    (x : {x : Σ s : Fin n → Bool, Circ s → Bool //
      ∀ c, col circleOf x (p c) ≠ col circleOf x (q c)}) :
    coordEquiv circleOf p q hsurj hMS (Submodule.Quotient.mk z) x =
      coord x.1 (z : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :=
  rfl

section Flip

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- Changing the label of one circle multiplies the value of the monomial at a colouring by the
colour of that circle. -/
theorem chi_update_not {A : Type*} [Fintype A] [DecidableEq A] (ε κ : A → Bool) (a : A) :
    chi (Function.update ε a (!ε a)) κ = sg (κ a) * chi ε κ := by
  unfold chi
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (fun b => sg (ε b && κ b)) (mem_univ a), ← mul_assoc]
  congr 1
  · rw [Function.update_self]
    cases ε a <;> cases κ a <;> norm_num [sg]
  · refine Finset.prod_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

/-- The endomorphism of the chains that changes the label of the circle through the point
`pt`: multiplication by `x` on that circle. -/
def flipMap (circleOf : ∀ s, X → Circ s) (pt : X) :
    ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :=
  LinearMap.funLeft ℚ ℚ (CubeDegree.flip circleOf pt)

omit [Fintype X] [∀ s, Fintype (Circ s)] in
/-- The map `flipMap` composes a function of the generators with the change of label. -/
theorem flipMap_apply (circleOf : ∀ s, X → Circ s) (pt : X)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) (y : Σ s : Fin n → Bool, Circ s → Bool) :
    flipMap circleOf pt f y = f (CubeDegree.flip circleOf pt y) :=
  rfl

/-- Changing the label of the circle through a point commutes with Lee's differential. -/
theorem flipMap_vecMul_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c)) (pt : X)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    flipMap circleOf pt (Matrix.vecMul f (leeMatrix circleOf p q)) =
      Matrix.vecMul (flipMap circleOf pt f) (leeMatrix circleOf p q) := by
  funext y
  rw [flipMap_apply]
  simp only [Matrix.vecMul, dotProduct, flipMap_apply]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (CubeDegree.flip_flip circleOf pt))]
  refine Finset.sum_congr rfl fun x _ => ?_
  show f (CubeDegree.flip circleOf pt x) * leeMatrix circleOf p q (CubeDegree.flip circleOf pt x)
    (CubeDegree.flip circleOf pt y) = f (CubeDegree.flip circleOf pt x) * leeMatrix circleOf p q x y
  congr 1
  unfold leeMatrix
  rw [CubeDegree.cubeIncidence_flip circleOf p q hMS leeMul leeComul (by decide) (by decide)
    (by decide) (by decide) pt]

omit [Fintype X] in
/-- **The canonical coordinates are eigenfunctionals.** The value at a colouring `x` of a chain
with the label of the circle through `pt` changed is the value of the chain times the colour of
`pt` in `x`. -/
theorem coord_flipMap (circleOf : ∀ s, X → Circ s) (pt : X)
    (x : Σ s : Fin n → Bool, Circ s → Bool) (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    coord x (flipMap circleOf pt f) = sg (col circleOf x pt) * coord x f := by
  obtain ⟨s, κ⟩ := x
  rw [coord_apply, coord_apply, Finset.mul_sum]
  have hinv : Function.Involutive fun ε : Circ s → Bool =>
      Function.update ε (circleOf s pt) (!ε (circleOf s pt)) := by
    intro ε
    simp
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ hinv)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  rw [flipMap_apply, chi_update_not]
  have h1 : CubeDegree.flip circleOf pt
      ⟨s, Function.update ε (circleOf s pt) (!ε (circleOf s pt))⟩ = ⟨s, ε⟩ := by
    have := CubeDegree.flip_flip circleOf pt (⟨s, ε⟩ : Σ s : Fin n → Bool, Circ s → Bool)
    exact this
  rw [h1]
  show f ⟨s, ε⟩ * (sg (κ (circleOf s pt)) * chi ε κ) = sg (κ (circleOf s pt)) * (f ⟨s, ε⟩ * chi ε κ)
  exact mul_left_comm _ _ _

end Flip

end LeeCube

end KhovanovB
