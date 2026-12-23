/-
The product of two cubes of resolutions.
-/
import Canon.Lemmas.Khovanov.LeeCanonical

/-!
# The product of two cubes of resolutions

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`.  Two cubes of resolutions, with `n₁` and `n₂`
crossings, points `X₁` and `X₂` and circles `Circ₁`, `Circ₂`, have a product: the cube of the
disjoint union of the two diagrams.  Its crossings are those of the first cube followed by those
of the second, its points are `X₁ ⊕ X₂`, and the circles of a state are the circles of its two
restrictions.  Lee's complex of the product is the tensor product of the two complexes:

* `KhovanovB.LeeCube.prodCircleOf`, `KhovanovB.LeeCube.prodPoint`: the product cube;
* `KhovanovB.LeeCube.prodFst`, `KhovanovB.LeeCube.prodSnd`, `KhovanovB.LeeCube.prodPair_bijective`:
  the enhanced states of the product are the pairs of enhanced states;
* `KhovanovB.LeeCube.boxProd`: the product of two chains;
* `KhovanovB.LeeCube.leeMatrix_prod_apply`: Lee's incidence matrix of the product is
  `d₁ ⊗ 1 + (-1)^height ⊗ d₂`;
* `KhovanovB.LeeCube.qDegree_prod`, `KhovanovB.LeeCube.coord_boxProd`: degrees add and the values
  at colourings multiply.
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n₁ n₂ : ℕ} {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
  {Circ₁ : (Fin n₁ → Bool) → Type*} {Circ₂ : (Fin n₂ → Bool) → Type*}
  [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)]

/-- The restriction of a state of the product cube to the crossings of the first cube. -/
def stateL (s : Fin (n₁ + n₂) → Bool) : Fin n₁ → Bool := fun i => s (Fin.castAdd n₂ i)

/-- The restriction of a state of the product cube to the crossings of the second cube. -/
def stateR (s : Fin (n₁ + n₂) → Bool) : Fin n₂ → Bool := fun j => s (Fin.natAdd n₁ j)

/-- The circles of a state of the product cube: those of its two restrictions. -/
abbrev ProdCirc (Circ₁ : (Fin n₁ → Bool) → Type*) (Circ₂ : (Fin n₂ → Bool) → Type*)
    (s : Fin (n₁ + n₂) → Bool) : Type _ :=
  Circ₁ (stateL s) ⊕ Circ₂ (stateR s)

/-- The circle of a state of the product cube through a point. -/
def prodCircleOf (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s) (s : Fin (n₁ + n₂) → Bool) :
    X₁ ⊕ X₂ → ProdCirc Circ₁ Circ₂ s :=
  Sum.map (c₁ (stateL s)) (c₂ (stateR s))

/-- The points at the crossings of the product cube. -/
def prodPoint (p₁ : Fin n₁ → X₁) (p₂ : Fin n₂ → X₂) : Fin (n₁ + n₂) → X₁ ⊕ X₂ :=
  Fin.addCases (fun i => Sum.inl (p₁ i)) (fun j => Sum.inr (p₂ j))

/-- The first component of an enhanced state of the product cube. -/
def prodFst (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    Σ s : Fin n₁ → Bool, Circ₁ s → Bool :=
  ⟨stateL x.1, fun C => x.2 (Sum.inl C)⟩

/-- The second component of an enhanced state of the product cube. -/
def prodSnd (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    Σ s : Fin n₂ → Bool, Circ₂ s → Bool :=
  ⟨stateR x.1, fun C => x.2 (Sum.inr C)⟩

/-- The product of a chain of the first cube and a chain of the second. -/
def boxProd (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) :
    (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℚ :=
  fun x => u (prodFst x) * v (prodSnd x)

/-- The sign of an enhanced state: `-1` to the number of crossings smoothed by `1`. -/
def heightSign {n : ℕ} {Circ : (Fin n → Bool) → Type*}
    (x : Σ s : Fin n → Bool, Circ s → Bool) : ℚ :=
  (-1) ^ (univ.filter fun k => x.1 k = true).card

section SumMap

variable {Y₁ Y₂ A A' B B' : Type*}

/-- A merge of circles of the first summand is a merge of circles of the disjoint union. -/
theorem refines_sumMap_inl {f : Y₁ → A} {f' : Y₁ → A'} (g : Y₂ → B) {p q : Y₁}
    (h : Refines f f' p q) :
    Refines (Sum.map f g) (Sum.map f' g) (Sum.inl p) (Sum.inl q) := by
  refine ⟨fun e => h.1 (Sum.inl_injective e), congrArg Sum.inl h.2.1, ?_⟩
  rintro (u | u) (v | v)
  · simp only [Sum.map_inl, Sum.inl.injEq]
    exact h.2.2 u v
  · simp
  · simp
  · simp

/-- A merge of circles of the second summand is a merge of circles of the disjoint union. -/
theorem refines_sumMap_inr (f : Y₁ → A) {g : Y₂ → B} {g' : Y₂ → B'} {p q : Y₂}
    (h : Refines g g' p q) :
    Refines (Sum.map f g) (Sum.map f g') (Sum.inr p) (Sum.inr q) := by
  refine ⟨fun e => h.1 (Sum.inr_injective e), congrArg Sum.inr h.2.1, ?_⟩
  rintro (u | u) (v | v)
  · simp
  · simp
  · simp
  · simp only [Sum.map_inr, Sum.inr.injEq]
    exact h.2.2 u v

/-- A merge or split of the first summand is one of the disjoint union. -/
theorem mergeOrSplit_sumMap_inl {f : Y₁ → A} {f' : Y₁ → A'} (g : Y₂ → B) {p q : Y₁}
    (h : MergeOrSplit f f' p q) :
    MergeOrSplit (Sum.map f g) (Sum.map f' g) (Sum.inl p) (Sum.inl q) :=
  h.imp (refines_sumMap_inl g) (refines_sumMap_inl g)

/-- A merge or split of the second summand is one of the disjoint union. -/
theorem mergeOrSplit_sumMap_inr (f : Y₁ → A) {g : Y₂ → B} {g' : Y₂ → B'} {p q : Y₂}
    (h : MergeOrSplit g g' p q) :
    MergeOrSplit (Sum.map f g) (Sum.map f g') (Sum.inr p) (Sum.inr q) :=
  h.imp (refines_sumMap_inr f) (refines_sumMap_inr f)

/-- The coefficient of an edge map of the first summand of a disjoint union: the labels of the
circles of the second summand must agree. -/
theorem edgeCoeff_sumMap_inl [Fintype Y₁] [Fintype Y₂] [DecidableEq A]
    [DecidableEq B] (f : Y₁ → A) (f' : Y₁ → A') (g : Y₂ → B) (g' : Y₂ → B')
    (p q : Y₁) (m Δ : Bool → Bool → Bool → ℤ) (ℓ : A ⊕ B → Bool) (ℓ' : A' ⊕ B' → Bool) :
    edgeCoeff (Sum.map f g) (Sum.map f' g') (Sum.inl p) (Sum.inl q) m Δ ℓ ℓ' =
      if ∀ z, ℓ' (Sum.inr (g' z)) = ℓ (Sum.inr (g z)) then
        edgeCoeff f f' p q m Δ (fun a => ℓ (Sum.inl a)) (fun a => ℓ' (Sum.inl a)) else 0 := by
  unfold edgeCoeff
  have hiff : (∀ z : Y₁ ⊕ Y₂, Sum.map f g z ≠ Sum.map f g (Sum.inl p) →
      Sum.map f g z ≠ Sum.map f g (Sum.inl q) → ℓ' (Sum.map f' g' z) = ℓ (Sum.map f g z)) ↔
      (∀ z, ℓ' (Sum.inr (g' z)) = ℓ (Sum.inr (g z))) ∧
        (∀ z, f z ≠ f p → f z ≠ f q → ℓ' (Sum.inl (f' z)) = ℓ (Sum.inl (f z))) := by
    rw [Sum.forall]
    simp only [Sum.map_inl, Sum.map_inr, ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true,
      forall_const]
    exact and_comm
  by_cases h2 : ∀ z, ℓ' (Sum.inr (g' z)) = ℓ (Sum.inr (g z))
  · rw [if_pos h2]
    by_cases h1 : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (Sum.inl (f' z)) = ℓ (Sum.inl (f z))
    · rw [if_pos (hiff.2 ⟨h2, h1⟩), if_pos h1]
      by_cases hpq : f p = f q
      · have hpq' : Sum.map f g (Sum.inl p) = Sum.map f g (Sum.inl q) := congrArg Sum.inl hpq
        rw [if_pos hpq, if_pos hpq']
        rfl
      · have hpq' : ¬ Sum.map f g (Sum.inl p) = Sum.map f g (Sum.inl q) :=
          fun e => hpq (Sum.inl_injective e)
        rw [if_neg hpq, if_neg hpq']
        rfl
    · rw [if_neg (fun h => h1 (hiff.1 h).2), if_neg h1]
  · rw [if_neg (fun h => h2 (hiff.1 h).1), if_neg h2]

/-- The coefficient of an edge map of the second summand of a disjoint union: the labels of the
circles of the first summand must agree. -/
theorem edgeCoeff_sumMap_inr [Fintype Y₁] [Fintype Y₂] [DecidableEq A]
    [DecidableEq B] (f : Y₁ → A) (f' : Y₁ → A') (g : Y₂ → B) (g' : Y₂ → B')
    (p q : Y₂) (m Δ : Bool → Bool → Bool → ℤ) (ℓ : A ⊕ B → Bool) (ℓ' : A' ⊕ B' → Bool) :
    edgeCoeff (Sum.map f g) (Sum.map f' g') (Sum.inr p) (Sum.inr q) m Δ ℓ ℓ' =
      if ∀ z, ℓ' (Sum.inl (f' z)) = ℓ (Sum.inl (f z)) then
        edgeCoeff g g' p q m Δ (fun a => ℓ (Sum.inr a)) (fun a => ℓ' (Sum.inr a)) else 0 := by
  unfold edgeCoeff
  have hiff : (∀ z : Y₁ ⊕ Y₂, Sum.map f g z ≠ Sum.map f g (Sum.inr p) →
      Sum.map f g z ≠ Sum.map f g (Sum.inr q) → ℓ' (Sum.map f' g' z) = ℓ (Sum.map f g z)) ↔
      (∀ z, ℓ' (Sum.inl (f' z)) = ℓ (Sum.inl (f z))) ∧
        (∀ z, g z ≠ g p → g z ≠ g q → ℓ' (Sum.inr (g' z)) = ℓ (Sum.inr (g z))) := by
    rw [Sum.forall]
    simp only [Sum.map_inl, Sum.map_inr, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true,
      forall_const]
  by_cases h2 : ∀ z, ℓ' (Sum.inl (f' z)) = ℓ (Sum.inl (f z))
  · rw [if_pos h2]
    by_cases h1 : ∀ z, g z ≠ g p → g z ≠ g q → ℓ' (Sum.inr (g' z)) = ℓ (Sum.inr (g z))
    · rw [if_pos (hiff.2 ⟨h2, h1⟩), if_pos h1]
      by_cases hpq : g p = g q
      · have hpq' : Sum.map f g (Sum.inr p) = Sum.map f g (Sum.inr q) := congrArg Sum.inr hpq
        rw [if_pos hpq, if_pos hpq']
        rfl
      · have hpq' : ¬ Sum.map f g (Sum.inr p) = Sum.map f g (Sum.inr q) :=
          fun e => hpq (Sum.inr_injective e)
        rw [if_neg hpq, if_neg hpq']
        rfl
    · rw [if_neg (fun h => h1 (hiff.1 h).2), if_neg h1]
  · rw [if_neg (fun h => h2 (hiff.1 h).1), if_neg h2]

end SumMap

section Functional

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A functional on the functions on a finite set is the sum of its values at the basis
vectors, weighted by the coefficients. -/
theorem apply_eq_sum_single (φ : (ι → ℚ) →ₗ[ℚ] ℚ) (u : ι → ℚ) :
    φ u = ∑ a, u a * φ (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (Pi.single a (u a) : ι → ℚ) = u a • Pi.single a 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]

end Functional

section Coord

variable {n : ℕ} {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  [∀ s, Fintype (Circ s)]

/-- A chain is determined by its values at the colourings. -/
theorem ext_of_coord {f g : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ}
    (h : ∀ y, coord y f = coord y g) : f = g := by
  have h' : Matrix.vecMul f (charMatrix Circ) = Matrix.vecMul g (charMatrix Circ) := funext h
  have h'' := congrArg (fun w => Matrix.vecMul w (charInv Circ)) h'
  simpa only [Matrix.vecMul_vecMul, charMatrix_mul_charInv, Matrix.vecMul_one] using h''

end Coord

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- A state of the product cube is determined by its two restrictions. -/
theorem state_ext {s s' : Fin (n₁ + n₂) → Bool} (hL : stateL s = stateL s')
    (hR : stateR s = stateR s') : s = s' := by
  funext k
  induction k using Fin.addCases with
  | left i => exact congrFun hL i
  | right j => exact congrFun hR j

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Changing a crossing of the first cube changes the first restriction of a state. -/
theorem stateL_update_castAdd (s : Fin (n₁ + n₂) → Bool) (i : Fin n₁) (b : Bool) :
    stateL (Function.update s (Fin.castAdd n₂ i) b) = Function.update (stateL s) i b := by
  funext k
  unfold stateL
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne]
    exact fun e => hk (Fin.castAdd_injective _ _ e)

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Changing a crossing of the first cube keeps the second restriction of a state. -/
theorem stateR_update_castAdd (s : Fin (n₁ + n₂) → Bool) (i : Fin n₁) (b : Bool) :
    stateR (Function.update s (Fin.castAdd n₂ i) b) = stateR s := by
  funext k
  unfold stateR
  rw [Function.update_of_ne]
  intro e
  have h := congrArg Fin.val e
  simp only [Fin.val_natAdd, Fin.val_castAdd] at h
  omega

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Changing a crossing of the second cube keeps the first restriction of a state. -/
theorem stateL_update_natAdd (s : Fin (n₁ + n₂) → Bool) (j : Fin n₂) (b : Bool) :
    stateL (Function.update s (Fin.natAdd n₁ j) b) = stateL s := by
  funext k
  unfold stateL
  rw [Function.update_of_ne]
  intro e
  have h := congrArg Fin.val e
  simp only [Fin.val_natAdd, Fin.val_castAdd] at h
  omega

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Changing a crossing of the second cube changes the second restriction of a state. -/
theorem stateR_update_natAdd (s : Fin (n₁ + n₂) → Bool) (j : Fin n₂) (b : Bool) :
    stateR (Function.update s (Fin.natAdd n₁ j) b) = Function.update (stateR s) j b := by
  funext k
  unfold stateR
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne]
    exact fun e => hk (Fin.natAdd_injective _ _ e)

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The number of crossings of the product cube smoothed by `1` is the sum of the numbers for
the two restrictions of the state. -/
theorem card_filter_stateL_add_stateR (s : Fin (n₁ + n₂) → Bool) :
    (univ.filter fun k => s k = true).card =
      (univ.filter fun i => stateL s i = true).card +
        (univ.filter fun j => stateR s j = true).card := by
  simp only [Finset.card_filter, Fin.sum_univ_add]
  rfl

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The sign of an edge of the product cube at a crossing of the first cube. -/
theorem edgeSign_castAdd (s : Fin (n₁ + n₂) → Bool) (i : Fin n₁) :
    edgeSign s (Fin.castAdd n₂ i) = edgeSign (stateL s) i := by
  unfold edgeSign
  congr 1
  simp only [Finset.card_filter, Fin.sum_univ_add]
  have h2 : ∀ k : Fin n₂, ¬ (Fin.natAdd n₁ k < Fin.castAdd n₂ i ∧ s (Fin.natAdd n₁ k) = true) := by
    intro k h
    have := h.1
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  simp only [h2, if_false, Finset.sum_const_zero, add_zero]
  rfl

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The sign of an edge of the product cube at a crossing of the second cube. -/
theorem edgeSign_natAdd (s : Fin (n₁ + n₂) → Bool) (j : Fin n₂) :
    edgeSign s (Fin.natAdd n₁ j) =
      (-1) ^ (univ.filter fun i => stateL s i = true).card * edgeSign (stateR s) j := by
  unfold edgeSign
  rw [← pow_add]
  congr 1
  simp only [Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]
    omega
  · refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    refine and_congr ?_ Iff.rfl
    simp only [Fin.lt_def, Fin.val_natAdd]
    omega

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Every circle of a state of the product cube has a point. -/
theorem prodCircleOf_surjective {c₁ : ∀ s, X₁ → Circ₁ s} {c₂ : ∀ s, X₂ → Circ₂ s}
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (s : Fin (n₁ + n₂) → Bool) : Function.Surjective (prodCircleOf c₁ c₂ s) :=
  Sum.map_surjective.2 ⟨h₁ _, h₂ _⟩

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- Every edge of the product cube merges two circles or splits one. -/
theorem mergeOrSplit_prodCircleOf {c₁ : ∀ s, X₁ → Circ₁ s} {c₂ : ∀ s, X₂ → Circ₂ s}
    {p₁ q₁ : Fin n₁ → X₁} {p₂ q₂ : Fin n₂ → X₂}
    (hMS₁ : ∀ (s s' : Fin n₁ → Bool) (c : Fin n₁), s c = false → s' = Function.update s c true →
      MergeOrSplit (c₁ s) (c₁ s') (p₁ c) (q₁ c))
    (hMS₂ : ∀ (s s' : Fin n₂ → Bool) (c : Fin n₂), s c = false → s' = Function.update s c true →
      MergeOrSplit (c₂ s) (c₂ s') (p₂ c) (q₂ c))
    (s s' : Fin (n₁ + n₂) → Bool) (c : Fin (n₁ + n₂)) (hs : s c = false)
    (hs' : s' = Function.update s c true) :
    MergeOrSplit (prodCircleOf c₁ c₂ s) (prodCircleOf c₁ c₂ s') (prodPoint p₁ p₂ c)
      (prodPoint q₁ q₂ c) := by
  have keyL : ∀ (a a' : Fin n₁ → Bool) (b b' : Fin n₂ → Bool) (x y : X₁), b' = b →
      MergeOrSplit (c₁ a) (c₁ a') x y →
      MergeOrSplit (Sum.map (c₁ a) (c₂ b)) (Sum.map (c₁ a') (c₂ b')) (Sum.inl x) (Sum.inl y) := by
    intro a a' b b' x y hb h
    subst hb
    exact mergeOrSplit_sumMap_inl _ h
  have keyR : ∀ (a a' : Fin n₁ → Bool) (b b' : Fin n₂ → Bool) (x y : X₂), a' = a →
      MergeOrSplit (c₂ b) (c₂ b') x y →
      MergeOrSplit (Sum.map (c₁ a) (c₂ b)) (Sum.map (c₁ a') (c₂ b')) (Sum.inr x) (Sum.inr y) := by
    intro a a' b b' x y ha h
    subst ha
    exact mergeOrSplit_sumMap_inr _ h
  induction c using Fin.addCases with
  | left i =>
    have e1 : prodPoint p₁ p₂ (Fin.castAdd n₂ i) = Sum.inl (p₁ i) := Fin.addCases_left _
    have e2 : prodPoint q₁ q₂ (Fin.castAdd n₂ i) = Sum.inl (q₁ i) := Fin.addCases_left _
    rw [e1, e2]
    refine keyL _ _ _ _ _ _ ?_ (hMS₁ _ _ i hs ?_)
    · rw [hs', stateR_update_castAdd]
    · rw [hs', stateL_update_castAdd]
  | right j =>
    have e1 : prodPoint p₁ p₂ (Fin.natAdd n₁ j) = Sum.inr (p₂ j) := Fin.addCases_right _
    have e2 : prodPoint q₁ q₂ (Fin.natAdd n₁ j) = Sum.inr (q₂ j) := Fin.addCases_right _
    rw [e1, e2]
    refine keyR _ _ _ _ _ _ ?_ (hMS₂ _ _ j hs ?_)
    · rw [hs', stateL_update_natAdd]
    · rw [hs', stateR_update_natAdd]

omit [Fintype X₁] [Fintype X₂] [∀ s, DecidableEq (Circ₁ s)] [∀ s, Fintype (Circ₁ s)]
  [∀ s, DecidableEq (Circ₂ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The enhanced states of the product cube are the pairs of enhanced states of the two cubes. -/
theorem prodPair_bijective :
    Function.Bijective fun x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool =>
      (prodFst x, prodSnd x) := by
  constructor
  · rintro ⟨s, ℓ⟩ ⟨s', ℓ'⟩ h
    have h1 : prodFst (⟨s, ℓ⟩ : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) =
        prodFst ⟨s', ℓ'⟩ := congrArg Prod.fst h
    have h2 : prodSnd (⟨s, ℓ⟩ : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) =
        prodSnd ⟨s', ℓ'⟩ := congrArg Prod.snd h
    have hs : s = s' := state_ext (congrArg Sigma.fst h1) (congrArg Sigma.fst h2)
    subst hs
    congr 1
    funext C
    rcases C with C | C
    · exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h1).2) C
    · exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h2).2) C
  · have key : ∀ (s : Fin (n₁ + n₂) → Bool) (s₁ : Fin n₁ → Bool) (s₂ : Fin n₂ → Bool)
        (ℓ₁ : Circ₁ s₁ → Bool) (ℓ₂ : Circ₂ s₂ → Bool), stateL s = s₁ → stateR s = s₂ →
        ∃ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
          (prodFst x, prodSnd x) = (⟨s₁, ℓ₁⟩, ⟨s₂, ℓ₂⟩) := by
      intro s s₁ s₂ ℓ₁ ℓ₂ e₁ e₂
      subst e₁ e₂
      exact ⟨⟨s, Sum.elim ℓ₁ ℓ₂⟩, rfl⟩
    rintro ⟨⟨s₁, ℓ₁⟩, ⟨s₂, ℓ₂⟩⟩
    refine key (Fin.append s₁ s₂) s₁ s₂ ℓ₁ ℓ₂ ?_ ?_
    · funext i
      exact Fin.append_left s₁ s₂ i
    · funext j
      exact Fin.append_right s₁ s₂ j

omit [∀ s, DecidableEq (Circ₁ s)] [∀ s, DecidableEq (Circ₂ s)] in
/-- The degree of an enhanced state of the product cube is the sum of the degrees of its two
components. -/
theorem qDegree_prod (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    CubeDegree.qDegree x = CubeDegree.qDegree (prodFst x) + CubeDegree.qDegree (prodSnd x) := by
  have h1 : ∀ w : Bool → ℤ, CubeDegree.labelSum w x =
      CubeDegree.labelSum w (prodFst x) + CubeDegree.labelSum w (prodSnd x) := by
    intro w
    unfold CubeDegree.labelSum
    exact Fintype.sum_sum_type _
  have h2 : CubeDegree.height x =
      CubeDegree.height (prodFst x) + CubeDegree.height (prodSnd x) := by
    unfold CubeDegree.height
    rw [card_filter_stateL_add_stateR x.1]
    push_cast
    rfl
  unfold CubeDegree.qDegree
  rw [h1, h2]
  ring

/-- The value of a product chain at a colouring is the product of the values of its factors. -/
theorem coord_boxProd (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool)
    (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) :
    coord x (boxProd u v) = coord (prodFst x) u * coord (prodSnd x) v := by
  rw [coord_apply, coord_apply, coord_apply, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun ε => ?_
  have hchi : chi ε x.2 = chi (fun C => ε (Sum.inl C)) (prodFst x).2 *
      chi (fun C => ε (Sum.inr C)) (prodSnd x).2 := by
    unfold chi
    exact Fintype.prod_sum_type _
  have hgoal : boxProd u v ⟨x.1, ε⟩ * chi ε x.2 =
      u (prodFst ⟨x.1, ε⟩) * chi (fun C => ε (Sum.inl C)) (prodFst x).2 *
        (v (prodSnd ⟨x.1, ε⟩) * chi (fun C => ε (Sum.inr C)) (prodSnd x).2) := by
    rw [hchi]
    unfold boxProd
    ring
  exact hgoal

/-- The product of the idempotents of two colourings is the idempotent of the colouring of the
product cube with these components. -/
theorem boxProd_canonicalCycle
    (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    boxProd (canonicalCycle (prodFst x)) (canonicalCycle (prodSnd x)) = canonicalCycle x := by
  refine ext_of_coord fun y => ?_
  rw [coord_boxProd, coord_canonicalCycle, coord_canonicalCycle, coord_canonicalCycle]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
  · rw [if_neg h]
    by_cases h1 : prodFst y = prodFst x
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      exact h (prodPair_bijective.1 (Prod.ext h1 h2))
    · rw [if_neg h1, zero_mul]

omit [∀ s, Fintype (Circ₁ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The coefficient of an edge of the product cube at a crossing of the first cube. -/
theorem edgeEntry_prod_castAdd (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (m Δ : Bool → Bool → Bool → ℤ) (i : Fin n₁)
    (x y : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool)
    [Decidable (prodSnd y = prodSnd x)] :
    edgeEntry (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) m Δ (Fin.castAdd n₂ i)
        x y =
      if prodSnd y = prodSnd x then edgeEntry c₁ p₁ q₁ m Δ i (prodFst x) (prodFst y) else 0 := by
  have eP : prodPoint p₁ p₂ (Fin.castAdd n₂ i) = Sum.inl (p₁ i) := Fin.addCases_left _
  have eQ : prodPoint q₁ q₂ (Fin.castAdd n₂ i) = Sum.inl (q₁ i) := Fin.addCases_left _
  unfold edgeEntry
  rw [eP, eQ]
  have hC : edgeCoeff (prodCircleOf c₁ c₂ x.1) (prodCircleOf c₁ c₂ y.1) (Sum.inl (p₁ i))
      (Sum.inl (q₁ i)) m Δ x.2 y.2 =
      if ∀ z, y.2 (Sum.inr (c₂ (stateR y.1) z)) = x.2 (Sum.inr (c₂ (stateR x.1) z)) then
        edgeCoeff (c₁ (prodFst x).1) (c₁ (prodFst y).1) (p₁ i) (q₁ i) m Δ (prodFst x).2
          (prodFst y).2 else 0 :=
    edgeCoeff_sumMap_inl _ _ _ _ _ _ m Δ x.2 y.2
  rw [hC]
  by_cases hS : prodSnd y = prodSnd x
  · rw [if_pos hS]
    have hR : stateR y.1 = stateR x.1 := congrArg Sigma.fst hS
    have hD : ∀ z, y.2 (Sum.inr (c₂ (stateR y.1) z)) = x.2 (Sum.inr (c₂ (stateR x.1) z)) :=
      fun z => congrFun (congrArg (col c₂) hS) z
    rw [if_pos hD]
    by_cases hAB : (prodFst x).1 i = false ∧ (prodFst y).1 = Function.update (prodFst x).1 i true
    · have hAB' : x.1 (Fin.castAdd n₂ i) = false ∧
          y.1 = Function.update x.1 (Fin.castAdd n₂ i) true := by
        refine ⟨hAB.1, state_ext ?_ ?_⟩
        · rw [stateL_update_castAdd]
          exact hAB.2
        · rw [stateR_update_castAdd]
          exact hR
      rw [if_pos hAB, if_pos hAB']
    · have hAB' : ¬ (x.1 (Fin.castAdd n₂ i) = false ∧
          y.1 = Function.update x.1 (Fin.castAdd n₂ i) true) := by
        rintro ⟨h1, h2⟩
        refine hAB ⟨h1, ?_⟩
        show stateL y.1 = Function.update (stateL x.1) i true
        rw [h2, stateL_update_castAdd]
      rw [if_neg hAB, if_neg hAB']
  · rw [if_neg hS]
    by_cases hAB : x.1 (Fin.castAdd n₂ i) = false ∧
        y.1 = Function.update x.1 (Fin.castAdd n₂ i) true
    · rw [if_pos hAB, if_neg]
      intro hD
      apply hS
      refine ext_of_col h₂ ?_ (funext hD)
      show stateR y.1 = stateR x.1
      rw [hAB.2, stateR_update_castAdd]
    · rw [if_neg hAB]

omit [∀ s, Fintype (Circ₁ s)] [∀ s, Fintype (Circ₂ s)] in
/-- The coefficient of an edge of the product cube at a crossing of the second cube. -/
theorem edgeEntry_prod_natAdd (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂) (h₁ : ∀ s, Function.Surjective (c₁ s))
    (m Δ : Bool → Bool → Bool → ℤ) (j : Fin n₂)
    (x y : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool)
    [Decidable (prodFst y = prodFst x)] :
    edgeEntry (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) m Δ (Fin.natAdd n₁ j)
        x y =
      if prodFst y = prodFst x then edgeEntry c₂ p₂ q₂ m Δ j (prodSnd x) (prodSnd y) else 0 := by
  have eP : prodPoint p₁ p₂ (Fin.natAdd n₁ j) = Sum.inr (p₂ j) := Fin.addCases_right _
  have eQ : prodPoint q₁ q₂ (Fin.natAdd n₁ j) = Sum.inr (q₂ j) := Fin.addCases_right _
  unfold edgeEntry
  rw [eP, eQ]
  have hC : edgeCoeff (prodCircleOf c₁ c₂ x.1) (prodCircleOf c₁ c₂ y.1) (Sum.inr (p₂ j))
      (Sum.inr (q₂ j)) m Δ x.2 y.2 =
      if ∀ z, y.2 (Sum.inl (c₁ (stateL y.1) z)) = x.2 (Sum.inl (c₁ (stateL x.1) z)) then
        edgeCoeff (c₂ (prodSnd x).1) (c₂ (prodSnd y).1) (p₂ j) (q₂ j) m Δ (prodSnd x).2
          (prodSnd y).2 else 0 :=
    edgeCoeff_sumMap_inr _ _ _ _ _ _ m Δ x.2 y.2
  rw [hC]
  by_cases hS : prodFst y = prodFst x
  · rw [if_pos hS]
    have hL : stateL y.1 = stateL x.1 := congrArg Sigma.fst hS
    have hD : ∀ z, y.2 (Sum.inl (c₁ (stateL y.1) z)) = x.2 (Sum.inl (c₁ (stateL x.1) z)) :=
      fun z => congrFun (congrArg (col c₁) hS) z
    rw [if_pos hD]
    by_cases hAB : (prodSnd x).1 j = false ∧ (prodSnd y).1 = Function.update (prodSnd x).1 j true
    · have hAB' : x.1 (Fin.natAdd n₁ j) = false ∧
          y.1 = Function.update x.1 (Fin.natAdd n₁ j) true := by
        refine ⟨hAB.1, state_ext ?_ ?_⟩
        · rw [stateL_update_natAdd]
          exact hL
        · rw [stateR_update_natAdd]
          exact hAB.2
      rw [if_pos hAB, if_pos hAB']
    · have hAB' : ¬ (x.1 (Fin.natAdd n₁ j) = false ∧
          y.1 = Function.update x.1 (Fin.natAdd n₁ j) true) := by
        rintro ⟨h1, h2⟩
        refine hAB ⟨h1, ?_⟩
        show stateR y.1 = Function.update (stateR x.1) j true
        rw [h2, stateR_update_natAdd]
      rw [if_neg hAB, if_neg hAB']
  · rw [if_neg hS]
    by_cases hAB : x.1 (Fin.natAdd n₁ j) = false ∧
        y.1 = Function.update x.1 (Fin.natAdd n₁ j) true
    · rw [if_pos hAB, if_neg]
      intro hD
      apply hS
      refine ext_of_col h₁ ?_ (funext hD)
      show stateL y.1 = stateL x.1
      rw [hAB.2, stateL_update_natAdd]
    · rw [if_neg hAB]

omit [∀ s, Fintype (Circ₁ s)] [∀ s, Fintype (Circ₂ s)] in
/-- **The incidence numbers of the product cube**, for any structure constants: an entry
between two enhanced states is the entry of the first cube between their first components if
the second components agree, plus the entry of the second cube between their second components,
with the sign of the first component, if the first components agree. -/
theorem cubeIncidence_prod (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂)
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (m Δ : Bool → Bool → Bool → ℤ)
    (x y : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool)
    [Decidable (prodSnd y = prodSnd x)] [Decidable (prodFst y = prodFst x)] :
    cubeIncidence (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) m Δ x y =
      (if prodSnd y = prodSnd x then cubeIncidence c₁ p₁ q₁ m Δ (prodFst x) (prodFst y) else 0) +
        (if prodFst y = prodFst x then
          (-1) ^ (univ.filter fun k => (prodFst x).1 k = true).card *
            cubeIncidence c₂ p₂ q₂ m Δ (prodSnd x) (prodSnd y) else 0) := by
  rw [cubeIncidence_eq, cubeIncidence_eq, cubeIncidence_eq, Fin.sum_univ_add]
  congr 1
  · by_cases hS : prodSnd y = prodSnd x
    · rw [if_pos hS]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [edgeEntry_prod_castAdd c₁ c₂ p₁ q₁ p₂ q₂ h₂, if_pos hS, edgeSign_castAdd]
      rfl
    · rw [if_neg hS]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [edgeEntry_prod_castAdd c₁ c₂ p₁ q₁ p₂ q₂ h₂, if_neg hS, mul_zero]
  · by_cases hS : prodFst y = prodFst x
    · rw [if_pos hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edgeEntry_prod_natAdd c₁ c₂ p₁ q₁ p₂ q₂ h₁, if_pos hS, edgeSign_natAdd, mul_assoc]
      rfl
    · rw [if_neg hS]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [edgeEntry_prod_natAdd c₁ c₂ p₁ q₁ p₂ q₂ h₁, if_neg hS, mul_zero]

/-- **Lee's incidence matrix of the product cube** is `d₁ ⊗ 1 + (-1)^height ⊗ d₂`: an entry
between two enhanced states is the entry of the first cube between their first components if
the second components agree, plus the entry of the second cube between their second components,
with the sign of the first component, if the first components agree. -/
theorem leeMatrix_prod_apply (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂)
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (x y : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) x y =
      (if prodSnd y = prodSnd x then leeMatrix c₁ p₁ q₁ (prodFst x) (prodFst y) else 0) +
        (if prodFst y = prodFst x then
          heightSign (prodFst x) * leeMatrix c₂ p₂ q₂ (prodSnd x) (prodSnd y) else 0) := by
  unfold leeMatrix heightSign
  rw [cubeIncidence_prod c₁ c₂ p₁ q₁ p₂ q₂ h₁ h₂]
  push_cast
  rfl

/-- **The Leibniz rule.** Lee's differential of the product cube on a product chain. -/
theorem vecMul_boxProd_leeMatrix (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂)
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) :
    Matrix.vecMul (boxProd u v)
        (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂)) =
      boxProd (Matrix.vecMul u (leeMatrix c₁ p₁ q₁)) v +
        boxProd (fun x => heightSign x * u x) (Matrix.vecMul v (leeMatrix c₂ p₂ q₂)) := by
  funext y
  have hsum : ∀ F : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) ×
      (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ,
      ∑ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
        F (prodFst x, prodSnd x) = ∑ ab, F ab :=
    fun F => Fintype.sum_bijective _ prodPair_bijective _ _ fun _ => rfl
  let F : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) × (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ :=
    fun ab => u ab.1 * v ab.2 *
      ((if prodSnd y = ab.2 then leeMatrix c₁ p₁ q₁ ab.1 (prodFst y) else 0) +
        (if prodFst y = ab.1 then heightSign ab.1 * leeMatrix c₂ p₂ q₂ ab.2 (prodSnd y) else 0))
  have hL : Matrix.vecMul (boxProd u v)
      (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂)) y =
      ∑ x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool,
        F (prodFst x, prodSnd x) := by
    unfold Matrix.vecMul dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    show boxProd u v x *
      leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂) x y = _
    rw [leeMatrix_prod_apply c₁ c₂ p₁ q₁ p₂ q₂ h₁ h₂]
    rfl
  rw [hL, hsum F, Fintype.sum_prod_type]
  simp only [F, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · show _ = (∑ a, u a * leeMatrix c₁ p₁ q₁ a (prodFst y)) * v (prodSnd y)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (prodSnd y)]
    · rw [if_pos rfl]
      ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · show _ = heightSign (prodFst y) * u (prodFst y) *
      ∑ b, v b * leeMatrix c₂ p₂ q₂ b (prodSnd y)
    rw [Finset.sum_eq_single (prodFst y)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos rfl]
      ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (Ne.symm ha), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The product of two functionals on the chains of the two cubes, as a functional on the chains
of the product cube. -/
def boxFunctional (φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ) :
    ((Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ where
  toFun F := ∑ x, F x * (φ₁ (Pi.single (prodFst x) 1) * φ₂ (Pi.single (prodSnd x) 1))
  map_add' F G := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The product of two functionals on a product chain. -/
theorem boxFunctional_boxProd (φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (u : (Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ)
    (v : (Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) :
    boxFunctional φ₁ φ₂ (boxProd u v) = φ₁ u * φ₂ v := by
  show ∑ x, boxProd u v x * (φ₁ (Pi.single (prodFst x) 1) * φ₂ (Pi.single (prodSnd x) 1)) = _
  rw [apply_eq_sum_single φ₁ u, apply_eq_sum_single φ₂ v, Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Fintype.sum_bijective _ prodPair_bijective _ _ fun x => ?_
  unfold boxProd
  ring

omit [∀ s, DecidableEq (Circ₁ s)] [∀ s, DecidableEq (Circ₂ s)] in
/-- A basis vector of the chains of the product cube is the product of the basis vectors of its
two components. -/
theorem single_eq_boxProd (x : Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) :
    (Pi.single x 1 : (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℚ) =
      boxProd (Pi.single (prodFst x) 1) (Pi.single (prodSnd x) 1) := by
  funext y
  unfold boxProd
  rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
  · rw [if_neg h]
    by_cases h1 : prodFst y = prodFst x
    · rw [if_pos h1, if_neg, mul_zero]
      exact fun h2 => h (prodPair_bijective.1 (Prod.ext h1 h2))
    · rw [if_neg h1, zero_mul]

/-- The product of two functionals that vanish on the boundaries of the two cubes vanishes on
the boundaries of the product cube. -/
theorem boxFunctional_vecMul_leeMatrix (c₁ : ∀ s, X₁ → Circ₁ s) (c₂ : ∀ s, X₂ → Circ₂ s)
    (p₁ q₁ : Fin n₁ → X₁) (p₂ q₂ : Fin n₂ → X₂)
    (h₁ : ∀ s, Function.Surjective (c₁ s)) (h₂ : ∀ s, Function.Surjective (c₂ s))
    (φ₁ : ((Σ s : Fin n₁ → Bool, Circ₁ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (φ₂ : ((Σ s : Fin n₂ → Bool, Circ₂ s → Bool) → ℚ) →ₗ[ℚ] ℚ)
    (hφ₁ : ∀ g, φ₁ (Matrix.vecMul g (leeMatrix c₁ p₁ q₁)) = 0)
    (hφ₂ : ∀ g, φ₂ (Matrix.vecMul g (leeMatrix c₂ p₂ q₂)) = 0)
    (F : (Σ s : Fin (n₁ + n₂) → Bool, ProdCirc Circ₁ Circ₂ s → Bool) → ℚ) :
    boxFunctional φ₁ φ₂ (Matrix.vecMul F
      (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂))) = 0 := by
  have hΨ : boxFunctional φ₁ φ₂ (Matrix.vecMul F
      (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂))) =
      (boxFunctional φ₁ φ₂ ∘ₗ (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂)
        (prodPoint q₁ q₂)).vecMulLinear) F := rfl
  rw [hΨ, apply_eq_sum_single]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : (boxFunctional φ₁ φ₂ ∘ₗ (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂)
      (prodPoint q₁ q₂)).vecMulLinear) (Pi.single x 1) = 0 := by
    show boxFunctional φ₁ φ₂ (Matrix.vecMul (Pi.single x 1)
      (leeMatrix (prodCircleOf c₁ c₂) (prodPoint p₁ p₂) (prodPoint q₁ q₂))) = 0
    rw [single_eq_boxProd, vecMul_boxProd_leeMatrix c₁ c₂ p₁ q₁ p₂ q₂ h₁ h₂, map_add,
      boxFunctional_boxProd, boxFunctional_boxProd, hφ₁, hφ₂, zero_mul, mul_zero, add_zero]
  rw [h0, mul_zero]

end LeeCube

end KhovanovB
