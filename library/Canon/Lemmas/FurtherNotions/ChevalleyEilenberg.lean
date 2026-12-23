import Canon.Lemmas.FurtherTheory.EquivariantResolution.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The resolution of `𝔫^ℓ` as a Chevalley–Eilenberg complex

The resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` of the trivial module is given by coefficients, one for each set of
roots.  On the tensor product of the enveloping algebra and the exterior algebra its differential is
that of Chevalley and Eilenberg: `u ⊗ x₁ ∧ ⋯ ∧ x_p` goes to the alternating sum of the products in
which one `x_i` moves to the coefficient, and of those in which two factors give way to their
bracket.

## Main definitions

* `FurtherNotions.ChevalleyEilenberg.resolutionEquiv`: the isomorphism of the two modules.

## Main results

* `FurtherNotions.ChevalleyEilenberg.ceChain_resolutionEquiv`: the formula for the differential.
-/

noncomputable section

open MatrixFactorization FurtherTheory.EquivariantResolution TensorProduct

namespace FurtherNotions.ChevalleyEilenberg

variable {n ℓ : ℕ}

/-- The coordinate of a vector of `𝔫^ℓ` at a root. -/
abbrev coord (x : nilradical n ℓ) (a : Root n ℓ) : ℂ :=
  x.1 a.copy a.row a.col

/-- A vector of `𝔫^ℓ` is the sum of the root vectors with its coordinates. -/
theorem sum_coord (x : nilradical n ℓ) : ∑ a, coord x a • rootVector a = x := by
  refine Eq.trans ?_ ((rootBasis n ℓ).sum_repr x)
  exact Finset.sum_congr rfl fun a _ => by rw [rootBasis_apply]; rfl

/-- The exterior product with a vector of `𝔫^ℓ`, on `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
def wedge : nilradical n ℓ →ₗ[ℂ] Module.End ℂ (Chains n ℓ) :=
  (rootBasis n ℓ).constr ℂ extChain

/-- The exterior product with a vector is the sum of those with the root vectors, with the
coordinates of the vector. -/
theorem wedge_apply (x : nilradical n ℓ) (v : Chains n ℓ) :
    wedge x v = ∑ a, coord x a • extChain a v := by
  rw [wedge, Module.Basis.constr_apply_fintype, LinearMap.sum_apply]
  rfl

/-- For a root vector the exterior product is that of its root. -/
theorem wedge_rootVector (a : Root n ℓ) : wedge (rootVector a) = extChain a := by
  rw [← rootBasis_apply, wedge, Module.Basis.constr_basis]

/-- Exterior products with two vectors anticommute. -/
theorem wedge_wedge (x y : nilradical n ℓ) (v : Chains n ℓ) :
    wedge x (wedge y v) = -wedge y (wedge x v) := by
  simp only [wedge_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    rw [extChain_extChain, smul_neg, smul_neg, smul_comm]

/-- The exterior product with a vector squares to zero. -/
theorem wedge_self (x : nilradical n ℓ) : wedge x * wedge x = 0 := by
  refine LinearMap.ext fun v => ?_
  have h : (2 : ℂ) • wedge x (wedge x v) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 (wedge_wedge x x v)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The interior product that removes a root vector is an antiderivation: it takes an exterior
factor to its coordinate at the root. -/
theorem intChain_wedge (a : Root n ℓ) (x : nilradical n ℓ) (v : Chains n ℓ) :
    intChain a (wedge x v) = coord x a • v - wedge x (intChain a v) := by
  simp only [wedge_apply, map_sum, map_smul, intChain_extChain, smul_sub, Finset.sum_sub_distrib,
    smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]

/-- The exterior product with a vector commutes with linear maps of the coefficients. -/
theorem wedge_coeffMap (x : nilradical n ℓ) (L : Env n ℓ →ₗ[ℂ] Env n ℓ) (v : Chains n ℓ) :
    wedge x (coeffMap L v) = coeffMap L (wedge x v) := by
  simp only [wedge_apply, map_sum, map_smul, extChain_coeffMap]

/-- The derivation of `Λ 𝔫^ℓ` that extends the bracket with a vector. -/
def bracketChain (x : nilradical n ℓ) : Module.End ℂ (Chains n ℓ) :=
  ∑ a, wedge ⁅x, rootVector a⁆ * intChain a

/-- The bracket with a vector replaces each root vector of a product in turn. -/
theorem bracketChain_apply (x : nilradical n ℓ) (v : Chains n ℓ) :
    bracketChain x v = ∑ a, wedge ⁅x, rootVector a⁆ (intChain a v) := by
  simp [bracketChain, LinearMap.sum_apply]

/-- The bracket with a vector is a derivation of the exterior product. -/
theorem bracketChain_wedge (x y : nilradical n ℓ) (v : Chains n ℓ) :
    bracketChain x (wedge y v) = wedge ⁅x, y⁆ v + wedge y (bracketChain x v) := by
  have h : wedge ⁅x, y⁆ v = ∑ a, coord y a • wedge ⁅x, rootVector a⁆ v := by
    conv_lhs => rw [← sum_coord y]
    simp only [lie_sum, lie_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h, bracketChain_apply, bracketChain_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [intChain_wedge, map_sub, map_smul, wedge_wedge, sub_neg_eq_add]

/-- A sum over the roots and their decompositions is a sum over the pairs that compose. -/
theorem sum_composes {M : Type*} [AddCommMonoid M] (g : Root n ℓ → Root n ℓ → Root n ℓ → M) :
    ∑ c : Root n ℓ, ∑ j : {j : Fin n // c.row < j ∧ j < c.col},
        g ⟨c.copy, c.row, j, j.2.1⟩ ⟨c.copy, j, c.col, j.2.2⟩ c =
      ∑ a, ∑ b, if h : a.Composes b then g a b (a.comp b h) else 0 := by
  rw [Finset.sum_sigma', ← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun x : Root n ℓ × Root n ℓ => x.1.Composes x.2)]
  · symm
    refine Finset.sum_bij' (fun x hx => ⟨x.1.comp x.2 (Finset.mem_filter.1 hx).2,
        ⟨x.2.row, (Finset.mem_filter.1 hx).2.2 ▸ x.1.row_lt_col, x.2.row_lt_col⟩⟩)
      (fun y _ => (Root.mk y.1.copy y.1.row y.2.1 y.2.2.1,
        Root.mk y.1.copy y.2.1 y.1.col y.2.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      simp
    · intro y _
      exact Finset.mem_filter.2 ⟨by simp, rfl, rfl⟩
    · intro x hx
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hx).2
      exact Prod.ext (Root.ext' rfl rfl h₂.symm) (Root.ext' h₁ rfl rfl)
    · intro y _
      rfl
    · intro x hx
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hx).2
      rw [dif_pos ⟨h₁, h₂⟩]
      congr 1
      · exact Root.ext' rfl rfl h₂
      · exact Root.ext' h₁.symm rfl rfl
  · intro x _ hx
    by_contra h
    exact hx (dif_neg h)

/-- The differential in root vectors: one factor moves to the coefficient, or two factors with
composable roots give way to the root vector of the composite. -/
theorem boundary_apply (v : Chains n ℓ) : boundary n ℓ v = ∑ a, intChain a (rightRoot a v) -
    ∑ a, ∑ b, if h : Root.Composes a b then extChain (a.comp b h) (intChain b (intChain a v))
      else 0 := by
  rw [← sum_composes fun a b c => extChain c (intChain b (intChain a v))]
  simp [boundary, LinearMap.sum_apply, Finset.sum_sub_distrib]

/-- The exterior products with a root vector and with a vector anticommute. -/
theorem extChain_wedge (a : Root n ℓ) (x : nilradical n ℓ) (v : Chains n ℓ) :
    extChain a (wedge x v) = -wedge x (extChain a v) := by
  rw [← wedge_rootVector, wedge_wedge]

/-- Multiplying the coefficients from the right by a vector is the sum of the multiplications by the
root vectors, with the coordinates of the vector. -/
theorem coeffMap_mulRight (x : nilradical n ℓ) (v : Chains n ℓ) :
    coeffMap (LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ x)) v =
      ∑ a, coord x a • rightRoot a v := by
  conv_lhs => rw [← sum_coord x]
  funext T
  simp [Finset.mul_sum, envRoot]

/-- The bracket with a vector in coordinates: a sum over the pairs of composable roots. -/
theorem bracketChain_eq (x : nilradical n ℓ) (v : Chains n ℓ) : bracketChain x v =
    ∑ a, ∑ b, if h : Root.Composes a b then
      coord x a • extChain (a.comp b h) (intChain b v) -
        coord x b • extChain (a.comp b h) (intChain a v) else 0 := by
  have h₁ : ∀ b, wedge ⁅x, rootVector b⁆ (intChain b v) = ∑ a,
      ((if h : Root.Composes a b then coord x a • extChain (a.comp b h) (intChain b v) else 0) -
        if h : Root.Composes b a then coord x a • extChain (b.comp a h) (intChain b v) else 0) :=
    fun b => by
      conv_lhs => rw [← sum_coord x]
      simp only [sum_lie, smul_lie, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        isRootFamily_rootVector, map_sub, LinearMap.sub_apply, smul_sub]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1 <;> split_ifs <;> simp [wedge_rootVector]
  simp only [bracketChain_apply, h₁, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp

/-- The differential of an exterior product with a vector. -/
theorem boundary_wedge (x : nilradical n ℓ) (v : Chains n ℓ) : boundary n ℓ (wedge x v) =
    coeffMap (LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ x)) v - bracketChain x v -
      wedge x (boundary n ℓ v) := by
  have h₁ : ∀ a, intChain a (rightRoot a (wedge x v)) =
      coord x a • rightRoot a v - wedge x (intChain a (rightRoot a v)) := fun a => by
    rw [← wedge_coeffMap, intChain_wedge]
  have h₂ : ∀ a b, (if h : Root.Composes a b then
      extChain (a.comp b h) (intChain b (intChain a (wedge x v))) else 0) =
      (if h : Root.Composes a b then coord x a • extChain (a.comp b h) (intChain b v) -
        coord x b • extChain (a.comp b h) (intChain a v) else 0) -
      wedge x (if h : Root.Composes a b then extChain (a.comp b h) (intChain b (intChain a v))
        else 0) := fun a b => by
    split_ifs
    · rw [intChain_wedge, map_sub, map_smul, intChain_wedge, map_sub, map_sub, map_smul, map_smul,
        extChain_wedge]
      abel
    · simp
  rw [boundary_apply, boundary_apply, coeffMap_mulRight, bracketChain_eq]
  simp only [h₁, h₂, Finset.sum_sub_distrib, map_sub, map_sum]
  abel

/-! ### The exterior algebra -/

/-- The exterior product of vectors of `𝔫^ℓ`, in `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
def wedgeList (L : List (nilradical n ℓ)) : Chains n ℓ :=
  L.foldr (fun x v => wedge x v) (monomial ∅)

/-- The exterior product with the root vector of a root below all of a set adds the root to the
monomial of the set. -/
theorem extChain_monomial {a : Root n ℓ} {T : Finset (Root n ℓ)} (h : ∀ b ∈ T, a < b) :
    extChain a (monomial T) = monomial (insert a T) := by
  have ha : a ∉ T := fun h' => lt_irrefl a (h a h')
  have hs : Forms.shuffle {a} T = 1 := by
    rw [Forms.shuffle, Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_singleton.1 h₁]
    exact (h _ h₂).not_gt
  funext S
  refine (Forms.ext_apply a (fun T' (_ : Unit) => monomial T T') S ()).trans ?_
  by_cases hS : S = insert a T
  · subst hS
    simp [monomial, Finset.erase_insert ha, hs]
  · rw [monomial, monomial, Pi.single_eq_of_ne hS]
    refine ite_eq_right_iff.2 fun hS' => ?_
    rw [Pi.single_eq_of_ne fun h => hS (by rw [← h, Finset.insert_erase hS']), smul_zero]

/-- The exterior product of root vectors in increasing order is the monomial of their roots. -/
theorem wedgeList_rootVector {L : List (Root n ℓ)} (hL : L.Pairwise (· < ·)) :
    wedgeList (L.map rootVector) = monomial L.toFinset := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hL
    show wedge (rootVector a) (wedgeList (L.map rootVector)) = _
    rw [ih h₂, wedge_rootVector, extChain_monomial fun b hb => h₁ b (List.mem_toFinset.1 hb),
      List.toFinset_cons]

/-- The action of the exterior algebra by exterior products. -/
def exteriorEnd : ExteriorAlgebra ℂ (nilradical n ℓ) →ₐ[ℂ] Module.End ℂ (Chains n ℓ) :=
  ExteriorAlgebra.lift ℂ ⟨wedge, wedge_self⟩

/-- A product of vectors in the exterior algebra acts on the unit as their exterior product. -/
theorem exteriorEnd_prod (L : List (nilradical n ℓ)) :
    exteriorEnd (L.map (ExteriorAlgebra.ι ℂ)).prod (monomial ∅) = wedgeList L := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, map_one]; rfl
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, exteriorEnd,
      ExteriorAlgebra.lift_ι_apply]
    rfl

/-- The basis vector of a set of roots in the exterior algebra acts on the unit as the monomial of
the set. -/
theorem exteriorEnd_basis (T : Finset (Root n ℓ)) :
    exteriorEnd ((rootBasis n ℓ).ExteriorAlgebra T) (monomial ∅) = monomial T := by
  have h : (rootBasis n ℓ).ExteriorAlgebra T =
      (((List.ofFn (T.orderEmbOfFin rfl)).map rootVector).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [ExteriorAlgebra.basis_apply_ofCard (rootBasis n ℓ) rfl, List.map_map, List.map_ofFn]
    refine (ExteriorAlgebra.ιMulti_apply _).trans ?_
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    exact congrArg (ExteriorAlgebra.ι ℂ) (rootBasis_apply _)
  rw [h, exteriorEnd_prod, wedgeList_rootVector]
  · congr 1
    ext a
    rw [List.mem_toFinset, List.mem_ofFn, ← Set.mem_range, Finset.range_orderEmbOfFin,
      Finset.mem_coe]
  · exact List.pairwise_ofFn.2 fun i j h => (T.orderEmbOfFin rfl).strictMono h

/-- The module of chains as `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`, for monomials in increasing order. -/
def chainsEquiv : Env n ℓ ⊗[ℂ] ExteriorAlgebra ℂ (nilradical n ℓ) ≃ₗ[Env n ℓ] Chains n ℓ :=
  (Algebra.TensorProduct.basis (Env n ℓ) (rootBasis n ℓ).ExteriorAlgebra).equiv
    (Pi.basisFun (Env n ℓ) (Finset (Root n ℓ))) (Equiv.refl _)

/-- The chain of `u ⊗ ω` is `u` times the value of `ω` on the unit. -/
theorem chainsEquiv_tmul (u : Env n ℓ) (ω : ExteriorAlgebra ℂ (nilradical n ℓ)) :
    chainsEquiv (u ⊗ₜ ω) = u • exteriorEnd ω (monomial ∅) := by
  have h : (chainsEquiv.toLinearMap.restrictScalars ℂ) ∘ₗ
      TensorProduct.mk ℂ (Env n ℓ) (ExteriorAlgebra ℂ (nilradical n ℓ)) 1 =
      (LinearMap.applyₗ (monomial ∅)) ∘ₗ exteriorEnd.toLinearMap :=
    (rootBasis n ℓ).ExteriorAlgebra.ext fun T => by
      have h₁ := (Algebra.TensorProduct.basis (Env n ℓ) (rootBasis n ℓ).ExteriorAlgebra).equiv_apply
        T (Pi.basisFun (Env n ℓ) (Finset (Root n ℓ))) (Equiv.refl _)
      rw [Algebra.TensorProduct.basis_apply, Equiv.refl_apply, Pi.basisFun_apply] at h₁
      exact h₁.trans (exteriorEnd_basis T).symm
  have h₂ : u ⊗ₜ[ℂ] ω = u • ((1 : Env n ℓ) ⊗ₜ[ℂ] ω) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h₂, map_smul]
  exact congrArg (u • ·) (LinearMap.congr_fun h ω)

/-! ### The differential of a product -/

/-- Interior products kill the unit. -/
theorem intChain_monomial_empty (a : Root n ℓ) : intChain a (monomial ∅) = 0 := by
  funext T
  show Forms.int a (fun T' (_ : Unit) => monomial ∅ T') T () = 0
  rw [Forms.int]
  split_ifs <;> simp [monomial]

/-- The bracket with a vector, on a product: the alternating sum of the products in which the
bracket with one factor comes to the front. -/
theorem bracketChain_wedgeList (x : nilradical n ℓ) (L : List (nilradical n ℓ)) :
    bracketChain x (wedgeList L) = ∑ j : Fin L.length,
      (-1 : ℂ) ^ (j : ℕ) • wedge ⁅x, L[j]⁆ (wedgeList (L.eraseIdx j)) := by
  induction L with
  | nil => simp [bracketChain_apply, wedgeList, intChain_monomial_empty]
  | cons y L ih =>
    refine (bracketChain_wedge x y (wedgeList L)).trans ?_
    rw [ih, map_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ => ?_)
    show _ = (-1 : ℂ) ^ (j + 1 : ℕ) • wedge ⁅x, L[j]⁆ (wedge y (wedgeList (L.eraseIdx j)))
    rw [map_smul, wedge_wedge, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- The terms of the differential of a product in which one factor moves to the coefficient. -/
def factorTerms (L : List (nilradical n ℓ)) : Chains n ℓ :=
  ∑ i : Fin L.length, (-1 : ℂ) ^ (i : ℕ) •
    coeffMap (LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ L[i])) (wedgeList (L.eraseIdx i))

/-- The terms of the differential of a product with the bracket of two factors. -/
def bracketTerms (L : List (nilradical n ℓ)) : Chains n ℓ :=
  ∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then (-1 : ℂ) ^ (i + j : ℕ) •
    wedge ⁅L[i], L[j]⁆ (wedgeList ((L.eraseIdx j).eraseIdx i)) else 0

/-- With one more factor in front, that factor moves to the coefficient, and the old terms get it in
front with a minus sign. -/
theorem factorTerms_cons (x : nilradical n ℓ) (L : List (nilradical n ℓ)) :
    factorTerms (x :: L) = coeffMap (LinearMap.mulRight ℂ (UniversalEnvelopingAlgebra.ι ℂ x))
      (wedgeList L) - wedge x (factorTerms L) := by
  refine (Fin.sum_univ_succ _).trans ?_
  rw [factorTerms, sub_eq_add_neg, map_sum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (one_smul ℂ _) (Finset.sum_congr rfl fun i _ => ?_)
  show (-1 : ℂ) ^ (i + 1 : ℕ) • coeffMap (LinearMap.mulRight ℂ
    (UniversalEnvelopingAlgebra.ι ℂ L[i])) (wedge x (wedgeList (L.eraseIdx i))) = _
  rw [map_smul, wedge_coeffMap, pow_succ, mul_neg_one, neg_smul]

/-- With one more factor in front, the brackets with it come in, and the old terms get it in front,
both with a minus sign. -/
theorem bracketTerms_cons (x : nilradical n ℓ) (L : List (nilradical n ℓ)) :
    bracketTerms (x :: L) = -bracketChain x (wedgeList L) - wedge x (bracketTerms L) := by
  refine (Fin.sum_univ_succ _).trans ?_
  rw [sub_eq_add_neg, bracketChain_wedgeList]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (Fin.sum_univ_succ _).trans ?_
    rw [if_neg (lt_irrefl _), zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos (Fin.succ_pos j)]
    show (-1 : ℂ) ^ (0 + (j + 1) : ℕ) • wedge ⁅x, L[j]⁆ (wedgeList (L.eraseIdx j)) = _
    rw [zero_add, pow_succ, mul_neg_one, neg_smul]
  · rw [bracketTerms, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Fin.sum_univ_succ _).trans ?_
    rw [if_neg (Fin.not_lt_zero _), zero_add, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [if_pos (Fin.succ_lt_succ_iff.2 h), if_pos h, map_smul, wedge_wedge, smul_neg, neg_neg]
      show (-1 : ℂ) ^ (i + 1 + (j + 1) : ℕ) • wedge ⁅L[i], L[j]⁆
        (wedge x (wedgeList ((L.eraseIdx j).eraseIdx i))) = _
      rw [show (i + 1 + (j + 1) : ℕ) = i + j + 2 by ring, pow_add, neg_one_sq, mul_one]
    · rw [if_neg fun h' => h (Fin.succ_lt_succ_iff.1 h'), if_neg h, map_zero, neg_zero]

/-- The differential of an exterior product. -/
theorem boundary_wedgeList (L : List (nilradical n ℓ)) :
    boundary n ℓ (wedgeList L) = factorTerms L + bracketTerms L := by
  induction L with
  | nil => simp [boundary_apply, wedgeList, intChain_monomial_empty, intChain_coeffMap, factorTerms,
      bracketTerms]
  | cons x L ih =>
    refine (boundary_wedge x (wedgeList L)).trans ?_
    rw [ih, factorTerms_cons, bracketTerms_cons, map_add]
    abel

/-! ### The order of the factors -/

/-- The sign of the reversal of the factors of a product. -/
def reversal : Chains n ℓ →ₗ[Env n ℓ] Chains n ℓ :=
  LinearMap.pi fun T => (-1 : ℂ) ^ T.card.choose 2 • LinearMap.proj T

/-- The reversal multiplies the coefficient of a set of `p` roots by `(-1) ^ (p (p - 1) / 2)`. -/
theorem reversal_apply (v : Chains n ℓ) (T : Finset (Root n ℓ)) :
    reversal v T = (-1 : ℂ) ^ T.card.choose 2 • v T :=
  rfl

/-- The reversal is an involution. -/
theorem reversal_reversal (v : Chains n ℓ) : reversal (reversal v) = v :=
  funext fun T => by rw [reversal_apply, reversal_apply, smul_smul, ← mul_pow]; simp

/-- The reversal carries the exterior product with a root vector to the same one, after the sign of
the degree. -/
theorem reversal_extChain (a : Root n ℓ) (v : Chains n ℓ) :
    reversal (extChain a v) = extChain a (degreeSign (reversal v)) := by
  funext T
  show (-1 : ℂ) ^ T.card.choose 2 • Forms.ext a (fun T (_ : Unit) => v T) T () =
    Forms.ext a (fun T (_ : Unit) => degreeSign (reversal v) T) T ()
  rw [Forms.ext_apply, Forms.ext_apply]
  split_ifs with h
  · show _ = _ • (-1 : ℂ) ^ (T.erase a).card • reversal v (T.erase a)
    rw [reversal_apply, ← Finset.card_erase_add_one h, Nat.choose_succ_succ' _ 1,
      Nat.choose_one_right, pow_add, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  · exact smul_zero _

/-- The reversal carries the interior product with a root vector to its negative, after the sign of
the degree. -/
theorem reversal_intChain (a : Root n ℓ) (v : Chains n ℓ) :
    reversal (intChain a v) = -intChain a (degreeSign (reversal v)) := by
  funext T
  show (-1 : ℂ) ^ T.card.choose 2 • Forms.int a (fun T (_ : Unit) => v T) T () =
    -Forms.int a (fun T (_ : Unit) => degreeSign (reversal v) T) T ()
  rw [Forms.int, Forms.int]
  split_ifs with h
  · simp
  · show _ = -(_ • (-1 : ℂ) ^ (insert a T).card • reversal v (insert a T))
    rw [reversal_apply, Finset.card_insert_of_notMem h, Nat.choose_succ_succ' _ 1,
      Nat.choose_one_right, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have h₁ : (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ T.card = 1 := by simp [← mul_pow]
    rw [pow_succ, pow_add]
    linear_combination (-(-1 : ℂ) ^ T.card.choose 2 * Forms.shuffle {a} T) * h₁

/-- The reversal commutes with linear maps of the coefficients. -/
theorem reversal_coeffMap (L : Env n ℓ →ₗ[ℂ] Env n ℓ) (v : Chains n ℓ) :
    reversal (coeffMap L v) = coeffMap L (reversal v) :=
  funext fun T => (map_smul L _ (v T)).symm

/-- The differential of the resolution is that of products in reversed order. -/
theorem ceChain_reversal (v : Chains n ℓ) :
    ceChain (reversal v) = reversal (boundary n ℓ v) := by
  rw [ceChain_eq]
  simp only [boundary, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sum,
    map_sub, reversal_extChain, reversal_intChain, reversal_coeffMap, degreeSign_intChain,
    degreeSign_coeffMap, map_neg, neg_neg, degreeSign_degreeSign, ← Finset.sum_neg_distrib, neg_sub]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_neg_distrib]
  abel

/-! ### The Chevalley–Eilenberg complex -/

/-- A product has the coefficient one, so that multiplying its coefficients by `u` from the right
gives `u` times the product. -/
theorem mulRight_wedgeList (u : Env n ℓ) (L : List (nilradical n ℓ)) :
    coeffMap (LinearMap.mulRight ℂ u) (wedgeList L) = u • wedgeList L := by
  have h : ∀ v : Chains n ℓ, u • v = coeffMap (LinearMap.mulLeft ℂ u) v := fun _ => rfl
  induction L with
  | nil =>
    funext T
    by_cases hT : T = ∅
    · subst hT; simp [wedgeList, monomial]
    · simp [wedgeList, monomial, hT]
  | cons x L ih =>
    show coeffMap _ (wedge x (wedgeList L)) = u • wedge x (wedgeList L)
    rw [← wedge_coeffMap, ih, h, h, wedge_coeffMap]

/-- The chain of `u ⊗ x₁ ∧ ⋯ ∧ x_p` is `u` times the exterior product of the `x_i`. -/
theorem chainsEquiv_prod (u : Env n ℓ) (L : List (nilradical n ℓ)) :
    chainsEquiv (u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod) = u • wedgeList L := by
  rw [chainsEquiv_tmul, exteriorEnd_prod]

/-- The module of chains as `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`.  A monomial is the product of its root vectors in
decreasing order. -/
def resolutionEquiv : Env n ℓ ⊗[ℂ] ExteriorAlgebra ℂ (nilradical n ℓ) ≃ₗ[Env n ℓ] Chains n ℓ :=
  chainsEquiv.trans (.ofInvolutive reversal reversal_reversal)

/-- The differential of the resolution is that of Chevalley and Eilenberg.  The factors of a product
are counted from zero. -/
theorem ceChain_resolutionEquiv (u : Env n ℓ) (L : List (nilradical n ℓ)) :
    ceChain (resolutionEquiv (u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod)) = resolutionEquiv (
      ∑ i : Fin L.length, (-1 : ℂ) ^ (i : ℕ) • (u * UniversalEnvelopingAlgebra.ι ℂ L[i]) ⊗ₜ
        ((L.eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod +
      ∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then (-1 : ℂ) ^ (i + j : ℕ) • u ⊗ₜ
        (ExteriorAlgebra.ι ℂ ⁅L[i], L[j]⁆ *
          (((L.eraseIdx j).eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod) else 0) := by
  refine (ceChain_reversal _).trans (congrArg reversal ?_)
  have h₁ : ∀ (c : ℂ) (t : Env n ℓ ⊗[ℂ] ExteriorAlgebra ℂ (nilradical n ℓ)),
      chainsEquiv (c • t) = c • chainsEquiv t := fun c t =>
    (chainsEquiv (n := n) (ℓ := ℓ)).toLinearMap.map_smul_of_tower c t
  have h₂ : ∀ (x : nilradical n ℓ) (L : List (nilradical n ℓ)),
      chainsEquiv (u ⊗ₜ (ExteriorAlgebra.ι ℂ x * (L.map (ExteriorAlgebra.ι ℂ)).prod)) =
        u • wedge x (wedgeList L) := fun x L => chainsEquiv_prod u (x :: L)
  show boundary n ℓ (chainsEquiv _) = chainsEquiv _
  rw [chainsEquiv_prod, boundary_smul, boundary_wedgeList, smul_add, map_add, map_sum, map_sum,
    factorTerms, bracketTerms, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [mulRight_wedgeList, h₁, chainsEquiv_prod, mul_smul, smul_comm]
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [h₁, h₂, smul_comm]
    · rw [map_zero, smul_zero]

end FurtherNotions.ChevalleyEilenberg
