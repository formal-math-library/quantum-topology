/-
The degrees of the Drinfeld–Jimbo generators of all the nodes of the affine diagram.
-/
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.GarsideBaxter.Loop.AffineDatum
import Canon.Lemmas.GarsideBaxter.Transfer.DefiningClauses
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors

/-!
# Degrees of the generators of the affine nodes

In the quantum loop algebra the node `0` has root `-θ`.  The monomials of degree `β` in the
generators `e_o`, and those in the `f_o`, span subspaces that multiply as the degrees add and on
which conjugation by a monomial in the `k_i` is multiplication by a power of `q`.

## Main declarations

* `GarsideBaxter.Transfer.degreeRoot`, `torus`, `pairQ`.
* `GarsideBaxter.Transfer.raisingSpan`, `loweringSpan`.
* `GarsideBaxter.Transfer.torus_mul_of_mem`.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped TensorProduct
open GarsideBaxter.Borel (loopK)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The image in the root lattice of the finite part of an element of the affine root lattice. -/
noncomputable def degreeRoot (β : Option I → ℕ) : I → ℤ :=
  ∑ o, (β o : ℤ) • Loop.affineRoot C o

/-- The monomial `k^μ` in the Borel algebra. -/
noncomputable def torus (μ : I → ℤ) : borel C q :=
  ⟨toLoop C q (kWeight C q μ : (QuantumAffine C q)ˣ), toLoop_kMonomial_mem_borel C q _⟩

/-- The scalar `q^{(μ, γ)}` of two elements of the root lattice. -/
def pairQ (μ γ : I → ℤ) : ℂˣ :=
  q ^ C.form μ (C.toWeight γ)

/-- The span of the monomials of degree `β` in the `e_o`. -/
noncomputable def raisingSpan (e₀ : borel C q) (β : Option I → ℕ) : Submodule ℂ (borel C q) :=
  Submodule.span ℂ {a | ∃ l : List (Option I), (∀ o, l.count o = β o) ∧
    a = (l.map (nodeE C q e₀)).prod}

/-- The span of the monomials of degree `β` in the `f_o`. -/
noncomputable def loweringSpan (f₀ : QuantumLoop C q) (β : Option I → ℕ) :
    Submodule ℂ (QuantumLoop C q) :=
  Submodule.span ℂ {a | ∃ l : List (Option I), (∀ o, l.count o = β o) ∧
    a = (l.map (nodeF C q f₀)).prod}

variable {C q}

/-- The degree zero has root zero. -/
@[simp]
theorem degreeRoot_zero : degreeRoot C (0 : Option I → ℕ) = 0 := by
  simp [degreeRoot]

/-- Roots add as degrees do. -/
theorem degreeRoot_add (β γ : Option I → ℕ) :
    degreeRoot C (β + γ) = degreeRoot C β + degreeRoot C γ := by
  simp [degreeRoot, add_smul, Finset.sum_add_distrib]

/-- The root of a single node. -/
theorem degreeRoot_single (o : Option I) : degreeRoot C (Pi.single o 1) = Loop.affineRoot C o := by
  rw [degreeRoot, Finset.sum_eq_single o (fun p _ hp => by simp [hp]) (by simp)]
  simp

omit [DecidableEq I] in
/-- The pairing is symmetric. -/
theorem pairQ_comm (μ γ : I → ℤ) : pairQ C q μ γ = pairQ C q γ μ := by
  rw [pairQ, pairQ, C.form_toWeight_comm]

omit [DecidableEq I] in
/-- The pairing is additive in its second argument. -/
theorem pairQ_add_right (μ γ δ : I → ℤ) :
    pairQ C q μ (γ + δ) = pairQ C q μ γ * pairQ C q μ δ := by
  rw [pairQ, pairQ, pairQ, ← zpow_add]
  congr 1
  simp only [CartanDatum.form, C.toWeight_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq I] in
/-- The pairing with zero. -/
@[simp]
theorem pairQ_zero_right (μ : I → ℤ) : pairQ C q μ 0 = 1 := by
  simp [pairQ, CartanDatum.form, C.toWeight_zero]

omit [DecidableEq I] in
/-- The pairing changes to its inverse with the sign. -/
theorem pairQ_neg_left (μ γ : I → ℤ) : pairQ C q (-μ) γ = (pairQ C q μ γ)⁻¹ := by
  rw [pairQ, pairQ, ← zpow_neg]
  congr 1
  simp [CartanDatum.form, neg_mul]

omit [DecidableEq I] in
/-- The pairing changes to its inverse with the sign of the second argument. -/
theorem pairQ_neg_right (μ γ : I → ℤ) : pairQ C q μ (-γ) = (pairQ C q μ γ)⁻¹ := by
  rw [pairQ_comm, pairQ_neg_left, pairQ_comm]

omit [DecidableEq I] in
/-- The scalar by which `k^μ` acts on the weight `γ`. -/
theorem prod_qPow_toWeight (μ γ : I → ℤ) :
    ∏ i, (qPow C q i ^ C.toWeight γ i) ^ μ i = pairQ C q μ γ := by
  rw [pairQ, CartanDatum.form]
  induction (Finset.univ : Finset I) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add, ← zpow_mul, qPow,
      ← zpow_natCast q (C.d a), ← zpow_mul]
    congr 2
    ring

/-- `k^μ k^ν = k^{μ + ν}`. -/
theorem torus_mul_torus (μ ν : I → ℤ) : torus C q μ * torus C q ν = torus C q (μ + ν) :=
  Subtype.ext <| by
    simp only [torus, Subalgebra.coe_mul]
    rw [← map_mul, ← Units.val_mul, kWeight_add]

/-- `k^0 = 1`. -/
@[simp]
theorem torus_zero : torus C q (0 : I → ℤ) = 1 :=
  Subtype.ext <| by
    simp only [torus, kWeight_zero, Units.val_one, map_one, OneMemClass.coe_one]

/-- The monomials `k^μ` commute. -/
theorem torus_comm (μ ν : I → ℤ) : Commute (torus C q μ) (torus C q ν) := by
  rw [Commute, SemiconjBy, torus_mul_torus, torus_mul_torus, add_comm]

/-- `k_0^s = k_θ^{-s}` and `k_i^s` are monomials `k^μ`. -/
theorem nodeK_eq_torus (s : ℤˣ) (o : Option I) :
    nodeK C q s o = torus C q ((s : ℤ) • Loop.affineRoot C o) := by
  refine Subtype.ext ?_
  cases o with
  | none =>
    simp only [nodeK, QuantumAffine.Borel.kZero, torus, kWeight, Loop.affineRoot]
    congr 3
    ext i
    simp
  | some i =>
    have hs : ((kUnit C q i ^ (s : ℤ) : (QuantumAffine C q)ˣ) : QuantumAffine C q) =
        QuantumAffine.k C q s i := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [kUnit]
    simp only [nodeK, QuantumAffine.Borel.k, torus, kWeight, Loop.affineRoot]
    rw [← hs, ← kMonomial_single]
    congr 3
    ext l
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- A monomial in the `k_i` past a weight vector. -/
theorem torus_mul_of_mem {γ : I → ℤ} {y : QuantumLoop C q}
    (hy : y ∈ adWeight C (qPow C q) (loopK C q) γ) (μ : I → ℤ) :
    (torus C q μ : QuantumLoop C q) * y =
      (pairQ C q μ γ : ℂ) • (y * (torus C q μ : QuantumLoop C q)) := by
  rw [← prod_qPow_toWeight]
  exact map_kWeight_mul_of_mem (toLoop C q) hy μ

/-- A monomial in the `k_i` has weight zero. -/
theorem torus_mem_adWeight (μ : I → ℤ) :
    (torus C q μ : QuantumLoop C q) ∈ adWeight C (qPow C q) (loopK C q) (0 : I → ℤ) := by
  refine mem_adWeight.2 fun i => ?_
  have h : (loopK C q i : QuantumLoop C q) = (torus C q (Pi.single i 1) : QuantumLoop C q) := by
    have := congrArg Subtype.val (nodeK_eq_torus (C := C) (q := q) 1 (some i))
    simp only [Units.val_one, one_smul, Loop.affineRoot] at this
    rw [← this]
    rfl
  rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, h, ← Subalgebra.coe_mul,
    ← Subalgebra.coe_mul, (torus_comm _ _).eq]

/-- The weight of `w⁺_{i_1} ⋯ w⁺_{i_k} x^+_{j,-1}`. -/
theorem foldr_wOperator_mem_adWeight (l : List I) (j : I) :
    toLoop C q (l.foldr (wOperator C q 1) (x C q 1 j (-1))) ∈
      adWeight C (qPow C q) (loopK C q) (pathSum l j) := by
  induction l with
  | nil =>
    have h := Borel.x_mem_adWeight (C := C) (q := q) 1 j (-1)
    have hw : pathSum [] j = ((1 : ℤˣ) : ℤ) • Pi.single j 1 := by
      funext a
      by_cases ha : a = j <;> simp [pathSum, ha]
    rw [List.foldr_nil, hw]
    exact h
  | cons i l ih =>
    set a := toLoop C q (l.foldr (wOperator C q 1) (x C q 1 j (-1)))
    have hpath : pathSum (i :: l) j = ((1 : ℤˣ) : ℤ) • Pi.single i 1 + pathSum l j := by
      funext b
      by_cases hb : b = i
      · subst hb; simp [pathSum]; ring
      · simp [pathSum, hb, Ne.symm hb]
    have hx := Borel.x_mem_adWeight (C := C) (q := q) 1 i 0
    have hconj : toLoop C q (QuantumAffine.k C q 1 i) * a *
        toLoop C q (QuantumAffine.k C q (-1) i) =
          ((qPow C q i ^ C.toWeight (pathSum l j) i : ℂˣ) : ℂ) • a := by
      have h := mem_adWeight.1 ih i
      rw [show (loopK C q i : QuantumLoop C q) = toLoop C q (QuantumAffine.k C q 1 i) from rfl] at h
      rw [h, smul_mul_assoc, mul_assoc, ← map_mul, k_mul_k_neg, map_one, mul_one]
    rw [List.foldr_cons, wOperator, map_sub, map_mul, map_mul, map_mul, map_mul, hconj,
      smul_mul_assoc, hpath]
    refine sub_mem (mul_mem_adWeight hx ih) (Submodule.smul_mem _ _ ?_)
    rw [add_comm]
    exact mul_mem_adWeight ih hx

section node

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- The weights of the generators `e_o`. -/
theorem nodeE_mem_adWeight (h : IsNodeZeroPair C q e₀ f₀) (o : Option I) :
    (nodeE C q e₀ o : QuantumLoop C q) ∈
      adWeight C (qPow C q) (loopK C q) (Loop.affineRoot C o) := by
  cases o with
  | some i => simpa [nodeE, Loop.affineRoot, QuantumAffine.Borel.e] using
      Borel.x_mem_adWeight (C := C) (q := q) 1 i 0
  | none =>
    obtain ⟨l, j, hp, ⟨c, hc⟩, -⟩ := isNodeZeroPair_iff.1 h
    rw [nodeE, hc]
    refine Submodule.smul_mem _ _ ?_
    rw [eZero, map_mul, Borel.toLoop_foldr_wOperator, kTheta_neg_one]
    have := mul_mem_adWeight (Borel.lowerWord_mem_adWeight (C := C) (q := q) l j)
      (torus_mem_adWeight (C := C) (q := q) (-pathSum l j))
    rw [add_zero] at this
    rw [Loop.affineRoot, ← hp.2]
    exact this

/-- The weights of the generators `f_o`. -/
theorem nodeF_mem_adWeight (h : IsNodeZeroPair C q e₀ f₀) (o : Option I) :
    nodeF C q f₀ o ∈ adWeight C (qPow C q) (loopK C q) (-Loop.affineRoot C o) := by
  cases o with
  | some i => simpa [nodeF, Loop.affineRoot] using Borel.x_mem_adWeight (C := C) (q := q) (-1) i 0
  | none =>
    obtain ⟨l, j, hp, -, ⟨c, hc⟩, -⟩ := isNodeZeroPair_iff.1 h
    rw [nodeF, hc]
    refine Submodule.smul_mem _ _ ?_
    rw [fZero, map_mul, kTheta_one]
    have := mul_mem_adWeight (torus_mem_adWeight (C := C) (q := q) (pathSum l j))
      (foldr_wOperator_mem_adWeight (C := C) (q := q) l j)
    rw [zero_add] at this
    rw [Loop.affineRoot, neg_neg, ← hp.2]
    exact this

omit [DecidableEq I] in
/-- Weights add along a list. -/
private theorem list_prod_mem_adWeight {A : Type*} [Ring A] [Algebra ℂ A] {v : I → ℂˣ}
    {k : I → Aˣ} {ι : Type*} {g : ι → A} {w : ι → I → ℤ} (hg : ∀ o, g o ∈ adWeight C v k (w o)) :
    ∀ l : List ι, (l.map g).prod ∈ adWeight C v k (l.map w).sum
  | [] => mem_adWeight.2 fun i => by simp [C.toWeight_zero]
  | o :: l => by
    simpa using mul_mem_adWeight (hg o) (list_prod_mem_adWeight hg l)

/-- The root of the degree of a list of nodes. -/
theorem sum_map_nodeRoot {l : List (Option I)} {β : Option I → ℕ} (hl : ∀ o, l.count o = β o) :
    (l.map (Loop.affineRoot C)).sum = degreeRoot C β := by
  rw [show β = fun o => l.count o from funext fun o => (hl o).symm]
  clear hl β
  induction l with
  | nil => exact degreeRoot_zero.symm
  | cons o l ih =>
    have h : (fun p => List.count p (o :: l)) = Pi.single o 1 + fun p => l.count p := by
      funext p
      by_cases hp : p = o
      · subst hp; simp [add_comm]
      · simp [hp, Ne.symm hp]
    rw [List.map_cons, List.sum_cons, ih, h, degreeRoot_add, degreeRoot_single]

/-- The weight of a monomial in the `e_o`. -/
theorem mem_adWeight_of_mem_raisingSpan (h : IsNodeZeroPair C q e₀ f₀) {β : Option I → ℕ}
    {a : borel C q} (ha : a ∈ raisingSpan C q e₀ β) :
    (a : QuantumLoop C q) ∈ adWeight C (qPow C q) (loopK C q) (degreeRoot C β) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    rw [← sum_map_nodeRoot hl, ← Subalgebra.coe_val, map_list_prod, List.map_map]
    exact list_prod_mem_adWeight (nodeE_mem_adWeight h) l
  | zero => simp
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

/-- The weight of a monomial in the `f_o`. -/
theorem mem_adWeight_of_mem_loweringSpan (h : IsNodeZeroPair C q e₀ f₀) {β : Option I → ℕ}
    {y : QuantumLoop C q} (hy : y ∈ loweringSpan C q f₀ β) :
    y ∈ adWeight C (qPow C q) (loopK C q) (-degreeRoot C β) := by
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    have := list_prod_mem_adWeight (nodeF_mem_adWeight h) l
    rwa [← sum_map_nodeRoot hl, List.sum_neg, List.map_map]
  | zero => simp
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

end node

omit [Fintype I] in
/-- The spans in the `f_o` multiply as the degrees add. -/
theorem mul_mem_loweringSpan {f₀ : QuantumLoop C q} {β γ : Option I → ℕ} {y z : QuantumLoop C q}
    (hy : y ∈ loweringSpan C q f₀ β) (hz : z ∈ loweringSpan C q f₀ γ) :
    y * z ∈ loweringSpan C q f₀ (β + γ) := by
  refine (Submodule.span_mul_span ℂ _ _).le.trans (Submodule.span_mono ?_)
    (Submodule.mul_mem_mul hy hz)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', fun o => by simp [hl, hl'], by simp⟩

end GarsideBaxter.Transfer
