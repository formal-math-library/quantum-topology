/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StableFibre
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TwoStrandValues

/-!
# The closures on two strands are different

The weight and the parity of a Koszul complex at the stable triples where its function vanishes are
invariants of the object of the derived category.  So the complexes of the unit and of the two
crossings of two strands are pairwise different, and different from those with the parities
exchanged.

## Main results

* `FurtherTheory.TwoStrands.weight_eq_of_iso`: isomorphic Koszul complexes.
* `FurtherTheory.TwoStrands.isEmpty_iso_exchange`: no Koszul complex is one with the parities
  exchanged.
* `FurtherTheory.TwoStrands.eq_of_iso_eigenvalueComplex`: the powers of the determinant.
* `FurtherTheory.TwoStrands.isEmpty_iso_commutatorComplex`,
  `FurtherTheory.TwoStrands.isEmpty_iso_crossings`: the unit and the crossings.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions evalAt)
open FurtherTheory.StableFibre

namespace FurtherTheory.TwoStrands

/-! ### Regular functions have no zero divisors -/

/-- The line through two triples. -/
def lineTriple {n : ℕ} (p q : FreeTriple n) (t : ℂ) : FreeTriple n where
  X := p.X + t • (q.X - p.X)
  Y := p.Y + t • (q.Y - p.Y)
  v := p.v + t • (q.v - p.v)
  upper i j h := by simp [p.upper h, q.upper h]
  strictlyUpper i j h := by simp [p.strictlyUpper h, q.strictlyUpper h]

theorem exists_polynomial_line {n : ℕ} (p q : FreeTriple n) (a : functions n) :
    ∃ P : Polynomial ℂ, ∀ t, a.1 (lineTriple p q t) = P.eval t :=
  exists_polynomial_of_adjoin (c := lineTriple p q) (fun x hx => by
    rcases hx with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨Polynomial.C (p.pair b i j) +
        Polynomial.X * Polynomial.C (q.pair b i j - p.pair b i j), fun t => ?_⟩
      fin_cases b <;> simp [lineTriple, FreeTriple.pair]
    · exact ⟨Polynomial.C (p.v i) + Polynomial.X * Polynomial.C (q.v i - p.v i),
        fun t => by simp [lineTriple]⟩) a.2

theorem eq_zero_or_eq_zero {n : ℕ} {a b : functions n} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_contra hab
  obtain ⟨ha, hb⟩ := not_or.1 hab
  obtain ⟨p, hp⟩ : ∃ p, a.1 p ≠ 0 := by
    by_contra hp
    push Not at hp
    exact ha (Subtype.ext (funext hp))
  obtain ⟨q, hq⟩ : ∃ q, b.1 q ≠ 0 := by
    by_contra hq
    push Not at hq
    exact hb (Subtype.ext (funext hq))
  obtain ⟨P, hP⟩ := exists_polynomial_line p q a
  obtain ⟨Q, hQ⟩ := exists_polynomial_line p q b
  have h0 : lineTriple p q 0 = p := FreeTriple.ext (by simp [lineTriple]) (by simp [lineTriple])
    (by simp [lineTriple])
  have h1 : lineTriple p q 1 = q := FreeTriple.ext (by simp [lineTriple]) (by simp [lineTriple])
    (by simp [lineTriple])
  have hPQ : P * Q = 0 := Polynomial.funext fun t => by
    rw [Polynomial.eval_mul, ← hP, ← hQ, Polynomial.eval_zero]
    exact congrFun (congrArg Subtype.val h) (lineTriple p q t)
  rcases mul_eq_zero.1 hPQ with hz | hz
  · exact hp (by rw [← h0, hP, hz, Polynomial.eval_zero])
  · exact hq (by rw [← h1, hQ, hz, Polynomial.eval_zero])

section Koszul

variable {n : ℕ} {f : functions n} {χ₀ χ₁ : EquivGroup Unit n 1 →* ℂˣ}
  (h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
  (hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p) {p : FreeTriple n}

/-- The class of an even function in the fibre. -/
def evenClass (p : FreeTriple n) (a : functions n) : Fibre (koszulComplex f h₀ h₁ hf) p :=
  Submodule.Quotient.mk ⟨(a, 0), Prod.ext (mul_zero f) rfl⟩

theorem evenClass_eq {a : functions n} (ha : evalAt p a = 0) : evenClass h₀ h₁ hf p a = 0 := by
  have h := smul_mem_trivialCycles (P := koszulComplex f h₀ h₁ hf) ha
    (m := ((1, 0) : functions n × functions n)) (Prod.ext (mul_zero f) rfl)
  have e : a • ((1, 0) : functions n × functions n) = (a, 0) :=
    Prod.ext (mul_one a) (mul_zero a)
  exact fibre_eq_zero.2
    ((congrArg (fun m => m ∈ trivialCycles (koszulComplex f h₀ h₁ hf) p) e).mp h)

theorem evenClass_congr {a b : functions n} (h : evalAt p a = evalAt p b) :
    evenClass h₀ h₁ hf p a = evenClass h₀ h₁ hf p b := by
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (evenClass_eq h₀ h₁ hf (a := a - b) (by rw [map_sub, h, sub_self]))
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext rfl (sub_zero (0 : functions n))))

/-- Where the function vanishes, the unit has a non-zero class. -/
theorem evenClass_one_ne_zero (hp : evalAt p f = 0) : evenClass h₀ h₁ hf p 1 ≠ 0 := fun h => by
  obtain ⟨_, ⟨x, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1 (fibre_eq_zero.1 h)
  have hy' : evalAt p (y : functions n × functions n).1 = 0 := by
    refine Submodule.smul_induction_on hy (fun a ha m _ => ?_) fun u v hu hv => ?_
    · exact (map_mul (evalAt p) a (m : functions n × functions n).1).trans
        (mul_eq_zero_of_left ha _)
    · exact (map_add (evalAt p) _ _).trans (by rw [hu, hv, add_zero])
  have hx : evalAt p (f * (x : functions n × functions n).2) = 0 := by
    rw [map_mul, hp, zero_mul]
  have h1 := congrArg (fun m : functions n × functions n => evalAt p m.1) e
  have h2 := (map_add (evalAt p) (f * (x : functions n × functions n).2) y.1).symm.trans h1
  rw [hx, hy', add_zero] at h2
  exact zero_ne_one (h2.trans (map_one (evalAt p)))

theorem rep_evenClass {h : EquivGroup Unit n 1} (hp : h • p = p) (a : functions n) :
    mapFibre (preservesFibre_rep (koszulComplex f h₀ h₁ hf) hp) (evenClass h₀ h₁ hf p a) =
      (χ₀ h : ℂ) • evenClass h₀ h₁ hf p a := by
  have e : evenClass h₀ h₁ hf p (functionRep n h a) = evenClass h₀ h₁ hf p a :=
    evenClass_congr h₀ h₁ hf (by rw [evalAt_functionRep, inv_smul_eq_iff.2 hp.symm])
  refine Eq.trans ?_ (congrArg ((χ₀ h : ℂ) • ·) e)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext rfl
    ((congrArg ((χ₁ h : ℂ) • ·) (map_zero (functionRep n h))).trans
      ((smul_zero (χ₁ h : ℂ)).trans (smul_zero (χ₀ h : ℂ)).symm))))

theorem sign_evenClass (a : functions n) :
    mapFibre (preservesFibre_sign (koszulComplex f h₀ h₁ hf) p) (evenClass h₀ h₁ hf p a) =
      evenClass h₀ h₁ hf p a :=
  congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext rfl neg_zero))

theorem evenClass_mem_weightSpace (a : functions n) :
    evenClass h₀ h₁ hf p a ∈ weightSpace (koszulComplex f h₀ h₁ hf) p (fun h => χ₀ h) 1 :=
  ⟨(sign_evenClass h₀ h₁ hf a).trans (one_smul ℂ _).symm,
    fun _ hp => rep_evenClass h₀ h₁ hf hp a⟩

/-- Where the function does not vanish, the fibre is zero. -/
theorem evenClass_eq_zero (hp : evalAt p f ≠ 0) (a : functions n) :
    evenClass h₀ h₁ hf p a = 0 := by
  have e : evenClass h₀ h₁ hf p a = evenClass h₀ h₁ hf p (f * ((evalAt p f)⁻¹ • a)) :=
    evenClass_congr h₀ h₁ hf (by
      rw [map_mul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hp])
  rw [e]
  exact fibre_eq_zero.2 (differential_mem_trivialCycles (P := koszulComplex f h₀ h₁ hf)
    ((0, (evalAt p f)⁻¹ • a) : functions n × functions n))

/-- The weights of the Koszul complex of a function that is not zero. -/
theorem weight_koszul (hf₀ : f ≠ 0) {χ : EquivGroup Unit n 1 → ℂ} {ε : ℂ}
    {x : Fibre (koszulComplex f h₀ h₁ hf) p}
    (hx : x ∈ weightSpace (koszulComplex f h₀ h₁ hf) p χ ε) (hne : x ≠ 0) :
    evalAt p f = 0 ∧ ε = 1 ∧ ∀ h, h • p = p → χ h = χ₀ h := by
  obtain ⟨a, ha⟩ : ∃ a, x = evenClass h₀ h₁ hf p a := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨(m.1 : functions n × functions n).1, congrArg Submodule.Quotient.mk (Subtype.ext
      (Prod.ext rfl ((eq_zero_or_eq_zero (congrArg Prod.fst m.2)).resolve_left hf₀)))⟩
  have h := evenClass_mem_weightSpace h₀ h₁ hf (p := p) a
  rw [← ha] at h
  exact ⟨by_contra fun h₀' => hne (ha.trans (evenClass_eq_zero h₀ h₁ hf h₀' a)),
    smul_left_injective ℂ hne (hx.1.symm.trans h.1),
    fun g hg => smul_left_injective ℂ hne ((hx.2 g hg).symm.trans (h.2 g hg))⟩

end Koszul

section Compare

variable {n : ℕ} {f g : functions n} {χ₀ χ₁ ψ₀ ψ₁ : EquivGroup Unit n 1 →* ℂˣ}
  {h₀ : (fun h => (χ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
  {h₁ : (fun h => (χ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
  {hf : ∀ h p, (χ₁ h : ℂ) * f.1 (h • p) = (h.2.2.2 : ℂ) * (χ₀ h : ℂ) * f.1 p}
  {k₀ : (fun h => (ψ₀ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
  {k₁ : (fun h => (ψ₁ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
  {hg : ∀ h p, (ψ₁ h : ℂ) * g.1 (h • p) = (h.2.2.2 : ℂ) * (ψ₀ h : ℂ) * g.1 p}

/-- An object of the derived category that is given by a Koszul complex has the weight of its even
generator where the function vanishes. -/
theorem exists_weight_of_iso {Z : PeriodicComplex n}
    (e : (stableQuasiIsos n).Q.obj (koszulComplex f h₀ h₁ hf) ≅ (stableQuasiIsos n).Q.obj Z)
    {p : FreeTriple n} (hp : p ∈ stableLocus n) (hfp : evalAt p f = 0) :
    ∃ y ∈ weightSpace Z p (fun h => χ₀ h) 1, y ≠ 0 := by
  obtain ⟨φ⟩ := nonempty_weightSpace_equiv e hp (fun h => χ₀ h) 1
  let x : weightSpace (koszulComplex f h₀ h₁ hf) p (fun h => χ₀ h) 1 :=
    ⟨evenClass h₀ h₁ hf p 1, evenClass_mem_weightSpace h₀ h₁ hf 1⟩
  exact ⟨(φ x).1, (φ x).2, fun h => evenClass_one_ne_zero h₀ h₁ hf hfp
    (congrArg Subtype.val (φ.map_eq_zero_iff.1 (Subtype.ext h)))⟩

/-- **Koszul complexes that are isomorphic in the derived category** vanish at the same stable
triples, and there the elements that fix the triple have the same weights. -/
theorem weight_eq_of_iso (hg₀ : g ≠ 0) (e : (stableQuasiIsos n).Q.obj (koszulComplex f h₀ h₁ hf) ≅
    (stableQuasiIsos n).Q.obj (koszulComplex g k₀ k₁ hg)) {p : FreeTriple n}
    (hp : p ∈ stableLocus n) (hfp : evalAt p f = 0) :
    evalAt p g = 0 ∧ ∀ h, h • p = p → χ₀ h = ψ₀ h := by
  obtain ⟨y, hy, hne⟩ := exists_weight_of_iso e hp hfp
  obtain ⟨hgp, -, h⟩ := weight_koszul k₀ k₁ hg hg₀ hy hne
  exact ⟨hgp, fun a ha => Units.ext (h a ha)⟩

/-- The parities of the two complexes agree as well. -/
theorem isEmpty_iso_exchange (hg₀ : g ≠ 0) {p : FreeTriple n} (hp : p ∈ stableLocus n)
    (hfp : evalAt p f = 0) :
    IsEmpty ((stableQuasiIsos n).Q.obj (koszulComplex f h₀ h₁ hf) ≅
      (stableQuasiIsos n).Q.obj (exchange (koszulComplex g k₀ k₁ hg))) := ⟨fun e => by
  obtain ⟨y, hy, hne⟩ := exists_weight_of_iso e hp hfp
  have h := (weight_koszul k₀ k₁ hg hg₀ (mem_weightSpace_exchange hy) hne).2.1
  norm_num at h⟩

end Compare

/-! ### The closures of the unit and of the crossings are different -/

/-- The stable triple of a nilpotent block `X`, `Y = 0` and the last basis vector. -/
def blockTriple : FreeTriple 2 where
  X := !![0, 1; 0, 0]
  Y := 0
  v := ![0, 1]
  upper i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  strictlyUpper _ _ _ := rfl

theorem blockTriple_mem : blockTriple ∈ stableLocus 2 :=
  (mem_stableLocus_iff_adjoin _).2 fun u => by
    have hX : blockTriple.X ∈ Algebra.adjoin ℂ {blockTriple.X, blockTriple.Y} :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    refine ⟨algebraMap ℂ _ (u 1) + u 0 • blockTriple.X,
      add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hX _), ?_⟩
    ext i
    fin_cases i <;> simp [blockTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply]

/-- The diagonal elements that fix it. -/
def blockElement (t : ℂˣ) : EquivGroup Unit 2 1 :=
  ((), fun _ => borelDiag ![t, t⁻¹], t, 1)

theorem blockElement_smul (t : ℂˣ) : blockElement t • blockTriple = blockTriple := by
  have ht := t.ne_zero
  refine FreeTriple.ext ?_ ?_ ?_
  · show ((t : ℂ) ^ 2)⁻¹ • (Matrix.diagonal (fun i => ((![t, t⁻¹] i : ℂˣ) : ℂ)) * !![0, 1; 0, 0] *
      Matrix.diagonal fun i => (((![t, t⁻¹] i)⁻¹ : ℂˣ) : ℂ)) = !![0, 1; 0, 0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  · show _ • (_ * (0 : Matrix (Fin 2) (Fin 2) ℂ) * _) = 0
    simp
  · show (t : ℂ) • (Matrix.diagonal (fun i => ((![t, t⁻¹] i : ℂˣ) : ℂ))).mulVec ![0, 1] = ![0, 1]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- The triple of a diagonal matrix `X` with different eigenvalues, `Y = 0` and a cyclic vector. -/
def diagonalTriple : FreeTriple 2 where
  X := !![1, 0; 0, 0]
  Y := 0
  v := ![1, 1]
  upper i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢
  strictlyUpper _ _ _ := rfl

theorem evalAt_diagonalTriple : evalAt diagonalTriple eigenvalueDifference = 1 :=
  sub_zero (1 : ℂ)

theorem eigenvalueDifference_ne_zero : eigenvalueDifference ≠ 0 := fun h => by
  have e := evalAt_diagonalTriple
  rw [h, map_zero] at e
  exact zero_ne_one e

theorem weightCharacter_blockElement (a b k : ℤ) (t : ℂˣ) :
    weightCharacter a b k (blockElement t) = t ^ (a - 2 * k) := by
  have h : ∀ i, OblomkovRozansky.borelEntry i (borelDiag ![t, t⁻¹]) = ![t, t⁻¹] i := fun i =>
    Units.ext (Matrix.diagonal_apply_eq _ i)
  have e : weightCharacter a b k (blockElement t) = t ^ a * 1 ^ b *
    (OblomkovRozansky.borelEntry 1 (borelDiag ![t, t⁻¹]) *
      (OblomkovRozansky.borelEntry 0 (borelDiag ![t, t⁻¹]))⁻¹) ^ k := rfl
  rw [e, h, h, one_zpow, mul_one, zpow_sub, zpow_mul, ← inv_zpow]
  congr 2
  exact (mul_inv t t).symm.trans (congrArg _ (zpow_two t).symm)

/-- The complexes of the family are pairwise different in the derived category. -/
theorem eq_of_iso_eigenvalueComplex {k l : ℤ} (e : (stableQuasiIsos 2).Q.obj (eigenvalueComplex k) ≅
    (stableQuasiIsos 2).Q.obj (eigenvalueComplex l)) : k = l := by
  have h := (weight_eq_of_iso eigenvalueDifference_ne_zero e blockTriple_mem (sub_self _)).2
    (blockElement (Units.mk0 2 two_ne_zero)) (blockElement_smul _)
  rw [weightCharacter_blockElement, weightCharacter_blockElement] at h
  have h' := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h'
  have := zpow_right_injective₀ two_pos (by norm_num) h'
  lia

theorem diagonalTriple_mem : diagonalTriple ∈ stableLocus 2 :=
  (mem_stableLocus_iff_adjoin _).2 fun u => by
    have hX : diagonalTriple.X ∈ Algebra.adjoin ℂ {diagonalTriple.X, diagonalTriple.Y} :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    refine ⟨algebraMap ℂ _ (u 1) + (u 0 - u 1) • diagonalTriple.X,
      add_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.smul_mem _ hX _), ?_⟩
    ext i
    fin_cases i <;> simp [diagonalTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply]

/-- The complex of the unit is in no member of the family: it is not zero at triples with different
eigenvalues. -/
theorem isEmpty_iso_commutatorComplex (k : ℤ) :
    IsEmpty ((stableQuasiIsos 2).Q.obj commutatorComplex ≅
      (stableQuasiIsos 2).Q.obj (eigenvalueComplex k)) := ⟨fun e => by
  have h := (weight_eq_of_iso eigenvalueDifference_ne_zero e diagonalTriple_mem
    (zero_mul _)).1
  rw [evalAt_diagonalTriple] at h
  exact one_ne_zero h⟩

/-- The closures of the two crossings are different. -/
theorem isEmpty_iso_crossings : IsEmpty ((stableQuasiIsos 2).Q.obj
    (invariantComplex (restrictToClosureObj (negativeCrossingFactorization (n := 2) 0))) ≅
      (stableQuasiIsos 2).Q.obj
        (invariantComplex (restrictToClosureObj (positiveCrossingFactorization (n := 2) 0)))) :=
  ⟨fun e => one_ne_zero (eq_of_iso_eigenvalueComplex (nonempty_closure_negativeCrossing.some.symm ≪≫
    e ≪≫ nonempty_closure_positiveCrossing.some))⟩

end FurtherTheory.TwoStrands
