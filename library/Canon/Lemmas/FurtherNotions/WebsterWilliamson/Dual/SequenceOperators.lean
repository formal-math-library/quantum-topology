import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ImageBasis
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Operators on maps from a sequence of objects

Let `A 0`, `A 1`, ... be a sequence of objects, and let `M b` be objects for all integers `b`. The
families of maps `A n ⟶ M b` have composites with maps between neighbouring members of the sequence,
and with maps between neighbouring targets. If the composites with the powers of a map are a basis
of the maps, then the coefficients of a sum are unique. This is used with the expansion of a product
of differences of commuting operators.

## Main definitions

* `FurtherNotions.WebsterWilliamson.pairProduct B`: a product of differences of two kinds of variables.
* `FurtherNotions.WebsterWilliamson.fromNext t`, `FurtherNotions.WebsterWilliamson.toNext x`: the composites
  with maps between neighbours.
* `FurtherNotions.WebsterWilliamson.toFamily p`: the composites with maps of the targets.
* `FurtherNotions.WebsterWilliamson.chain g`: the composite of maps between neighbours.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_prod_sub_apply_eq_sum`: the expansion of a product of
  differences.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_sum_pow_toFamily`: the coefficients of a sum are unique.
-/

open CategoryTheory MvPolynomial

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Polynomials

variable {V V' : Type*} [AddCommGroup V] [AddCommGroup V']

section Map

variable {κ κ' : Type*} {Φ : MvPolynomial κ ℤ →ₐ[ℤ] Module.End ℤ V}
  {Φ' : MvPolynomial κ' ℤ →ₐ[ℤ] Module.End ℤ V'} {f : V →ₗ[ℤ] V'} {σ : κ → κ'}
  (h : ∀ i v, f (Φ (X i) v) = Φ' (X (σ i)) (f v))

include h

/-- A map that is compatible with the variables is compatible with all polynomials. -/
theorem map_polynomial_apply (p : MvPolynomial κ ℤ) (v : V) :
    f (Φ p v) = Φ' (rename σ p) (f v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C r => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Module.End.mul_apply, hp, h, map_mul, map_mul, rename_X, Module.End.mul_apply]

/-- The expansion of a product of differences with one variable. -/
theorem exists_prod_sub_apply_eq_sum (x : κ') (I : Finset κ) (v : V) : ∃ y : ℕ → V, y I.card = v ∧
    Φ' (∏ i ∈ I, (X x - X (σ i))) (f v) =
      ∑ j ∈ Finset.range (I.card + 1), (Φ' (X x) ^ j) (f (y j)) := by
  let p : Polynomial (MvPolynomial κ ℤ) := ∏ i ∈ I, (Polynomial.X - Polynomial.C (X i))
  have hp : p.natDegree = I.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card ..
  have h₁ : ∏ i ∈ I, (X x - X (σ i)) =
      ∑ j ∈ Finset.range (I.card + 1), X x ^ j * rename σ (p.coeff j) := by
    have h₂ := p.eval₂_eq_sum_range' (rename (R := ℤ) σ).toRingHom (n := I.card + 1) (by lia) (X x)
    simp only [mul_comm (X x ^ _)]
    refine Eq.trans ?_ h₂
    simp [p, Polynomial.eval₂_finsetProd]
  refine ⟨fun j ↦ Φ (p.coeff j) v, ?_, ?_⟩
  · have h₂ : p.coeff I.card = 1 := by
      rw [← hp]
      exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    simp [h₂]
  · rw [h₁, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Module.End.mul_apply, map_pow, map_polynomial_apply h]

end Map

variable {κ : Type*} [Fintype κ] {N : ℕ} {B B' : κ × Fin N → Finset (Fin N)}

/-- The product of the differences for pairs of indices. -/
def pairProduct (B : κ × Fin N → Finset (Fin N)) : MvPolynomial ((κ × Fin N) ⊕ (κ × Fin N)) ℤ :=
  ∏ s, ∏ i ∈ B s, (X (.inr s) - X (.inl (s.1, i)))

theorem pairProduct_eq_mul {t : κ × Fin N} (h : B' t = ∅) (h' : ∀ s ≠ t, B' s = B s) :
    pairProduct B = pairProduct B' * ∏ i ∈ B t, (X (.inr t) - X (.inl (t.1, i))) := by
  classical
  rw [pairProduct, ← Finset.prod_erase_mul _ _ (Finset.mem_univ t)]
  refine congrArg (· * _) (Eq.trans ?_ (Finset.prod_erase_mul _ _ (Finset.mem_univ t)))
  rw [h, Finset.prod_empty, mul_one]
  exact Finset.prod_congr rfl fun s hs ↦ by rw [h' s (Finset.ne_of_mem_erase hs)]

/-- The differences for the pairs with one index act before the others. -/
theorem pairProduct_apply {t : κ × Fin N} (h : B' t = ∅) (h' : ∀ s ≠ t, B' s = B s)
    {Φ : MvPolynomial (Fin N ⊕ Unit) ℤ →ₐ[ℤ] Module.End ℤ V}
    {Φ' : MvPolynomial ((κ × Fin N) ⊕ (κ × Fin N)) ℤ →ₐ[ℤ] Module.End ℤ V'} {f : V →ₗ[ℤ] V'}
    (h₀ : ∀ i v, f (Φ (X (.inl i)) v) = Φ' (X (.inl (t.1, i))) (f v))
    (h₁ : ∀ v, f (Φ (X (.inr ())) v) = Φ' (X (.inr t)) (f v)) (v : V) :
    Φ' (pairProduct B') (f (Φ (∏ i ∈ B t, (X (.inr ()) - X (.inl i))) v)) =
      Φ' (pairProduct B) (f v) := by
  let τ : Fin N ⊕ Unit → (κ × Fin N) ⊕ (κ × Fin N) := Sum.map (Prod.mk t.1) fun _ ↦ t
  have h₂ : ∀ i v, f (Φ (X i) v) = Φ' (X (τ i)) (f v)
    | .inl i, v => h₀ i v
    | .inr _, v => h₁ v
  rw [pairProduct_eq_mul h h', map_mul, Module.End.mul_apply, map_polynomial_apply h₂]
  simp [τ]

end Polynomials

section Sequences

variable {D : Type*} [Category* D] [Preadditive D] {A : ℕ → D} {M M' : ℤ → D}

/-- The composites with maps between neighbouring members of the sequence of the sources. -/
def fromNext (t : ∀ n, A n ⟶ A (n + 1)) : Module.End ℤ (∀ n b, A n ⟶ M b) where
  toFun v n b := t n ≫ v (n + 1) b
  map_add' v w := by
    ext n b
    exact Preadditive.comp_add ..
  map_smul' r v := by
    ext n b
    exact Preadditive.comp_zsmul ..

/-- The composites with maps between neighbouring members of the family of the targets. -/
def toNext (x : ∀ b b' : ℤ, b + 1 = b' → (M b ⟶ M b')) : Module.End ℤ (∀ n b, A n ⟶ M b) where
  toFun v n b := v n (b - 1) ≫ x (b - 1) b (sub_add_cancel b 1)
  map_add' v w := by
    ext n b
    exact Preadditive.add_comp ..
  map_smul' r v := by
    ext n b
    exact Preadditive.zsmul_comp ..

/-- The composites with maps between the members of two families of targets. -/
def toFamily (p : ∀ b, M b ⟶ M' b) : (∀ n b, A n ⟶ M b) →ₗ[ℤ] ∀ n b, A n ⟶ M' b where
  toFun v n b := v n b ≫ p b
  map_add' v w := by
    ext n b
    exact Preadditive.add_comp ..
  map_smul' r v := by
    ext n b
    exact Preadditive.zsmul_comp ..

variable {x y : ∀ b b' : ℤ, b + 1 = b' → (M b ⟶ M b')} {t u : ∀ n, A n ⟶ A (n + 1)}

theorem toNext_apply (v : ∀ n b, A n ⟶ M b) {b b' : ℤ} (h : b + 1 = b') (n : ℕ) :
    toNext x v n b' = v n b ≫ x b b' h := by
  obtain rfl : b = b' - 1 := eq_sub_of_add_eq h
  rfl

theorem commute_fromNext (h : ∀ n, t n ≫ u (n + 1) = u n ≫ t (n + 1)) :
    Commute (fromNext (M := M) t) (fromNext u) := by
  refine LinearMap.ext fun v ↦ funext fun n ↦ funext fun b ↦ ?_
  change t n ≫ u (n + 1) ≫ _ = u n ≫ t (n + 1) ≫ _
  rw [← Category.assoc, h, Category.assoc]

theorem commute_toNext (h : ∀ b b' b'' (h : b + 1 = b') (h' : b' + 1 = b''),
    x b b' h ≫ y b' b'' h' = y b b' h ≫ x b' b'' h') :
    Commute (toNext (A := A) x) (toNext y) := by
  refine LinearMap.ext fun v ↦ funext fun n ↦ funext fun b ↦ ?_
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, Category.assoc, h]

theorem commute_fromNext_toNext : Commute (fromNext (M := M) t) (toNext x) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ funext fun _ ↦ (Category.assoc _ _ _).symm

variable {p : ∀ b, M b ⟶ M' b} {x' : ∀ b b' : ℤ, b + 1 = b' → (M' b ⟶ M' b')}

theorem toFamily_fromNext (v : ∀ n b, A n ⟶ M b) :
    toFamily p (fromNext t v) = fromNext t (toFamily p v) :=
  funext fun _ ↦ funext fun _ ↦ Category.assoc _ _ _

theorem toFamily_toNext (h : ∀ b b' (h : b + 1 = b'), x b b' h ≫ p b' = p b ≫ x' b b' h)
    (v : ∀ n b, A n ⟶ M b) : toFamily p (toNext x v) = toNext x' (toFamily p v) := by
  funext n b
  change (_ ≫ x _ _ _) ≫ p b = (_ ≫ p (b - 1)) ≫ _
  rw [Category.assoc, h, Category.assoc]

/-- Let maps of the targets have powers `q i` that are a basis. Then the coefficients of a sum of
products with the powers determine it, for every member of the sequence. -/
theorem eq_zero_of_sum_pow_toFamily {q : ∀ (i : ℕ) (b b' : ℤ), b + i = b' → (M' b ⟶ M' b')}
    (hq : ∀ (i : ℕ) (v : ∀ n b, A n ⟶ M' b) (n : ℕ) (b b' : ℤ) (h : b + i = b'),
      (toNext x' ^ i) v n b' = v n b ≫ q i b b' h) {d : ℕ}
    (hb : ∀ (b : ℤ) (t : Fin d → ℤ) (ht : ∀ i, t i + (i : ℕ) = b),
      IsImageBasis (𝟭 D) fun i ↦ p (t i) ≫ q i (t i) b (ht i)) {y : ℕ → ∀ n b, A n ⟶ M b} {n : ℕ}
    (hy : (∑ i ∈ Finset.range d, (toNext x' ^ i) (toFamily p (y i))) n = 0) {i : ℕ} (hi : i < d) :
    y i n = 0 := by
  funext b
  let t (j : Fin d) : ℤ := b + i - (j : ℕ)
  have ht (j : Fin d) : t j + (j : ℕ) = b + i := sub_add_cancel _ _
  have h₂ := congrFun hy (b + i)
  rw [← Fin.sum_univ_eq_sum_range fun i ↦ (toNext x' ^ i) (toFamily p (y i)),
    Finset.sum_apply, Finset.sum_apply] at h₂
  have h₃ : ∑ j : Fin d, y j n (t j) ≫ p (t j) ≫ q j (t j) (b + i) (ht j) = 0 := by
    refine (Finset.sum_congr rfl fun j _ ↦ Eq.symm ?_).trans h₂
    exact (hq j _ n _ _ (ht j)).trans (Category.assoc _ _ _)
  have h₄ := congrFun ((hb _ t ht _ 0).unique (y₁ := fun j ↦ y j n (t j)) (y₂ := 0) h₃ (by simp))
    ⟨i, hi⟩
  have h₅ : t ⟨i, hi⟩ = b := add_sub_cancel_right b (i : ℤ)
  exact h₅ ▸ h₄

/-- The composite of maps between neighbouring members of a sequence. -/
def chain : ∀ {m : ℕ} (_ : Fin m → ∀ n, A n ⟶ A (n + 1)), A 0 ⟶ A m
  | 0, _ => 𝟙 _
  | m + 1, g => chain (g ∘ Fin.castSucc) ≫ g (Fin.last m) m

/-- Let `a s` be maps between neighbouring sources that agree with maps `x s` between neighbouring
targets for the maps `v`. Then products of differences `a s - t j` for `v` are such products for the
maps `x s`. -/
theorem exists_map_eq_prod_apply {κ : Type*} {V : Type*} [AddCommGroup V]
    {f : (∀ n b, A n ⟶ M b) →ₗ[ℤ] V} {Φ : MvPolynomial (κ ⊕ κ) ℤ →ₐ[ℤ] Module.End ℤ V}
    {t a : κ → ∀ n, A n ⟶ A (n + 1)} {x : κ → ∀ b b' : ℤ, b + 1 = b' → (M b ⟶ M b')}
    (h₁ : ∀ j v, f (fromNext (t j) v) = Φ (X (.inl j)) (f v))
    (h₂ : ∀ s v, f (toNext (x s) v) = Φ (X (.inr s)) (f v))
    (ha : ∀ s j n, a s n ≫ t j (n + 1) = t j n ≫ a s (n + 1))
    (hx : ∀ s s' b b' b'' (h : b + 1 = b') (h' : b' + 1 = b''),
      x s b b' h ≫ x s' b' b'' h' = x s' b b' h ≫ x s b' b'' h') {m : ℕ} (p : Fin m → κ × κ)
    {v : ∀ n b, A n ⟶ M b} (hv : ∀ s, fromNext (a s) v = toNext (x s) v) :
    ∃ v', (∀ b, v' 0 b = chain (fun i n ↦ a (p i).1 n - t (p i).2 n) ≫ v m b) ∧
      f v' = Φ (∏ i, (X (.inr (p i).1) - X (.inl (p i).2))) (f v) := by
  induction m generalizing v with
  | zero => exact ⟨v, fun b ↦ (Category.id_comp _).symm, by simp⟩
  | succ m ih =>
    let w := fromNext (a (p (Fin.last m)).1) v - fromNext (t (p (Fin.last m)).2) v
    have h₃ (s : κ) : fromNext (a s) w = toNext (x s) w := by
      rw [map_sub, map_sub]
      refine congrArg₂ _ ?_ ?_
      · rw [hv, ← Module.End.mul_apply, ← Module.End.mul_apply, commute_fromNext_toNext.eq,
          (commute_toNext (hx s _)).eq, Module.End.mul_apply, Module.End.mul_apply, hv]
      · rw [← Module.End.mul_apply, ← Module.End.mul_apply, (commute_fromNext (ha s _)).eq,
          ← commute_fromNext_toNext.eq, Module.End.mul_apply, Module.End.mul_apply, hv]
    obtain ⟨v', h, h'⟩ := ih (p ∘ Fin.castSucc) h₃
    refine ⟨v', fun b ↦ (h b).trans (Eq.trans ?_ (Category.assoc _ _ _).symm), h'.trans ?_⟩
    · exact congrArg (_ ≫ ·) (Preadditive.sub_comp ..).symm
    · have h₄ : f w = Φ (X (.inr (p (Fin.last m)).1) - X (.inl (p (Fin.last m)).2)) (f v) := by
        rw [map_sub f, hv, h₁, h₂, map_sub Φ]
        rfl
      rw [h₄, Fin.prod_univ_castSucc, map_mul]
      rfl

end Sequences

end FurtherNotions.WebsterWilliamson
