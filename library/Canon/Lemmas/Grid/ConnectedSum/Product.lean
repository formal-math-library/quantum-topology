/-
The product of two grid complexes into that of their corner sum.
-/
import Canon.Lemmas.Grid.ConnectedSum.Coefficients
import Canon.Lemmas.Grid.Concordance.TopClass

/-!
# The product map of a corner sum

Read at the `O`s, a reduction of the matrix of empty rectangles of a corner sum gives a map of
the two grid complexes into the grid complex of the sum that is semilinear in each argument and
commutes with the differentials.

## Main definitions

* `Grid.evalWith`: a group algebra read as polynomials.
* `Grid.Diagram.productChain`: the map.

## Main results

* `Grid.Diagram.IsCornerSum.differential_productChain`.
* `Grid.Diagram.exists_of_mem_support_productChain`: the monomials of the image.
* `Grid.Diagram.IsCornerSum.topCoeff_productChain`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Fin Finset MvPolynomial Grid.Diagram

namespace Grid

/-- The elements of a group algebra as polynomials, an exponent being given for each index. -/
noncomputable def evalWith {M σ : Type*} (e : M → σ →₀ ℕ) :
    AddMonoidAlgebra (ZMod 2) M →+ MvPolynomial σ (ZMod 2) :=
  (Finsupp.liftAddHom fun m => (monomial (e m)).toAddMonoidHom).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

section Eval

variable {M N σ τ : Type*} (e : M → σ →₀ ℕ)

/-- The polynomial of one index. -/
theorem evalWith_single (m : M) (c : ZMod 2) :
    evalWith e (AddMonoidAlgebra.single m c) = monomial (e m) c := by
  simp [evalWith]

/-- The polynomial as a sum over the support. -/
theorem evalWith_eq_sum (f : AddMonoidAlgebra (ZMod 2) M) :
    evalWith e f = ∑ m ∈ f.coeff.support, monomial (e m) (f.coeff m) :=
  rfl

/-- Reading an image is reading along the composite. -/
theorem evalWith_mapDomain (π : N → M) (f : AddMonoidAlgebra (ZMod 2) N) :
    evalWith e (AddMonoidAlgebra.mapDomain π f) = evalWith (fun m => e (π m)) f := by
  change (Finsupp.mapDomain π f.coeff).sum (fun m c => monomial (e m) c) =
    f.coeff.sum fun m c => monomial (e (π m)) c
  exact Finsupp.sum_mapDomain_index (fun _ => map_zero _) fun _ => map_add _

/-- Renaming the variables is renaming the exponents. -/
theorem rename_evalWith (g : σ → τ) (f : AddMonoidAlgebra (ZMod 2) M) :
    rename g (evalWith e f) = evalWith (fun m => Finsupp.mapDomain g (e m)) f := by
  simp only [evalWith_eq_sum, map_sum, rename_monomial]

/-- The exponents of the polynomial. -/
theorem exists_of_mem_support_evalWith {f : AddMonoidAlgebra (ZMod 2) M} {a : σ →₀ ℕ}
    (h : a ∈ (evalWith e f).support) : ∃ m ∈ f.coeff.support, e m = a := by
  classical
  obtain ⟨m, hm, ha⟩ := Finset.mem_biUnion.1 (support_sum (evalWith_eq_sum e f ▸ h))
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset ha)).symm⟩

/-- Reading is multiplicative where the exponents are additive. -/
theorem evalWith_mul [AddMonoid M] {f g : AddMonoidAlgebra (ZMod 2) M}
    (h : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support, e (a + b) = e a + e b) :
    evalWith e (f * g) = evalWith e f * evalWith e g := by
  rw [evalWith_eq_sum e f, evalWith_eq_sum e g, AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, evalWith_single]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
    rw [h a ha b hb, monomial_mul]

end Eval

/-- A bilinear expression followed by a map that obeys the rule of a product. -/
private theorem sum_bilinear {R X Y U : Type*} [CommSemiring R] [Fintype X] [Fintype Y] [Fintype U]
    (a : X → R) (b : Y → R) (V : X → Y → U → R) (C : U → R) (E : X → X → R) (F : Y → Y → R)
    (W : X → Y → R)
    (h : ∀ x y, ∑ u, V x y u * C u = ∑ x', E x x' * W x' y + ∑ y', F y y' * W x y') :
    ∑ u, (∑ x, ∑ y, a x * b y * V x y u) * C u =
      ∑ x', ∑ y, (∑ x, a x * E x x') * b y * W x' y +
        ∑ x, ∑ y', a x * (∑ y, b y * F y y') * W x y' := by
  have h1 : ∑ u, (∑ x, ∑ y, a x * b y * V x y u) * C u =
      ∑ x, ∑ y, a x * b y * ∑ u, V x y u * C u := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp only [h1, h, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => by ring
  · simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => by ring

namespace Diagram

variable {n : ℕ}

/-- The exponents of a two-chain at the `O`s. -/
noncomputable def markExponent (G : Diagram n) (D : Fin n × Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (D (i, G.O i)).toNat

/-- The exponent at a column. -/
theorem markExponent_apply (G : Diagram n) (D : Fin n × Fin n → ℤ) (i : Fin n) :
    G.markExponent D i = (D (i, G.O i)).toNat :=
  rfl

/-- Exponents add for chains that are non-negative at the `O`s. -/
theorem markExponent_add (G : Diagram n) {D D' : Fin n × Fin n → ℤ}
    (h : ∀ i, 0 ≤ D (i, G.O i)) (h' : ∀ i, 0 ≤ D' (i, G.O i)) :
    G.markExponent (D + D') = G.markExponent D + G.markExponent D' :=
  Finsupp.ext fun i => by
    have := h i
    have := h' i
    simp only [markExponent_apply, Finsupp.add_apply, Pi.add_apply]
    omega

/-- The grid differential is the matrix of rectangles read at the `O`s. -/
theorem differential_apply_eq_sum (G : Diagram n)
    (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (z : Equiv.Perm (Fin n)) :
    G.differential (ZMod 2) (fun _ => 1) c z =
      ∑ u, c u * evalWith G.markExponent (cellMatrix n u z) := by
  classical
  rw [differential, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply, cellMatrix, Matrix.of_apply,
    map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [Finsupp.single_apply]
  split_ifs with h
  · rw [evalWith_single, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp [markExponent_apply]
  · rw [map_zero]

end Diagram

variable {o k : ℕ} [NeZero k]

/-- The exponents of the parts of a two-chain at the `O`s of a corner sum. -/
noncomputable def partsExponent (G₁ : Diagram (o + 1)) (G₂ : Diagram k) (P : CornerParts o k) :
    Fin (o + 1 + k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.addCases (fun j => (P.1 (j, G₁.O j)).toNat) fun d =>
    if finRotate k d = 0 then P.2.2.toNat else (P.2.1 (finRotate k d, G₂.O (finRotate k d))).toNat)

section Parts

variable (G₁ : Diagram (o + 1)) (G₂ : Diagram k)

/-- The exponents on the first lines. -/
theorem partsExponent_castAdd (P : CornerParts o k) (j : Fin (o + 1)) :
    partsExponent G₁ G₂ P (castAdd k j) = (P.1 (j, G₁.O j)).toNat := by
  simp [partsExponent]

/-- The exponents on the other lines. -/
theorem partsExponent_cornerLine (P : CornerParts o k) (c : Fin k) :
    partsExponent G₁ G₂ P (cornerLine c) =
      if c = 0 then P.2.2.toNat else (P.2.1 (c, G₂.O c)).toNat := by
  simp [partsExponent, cornerLine, prevLine]

end Parts

omit [NeZero k] in
/-- Every line is a first line or a corner line. -/
theorem exists_line (i : Fin (o + 1 + k)) :
    (∃ j, i = castAdd k j) ∨ ∃ c : Fin k, i = cornerLine c := by
  induction i using Fin.addCases with
  | left j => exact Or.inl ⟨j, rfl⟩
  | right d =>
    exact Or.inr ⟨finRotate k d, by rw [cornerLine, prevLine, Equiv.symm_apply_apply]⟩

omit [NeZero k] in
/-- The variables of the second summand are different. -/
theorem blockLine_injective : Function.Injective (blockLine : Fin k → Fin (o + 1 + k)) :=
  fun a b h => Fin.ext (by simpa [val_blockLine] using congrArg Fin.val h)

/-- The last line is no block line. -/
theorem blockLine_ne_cornerLine_zero (c : Fin k) :
    (blockLine c : Fin (o + 1 + k)) ≠ cornerLine 0 := fun e => by
  have := congrArg Fin.val e
  rw [val_blockLine, val_cornerLine, if_pos rfl] at this
  omega

namespace Diagram

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- The exponents of a two-chain are those of its parts. -/
theorem IsCornerSum.markExponent_eq (D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) :
    G.markExponent D = partsExponent G₁ G₂ (cornerParts o k D) := by
  refine Finsupp.ext fun i => ?_
  rcases exists_line i with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · rw [markExponent_apply, partsExponent_castAdd, hG.O_castAdd]
    rfl
  · rw [markExponent_apply, partsExponent_cornerLine, hG.O_cornerLine]
    split_ifs with hc
    · subst hc
      rw [hG.O_zero]
      rfl
    · have hO : G₂.O c ≠ 0 := fun e => hc (G₂.O.injective (e.trans hG.O_zero.symm))
      rw [← blockLine_eq_cornerLine hc, ← blockLine_eq_cornerLine hO]
      rfl

/-- The exponents of a chain spread from the first summand. -/
theorem IsCornerSum.partsExponent_spreadLeft (E : Fin (o + 1) × Fin (o + 1) → ℤ) :
    partsExponent G₁ G₂ (spreadLeft o k E) =
      Finsupp.mapDomain (castAdd k) (G₁.markExponent E) := by
  refine Finsupp.ext fun i => ?_
  rcases exists_line i with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · rw [partsExponent_castAdd, Finsupp.mapDomain_apply (castAdd_injective _ _),
      markExponent_apply]
    rfl
  · rw [partsExponent_cornerLine, Finsupp.mapDomain_of_notMem_range]
    · split_ifs with hc
      · rfl
      · have hO : G₂.O c ≠ 0 := fun e => hc (G₂.O.injective (e.trans hG.O_zero.symm))
        simp [spreadLeft, hO]
    · rintro ⟨j, hj⟩
      exact castAdd_ne_cornerLine j c hj

/-- The exponents of a chain spread from the second summand. -/
theorem IsCornerSum.partsExponent_spreadRight (F : Fin k × Fin k → ℤ) :
    partsExponent G₁ G₂ (spreadRight o k F) = Finsupp.mapDomain blockLine (G₂.markExponent F) := by
  refine Finsupp.ext fun i => ?_
  rcases exists_line i with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · rw [partsExponent_castAdd]
    by_cases hj : j = last o
    · subst hj
      rw [← blockLine_zero, Finsupp.mapDomain_apply blockLine_injective, markExponent_apply,
        hG.O_zero]
      simp [spreadRight]
    · rw [Finsupp.mapDomain_of_notMem_range]
      · simp [spreadRight, hj]
      · rintro ⟨d, hd⟩
        have := congrArg Fin.val hd
        rw [val_blockLine, val_castAdd] at this
        exact hj (Fin.ext (by rw [val_last]; omega))
  · rw [partsExponent_cornerLine]
    split_ifs with hc
    · subst hc
      rw [Finsupp.mapDomain_of_notMem_range]
      · rfl
      · rintro ⟨d, hd⟩
        exact blockLine_ne_cornerLine_zero d hd
    · rw [← blockLine_eq_cornerLine hc, Finsupp.mapDomain_apply blockLine_injective,
        markExponent_apply]
      rfl

/-- The marks of a corner sum avoid the strip. -/
theorem IsCornerSum.nonneg_at_marks {ε : ℤ} {v u : Equiv.Perm (Fin (o + 1 + k))}
    {D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ} (h : G.IsStripChain ε v u D)
    (i : Fin (o + 1 + k)) : 0 ≤ D (i, G.O i) ∧ 0 ≤ D (i, G.X i) := by
  rcases exists_line i with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [hG.O_castAdd]
      exact h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _))
    · rw [hG.X_castAdd]
      split_ifs with hj
      · rw [hj, ← blockLine_zero]
        exact h.2.1 _ _ (Or.inl (not_isStripCell_blockLine _ _))
      · exact h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _))
  · rcases eq_or_ne c 0 with rfl | hc
    · refine ⟨?_, ?_⟩
      · rw [hG.O_cornerLine, hG.O_zero]
        exact h.2.1 _ _ (Or.inr rfl)
      · rw [hG.X_cornerLine, if_pos rfl]
        exact h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _))
    · rw [← blockLine_eq_cornerLine hc]
      exact ⟨h.2.1 _ _ (Or.inl (not_isStripCell_blockLine _ _)),
        h.2.1 _ _ (Or.inl (not_isStripCell_blockLine _ _))⟩

omit hG

variable (G) in
/-- **The product map**, given the intertwiner `I`. -/
noncomputable def productChain
    (I : Matrix (Equiv.Perm (Fin (o + 1 + k))) (Equiv.Perm (Fin (o + 1 + k)))
      (CellRing (o + 1 + k)))
    (c₁ : Equiv.Perm (Fin (o + 1)) →₀ MvPolynomial (Fin (o + 1)) (ZMod 2))
    (c₂ : Equiv.Perm (Fin k) →₀ MvPolynomial (Fin k) (ZMod 2)) :
    Equiv.Perm (Fin (o + 1 + k)) →₀ MvPolynomial (Fin (o + 1 + k)) (ZMod 2) :=
  Finsupp.equivFunOnFinite.symm fun u => ∑ x, ∑ y,
    rename (castAdd k) (c₁ x) * rename blockLine (c₂ y) *
      evalWith G.markExponent (I (glue true x y) u)

variable {I J : Matrix (Equiv.Perm (Fin (o + 1 + k))) (Equiv.Perm (Fin (o + 1 + k)))
    (CellRing (o + 1 + k))}
  (c₁ c₁' : Equiv.Perm (Fin (o + 1)) →₀ MvPolynomial (Fin (o + 1)) (ZMod 2))
  (c₂ c₂' : Equiv.Perm (Fin k) →₀ MvPolynomial (Fin k) (ZMod 2))

/-- The value of the product. -/
theorem productChain_apply (u : Equiv.Perm (Fin (o + 1 + k))) :
    G.productChain I c₁ c₂ u = ∑ x, ∑ y, rename (castAdd k) (c₁ x) * rename blockLine (c₂ y) *
      evalWith G.markExponent (I (glue true x y) u) :=
  rfl

/-- The product is additive in the first argument. -/
theorem productChain_add_left :
    G.productChain I (c₁ + c₁') c₂ = G.productChain I c₁ c₂ + G.productChain I c₁' c₂ :=
  Finsupp.ext fun u => by
    simp only [productChain_apply, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- The product is additive in the second argument. -/
theorem productChain_add_right :
    G.productChain I c₁ (c₂ + c₂') = G.productChain I c₁ c₂ + G.productChain I c₁ c₂' :=
  Finsupp.ext fun u => by
    simp only [productChain_apply, Finsupp.add_apply, map_add, mul_add, add_mul,
      Finset.sum_add_distrib]

/-- The product is semilinear in the first argument. -/
theorem productChain_smul_left (q : MvPolynomial (Fin (o + 1)) (ZMod 2)) :
    G.productChain I (q • c₁) c₂ = rename (castAdd k) q • G.productChain I c₁ c₂ :=
  Finsupp.ext fun u => by
    simp only [productChain_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
      mul_assoc]

/-- The product is semilinear in the second argument. -/
theorem productChain_smul_right (q : MvPolynomial (Fin k) (ZMod 2)) :
    G.productChain I c₁ (q • c₂) = rename (blockLine (o := o)) q • G.productChain I c₁ c₂ :=
  Finsupp.ext fun u => by
    simp only [productChain_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The product with zero. -/
theorem productChain_zero_left : G.productChain I 0 c₂ = 0 :=
  Finsupp.ext fun u => by
    simp [productChain_apply]

/-- The product with zero on the right. -/
theorem productChain_zero_right : G.productChain I c₁ 0 = 0 :=
  Finsupp.ext fun u => by
    simp [productChain_apply]

/-- The monomials of a product. -/
theorem exists_of_mem_support_productChain {u : Equiv.Perm (Fin (o + 1 + k))}
    {a : Fin (o + 1 + k) →₀ ℕ} (h : a ∈ (G.productChain I c₁ c₂ u).support) :
    ∃ x, ∃ a₁ ∈ (c₁ x).support, ∃ y, ∃ a₂ ∈ (c₂ y).support,
      ∃ D ∈ (I (glue true x y) u).coeff.support,
        a = Finsupp.mapDomain (castAdd k) a₁ + Finsupp.mapDomain blockLine a₂ +
          G.markExponent D := by
  classical
  rw [productChain_apply] at h
  obtain ⟨x, -, h⟩ := Finset.mem_biUnion.1 (support_sum h)
  obtain ⟨y, -, h⟩ := Finset.mem_biUnion.1 (support_sum h)
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ h)
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hb)
  rw [support_rename_of_injective (castAdd_injective _ _), Finset.mem_image] at hb₁
  rw [support_rename_of_injective blockLine_injective, Finset.mem_image] at hb₂
  obtain ⟨a₁, ha₁, rfl⟩ := hb₁
  obtain ⟨a₂, ha₂, rfl⟩ := hb₂
  obtain ⟨D, hD, rfl⟩ := exists_of_mem_support_evalWith _ hd
  exact ⟨x, a₁, ha₁, y, a₂, ha₂, D, hD, rfl⟩

include hG

/-- The intertwiner read at the `O`s. -/
theorem IsCornerSum.sum_evalWith_mul
    (hJ : ∀ v u, J v u ≠ 0 → IsGlued v ∧ IsGlued u)
    (hJJ : ∀ v u, IsGlued v → IsGlued u →
      (J * J) v u = if v = u then annulusSum (o + 1 + k) else 0)
    (hIJ : I * cellMatrix (o + 1 + k) = J * I)
    (hIT : ∀ v u, ∀ D ∈ (I v u).coeff.support, G.IsStripChain 0 v u D)
    (hJT : ∀ v u, ∀ D ∈ (J v u).coeff.support, G.IsStripChain 1 v u D)
    (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) (z : Equiv.Perm (Fin (o + 1 + k))) :
    ∑ u, evalWith G.markExponent (I (glue true x y) u) *
      evalWith G.markExponent (cellMatrix (o + 1 + k) u z) =
      ∑ x', rename (castAdd k) (evalWith G₁.markExponent (cellMatrix (o + 1) x x')) *
          evalWith G.markExponent (I (glue true x' y) z) +
        ∑ y', rename blockLine (evalWith G₂.markExponent (cellMatrix k y y')) *
          evalWith G.markExponent (I (glue true x y') z) := by
  classical
  have hmulI : ∀ (f : CellRing (o + 1 + k)) (v u : Equiv.Perm (Fin (o + 1 + k))),
      (∀ D ∈ f.coeff.support, ∀ i, 0 ≤ D (i, G.O i)) →
        evalWith G.markExponent (f * I v u) =
          evalWith G.markExponent f * evalWith G.markExponent (I v u) := fun f v u hf =>
    evalWith_mul _ fun D hD D' hD' =>
      G.markExponent_add (hf D hD) fun i => (hG.nonneg_at_marks (hIT v u D' hD') i).1
  have hnc : ∀ v u, ∀ D ∈ (cellMatrix (o + 1 + k) v u).coeff.support, ∀ i : Fin (o + 1 + k),
      0 ≤ D (i, G.O i) := fun v u D hD i => by
    obtain ⟨r, -, -, rfl⟩ := exists_of_mem_support_cellMatrix hD
    unfold RectB.chain
    split_ifs <;> norm_num
  have h1 : ∑ u, evalWith G.markExponent (I (glue true x y) u) *
      evalWith G.markExponent (cellMatrix (o + 1 + k) u z) =
      evalWith G.markExponent ((I * cellMatrix (o + 1 + k)) (glue true x y) z) := by
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm (evalWith _ _), mul_comm (I _ _), hmulI _ _ _ (hnc u z)]
  rw [h1, hIJ, Matrix.mul_apply, map_sum]
  have h2 : ∀ w, evalWith G.markExponent (J (glue true x y) w * I w z) =
      evalWith (partsExponent G₁ G₂) (cornerRing o k (J (glue true x y) w)) *
        evalWith G.markExponent (I w z) := fun w => by
    rw [hmulI _ _ _ fun D hD i => (hG.nonneg_at_marks (hJT _ _ D hD) i).1]
    congr 1
    rw [cornerRing, AddMonoidAlgebra.mapDomainRingHom_apply, evalWith_mapDomain]
    exact congrArg (fun e => evalWith e _) (funext hG.markExponent_eq)
  simp only [h2]
  rw [← Fintype.sum_of_injective (fun p : Equiv.Perm (Fin (o + 1)) × Equiv.Perm (Fin k) =>
      glue true p.1 p.2) (fun p q h => Prod.ext (glue_inj h).2.1 (glue_inj h).2.2) _ _
      (fun w hw => ?_) (fun _ => rfl), Fintype.sum_prod_type]
  · simp only [hG.cornerRing_apply_strip hJ hJJ hJT, map_add, apply_ite (evalWith _), map_zero,
      add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    congr 1
    · refine Finset.sum_congr rfl fun x' _ => ?_
      congr 1
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, evalWith_mapDomain, rename_evalWith]
      exact congrArg (fun e => evalWith e _) (funext hG.partsExponent_spreadLeft)
    · rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun y' _ => ?_
      congr 1
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, evalWith_mapDomain, rename_evalWith]
      exact congrArg (fun e => evalWith e _) (funext hG.partsExponent_spreadRight)
  · by_cases h0 : J (glue true x y) w = 0
    · rw [h0, map_zero, map_zero, zero_mul]
    obtain ⟨-, σ, x', y', rfl⟩ := hJ _ _ h0
    cases σ
    · rw [hG.cornerRing_apply_block hJ hJJ hJT, map_zero, zero_mul]
    · exact absurd ⟨(x', y'), rfl⟩ hw

/-- **The product commutes with the differentials.** -/
theorem IsCornerSum.differential_productChain
    (hJ : ∀ v u, J v u ≠ 0 → IsGlued v ∧ IsGlued u)
    (hJJ : ∀ v u, IsGlued v → IsGlued u →
      (J * J) v u = if v = u then annulusSum (o + 1 + k) else 0)
    (hIJ : I * cellMatrix (o + 1 + k) = J * I)
    (hIT : ∀ v u, ∀ D ∈ (I v u).coeff.support, G.IsStripChain 0 v u D)
    (hJT : ∀ v u, ∀ D ∈ (J v u).coeff.support, G.IsStripChain 1 v u D) :
    G.differential (ZMod 2) (fun _ => 1) (G.productChain I c₁ c₂) =
      G.productChain I (G₁.differential (ZMod 2) (fun _ => 1) c₁) c₂ +
        G.productChain I c₁ (G₂.differential (ZMod 2) (fun _ => 1) c₂) := by
  classical
  refine Finsupp.ext fun z => ?_
  have hd : ∀ x', rename (castAdd k) (G₁.differential (ZMod 2) (fun _ => 1) c₁ x') =
      ∑ x, rename (castAdd k) (c₁ x) *
        rename (castAdd k) (evalWith G₁.markExponent (cellMatrix (o + 1) x x')) := fun x' => by
    rw [differential_apply_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun x _ => map_mul _ _ _
  have hd' : ∀ y', rename (blockLine (o := o)) (G₂.differential (ZMod 2) (fun _ => 1) c₂ y') =
      ∑ y, rename blockLine (c₂ y) *
        rename blockLine (evalWith G₂.markExponent (cellMatrix k y y')) := fun y' => by
    rw [differential_apply_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun y _ => map_mul _ _ _
  rw [differential_apply_eq_sum, Finsupp.add_apply]
  simp only [productChain_apply, hd, hd']
  exact sum_bilinear _ _ _ _ _ _ _ fun x y =>
    hG.sum_evalWith_mul hJ hJJ hIJ hIT hJT x y z

/-- The strip state of the top states is the top state. -/
theorem IsCornerSum.glue_topState :
    glue true G₁.topState G₂.topState = G.topState := by
  refine Equiv.ext fun i => Fin.ext ?_
  have hk := NeZero.pos k
  have hlast : ∀ j : Fin (o + 1), G₁.topState j = 0 ↔ j = last o := fun j => by
    rw [topState, Equiv.trans_apply, Fin.ext_iff, coe_finRotate_eq, Fin.val_zero]
    refine ⟨fun h => G₁.O.injective (Fin.ext ?_), fun h => ?_⟩
    · rw [hG.O_last, val_last]
      split_ifs at h with h'
      omega
    · subst h
      rw [hG.O_last, val_last, if_pos rfl]
  rcases exists_line i with ⟨j, rfl⟩ | ⟨c, rfl⟩
  · rw [glue_castAdd, show G.topState (castAdd k j) = finRotate _ (G.O (castAdd k j)) from rfl,
      hG.O_castAdd, coe_finRotate_eq, val_castAdd]
    have := (G₁.O j).isLt
    by_cases hj : j = last o
    · subst hj
      rw [if_pos ⟨rfl, (hlast _).2 rfl⟩, val_cornerLine, hG.O_last, val_last,
        show G₂.topState 0 = finRotate k (G₂.O 0) from rfl, hG.O_zero]
      simp only [Fin.ext_iff, coe_finRotate_eq, Fin.val_zero]
      have := hG.two_le_right
      simp only [show ¬ 0 + 1 = k by omega, show ¬ (0 + 1 = 0) by omega,
        show ¬ o + 1 = o + 1 + k by omega, if_false]
    · rw [if_neg fun h => hj ((hlast j).1 h.2), val_castAdd,
        show G₁.topState j = finRotate _ (G₁.O j) from rfl, coe_finRotate_eq]
      have h1 : (G₁.O j : ℕ) ≠ o := fun h =>
        hj (G₁.O.injective (Fin.ext (by rw [hG.O_last, val_last, h])))
      split_ifs <;> omega
  · rw [glue_cornerLine, show G.topState (cornerLine c) = finRotate _ (G.O (cornerLine c)) from rfl,
      hG.O_cornerLine, coe_finRotate_eq, val_cornerLine]
    rcases eq_or_ne c 0 with rfl | hc
    · simp [hG.O_zero]
      omega
    · have hO : G₂.O c ≠ 0 := fun e => hc (G₂.O.injective (e.trans hG.O_zero.symm))
      rw [if_neg fun h => hc h.2, if_neg hO, val_cornerLine,
        show G₂.topState c = finRotate k (G₂.O c) from rfl]
      simp only [Fin.ext_iff, coe_finRotate_eq, Fin.val_zero]
      have := (G₂.O c).isLt
      rw [ne_eq, Fin.ext_iff, Fin.val_zero] at hO
      repeat' split
      all_goals omega

/-- **The product multiplies the coefficients at the top states.** -/
theorem IsCornerSum.topCoeff_productChain (hI1 : ∀ v, IsGlued v → I v v = 1)
    (hI : ∀ v u, I v u ≠ 0 → IsGlued v ∧ (u = v ∨ ¬ IsGlued u)) :
    G.topCoeff (G.productChain I c₁ c₂) = G₁.topCoeff c₁ * G₂.topCoeff c₂ := by
  classical
  have hzero : ∀ x y, glue true x y ≠ G.topState → I (glue true x y) G.topState = 0 := by
    intro x y h
    by_contra hne
    rcases (hI _ _ hne).2 with h' | h'
    · exact h h'.symm
    · exact h' ⟨_, _, _, hG.glue_topState.symm⟩
  simp only [topCoeff_apply, productChain_apply, map_sum, map_mul, constantCoeff_rename]
  rw [Fintype.sum_eq_single G₁.topState fun x hx => Finset.sum_eq_zero fun y _ => by
      rw [hzero x y fun h => hx (glue_inj (h.trans hG.glue_topState.symm)).2.1, map_zero, map_zero,
        mul_zero],
    Fintype.sum_eq_single G₂.topState fun y hy => by
      rw [hzero _ y fun h => hy (glue_inj (h.trans hG.glue_topState.symm)).2.2, map_zero, map_zero,
        mul_zero],
    hG.glue_topState, hI1 _ ⟨_, _, _, hG.glue_topState.symm⟩, AddMonoidAlgebra.one_def,
    evalWith_single, show G.markExponent 0 = 0 from Finsupp.ext fun i => rfl]
  simp

end Diagram

end Grid
