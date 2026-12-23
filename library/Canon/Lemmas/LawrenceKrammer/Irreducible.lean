import Canon.Lemmas.LawrenceKrammer.Cap
import Canon.Lemmas.LawrenceKrammer.Positivity
import Canon.Lemmas.LawrenceKrammer.Rep
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Irreducibility of the Lawrence–Krammer representation

Over a field `F`, the matrices `LawrenceKrammer.genMatrix q t n i` have no common stable subspace
other than zero and the whole space, as soon as `F` carries a valuation for which `q` is a unit
and `t` is a non-zero element of positive valuation
(`LawrenceKrammer.eq_bot_or_eq_top_of_mulVec_mem`). This covers the field of rational functions
in `t` over any field containing `q ≠ 0`.

The proof uses the cup–cap matrix `capMatrix q t n i`, for which `q capMatrix` is the matrix of
`(σ_i - 1)(σ_i + q)`; it has rank at most one, with image in the line of the basis vector
`v_{i,i+1}`. If it does not vanish on a stable subspace `W`, then `W` contains `v_{i,i+1}`, hence
every basis vector. If all of them vanish on `W`, the vectors of `W` with coordinates in the
valuation ring reduce, modulo the maximal ideal, to vectors on which the matrices at `t = 0`
satisfy `(σ_i - 1)(σ_i + q) = 0`; the row identities of
`Canon.Lemmas.LawrenceKrammer.Positivity` then force these vectors to vanish, and `W = 0`.

The last section restates the result for the Lawrence–Krammer representation of the braid group
on `n ≥ 2` strands (`LawrenceKrammer.isIrreducible_of_valuation`), and constructs a suitable
valuation on the field `ℚ(κ, t)` for `q = -κ⁻²` (`LawrenceKrammer.isIrreducible_fractionRing`):
a valuation ring that dominates the local ring of `ℚ[κ, t]` at the point `κ = 1`, `t = 0`.
-/

namespace LawrenceKrammer

open Finsupp

open scoped Matrix

section Ring

variable {R : Type*} [CommRing R] (q t : R)

/-- The coordinate vector of the pair `(a, b)`: the basis vector `v_{a,b}` if `a < b < n`, and
zero otherwise. -/
def basisVec (n a b : ℕ) : Pair n → R :=
  fun γ => if (γ.1.1 : ℕ) = a ∧ (γ.1.2 : ℕ) = b then 1 else 0

variable {n : ℕ}

/-- The vector `basisVec n a b` is embedded as the basis vector `(a, b)` of the free module on
`ℕ × ℕ`. -/
theorem emb_basisVec {a b : ℕ} (hab : a < b) (hb : b < n) :
    emb n (basisVec (R := R) n a b) = single (a, b) 1 := by
  have ha : a < n := by omega
  have h : basisVec (R := R) n a b =
      Pi.single (⟨(⟨a, ha⟩, ⟨b, hb⟩), by simpa [Fin.lt_def] using hab⟩ : Pair n) 1 := by
    funext γ
    rw [basisVec, Pi.single_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [h, emb, Fintype.linearCombination_apply_single, one_smul]

/-- Every coordinate vector is a combination of the vectors `basisVec`. -/
theorem eq_sum_basisVec (x : Pair n → R) :
    x = ∑ γ : Pair n, x γ • basisVec n (γ.1.1 : ℕ) (γ.1.2 : ℕ) := by
  funext β
  rw [Finset.sum_apply, Finset.sum_eq_single β]
  · simp [basisVec]
  · intro γ _ hγ
    have : ¬ ((β.1.1 : ℕ) = (γ.1.1 : ℕ) ∧ (β.1.2 : ℕ) = (γ.1.2 : ℕ)) := by
      rintro ⟨h1, h2⟩
      exact hγ (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))
    simp [basisVec, this]
  · intro h
    exact absurd (Finset.mem_univ β) h

/-- Third case of the formula, for matrices: `σ_i v_{i,b} = v_{i+1,b}` if `i + 1 < b`. -/
theorem genMatrix_mulVec_basisVec_left (i : Fin (n - 1)) {b : ℕ} (hib : (i : ℕ) + 1 < b)
    (hb : b < n) :
    genMatrix q t n i *ᵥ basisVec n (i : ℕ) b = basisVec n ((i : ℕ) + 1) b := by
  apply emb_injective
  rw [← act_emb, emb_basisVec (by omega) hb, emb_basisVec hib hb, act_three q t rfl hib]

/-- Fifth case of the formula, for matrices: `σ_i v_{a,i} = v_{a,i+1}` if `a < i`. -/
theorem genMatrix_mulVec_basisVec_right (i : Fin (n - 1)) {a : ℕ} (hai : a < (i : ℕ)) :
    genMatrix q t n i *ᵥ basisVec n a (i : ℕ) = basisVec n a ((i : ℕ) + 1) := by
  have hi : (i : ℕ) + 1 < n := by have := i.isLt; omega
  apply emb_injective
  rw [← act_emb, emb_basisVec hai (by omega), emb_basisVec (by omega) hi,
    act_five q t rfl hai]

/-- The cup–cap matrix maps every vector to a multiple of the basis vector `v_{i,i+1}`. -/
theorem exists_capMatrix_mulVec (i : Fin (n - 1)) (x : Pair n → R) :
    ∃ r : R, capMatrix q t n i *ᵥ x = r • basisVec n (i : ℕ) ((i : ℕ) + 1) := by
  refine ⟨∑ γ : Pair n, capCoeff q t i (γ.1.1 : ℕ) (γ.1.2 : ℕ) * x γ, ?_⟩
  funext β
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, basisVec, smul_eq_mul]
  by_cases h : ((i : ℕ), (i : ℕ) + 1) = ((β.1.1 : ℕ), (β.1.2 : ℕ))
  · have h1 := (Prod.mk.injEq _ _ _ _).mp h
    rw [if_pos ⟨h1.1.symm, h1.2.symm⟩, mul_one]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [capMatrix, Matrix.of_apply, if_pos h]
  · have h1 : ¬ ((β.1.1 : ℕ) = (i : ℕ) ∧ (β.1.2 : ℕ) = (i : ℕ) + 1) := by
      rintro ⟨h2, h3⟩
      exact h (by rw [h2, h3])
    rw [if_neg h1, mul_zero]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [capMatrix, Matrix.of_apply, if_neg h, zero_mul]

/-- The cup–cap matrix in terms of the matrix of the generator:
`q capMatrix = (σ_i - 1)(σ_i + q)`, applied to a vector. -/
theorem smul_capMatrix_mulVec (i : Fin (n - 1)) (x : Pair n → R) :
    q • (capMatrix q t n i *ᵥ x) = genMatrix q t n i *ᵥ (genMatrix q t n i *ᵥ x) +
      (q - 1) • (genMatrix q t n i *ᵥ x) - q • x := by
  have h := congrArg (fun N : Matrix (Pair n) (Pair n) R => N *ᵥ x) (genMatrix_sq q t i)
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec] at h
  rw [h]
  module

/-- The cup–cap matrices are compatible with ring homomorphisms. -/
theorem capMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (i : Fin (n - 1)) :
    (capMatrix q t n i).map f = capMatrix (f q) (f t) n i := by
  ext a b
  simp only [Matrix.map_apply, capMatrix, Matrix.of_apply, capCoeff]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the coordinates commutes with the matrix of a generator. -/
theorem genMatrix_mulVec_comp {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1))
    (x : Pair n → R) :
    genMatrix (f q) (f t) n i *ᵥ (f ∘ x) = f ∘ (genMatrix q t n i *ᵥ x) := by
  funext γ
  rw [Function.comp_apply, RingHom.map_mulVec, genMatrix_map]

/-- Applying a ring homomorphism to the coordinates commutes with the cup–cap matrix. -/
theorem capMatrix_mulVec_comp {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1))
    (x : Pair n → R) :
    capMatrix (f q) (f t) n i *ᵥ (f ∘ x) = f ∘ (capMatrix q t n i *ᵥ x) := by
  funext γ
  rw [Function.comp_apply, RingHom.map_mulVec, capMatrix_map]

/-- A coordinate vector on which all the forms `lamc n a b`, `a < b < n`, vanish is zero. -/
theorem eq_zero_of_lamc_eq_zero (v : Pair n → R)
    (h : ∀ a b : ℕ, a < b → b < n → lamc q n a b v = 0) : v = 0 := by
  have hsingle : ∀ β : Pair n,
      (fun j : Pair n => if β = j then (1 : R) else 0) = Pi.single β 1 := by
    intro β
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  have key : ∀ d : ℕ, ∀ γ : Pair n, n ≤ (γ.1.2 : ℕ) + d → v γ = 0 := by
    intro d
    induction d with
    | zero => intro γ hγ; have := γ.1.2.isLt; omega
    | succ d ih =>
      intro γ hγ
      have h1 := h (γ.1.1 : ℕ) (γ.1.2 : ℕ) γ.2 γ.1.2.isLt
      rw [LinearMap.pi_apply_eq_sum_univ (lamc q n (γ.1.1 : ℕ) (γ.1.2 : ℕ)) v,
        Finset.sum_eq_single γ] at h1
      · rw [hsingle, lamc_single] at h1
        simpa using h1
      · intro β _ hβ
        rw [hsingle, lamc_single]
        by_cases h3 : (β.1.1 : ℕ) = (γ.1.1 : ℕ)
        · have h4 : (β.1.2 : ℕ) ≠ (γ.1.2 : ℕ) := fun h4 =>
            hβ (Subtype.ext (Prod.ext (Fin.ext h3) (Fin.ext h4)))
          by_cases h5 : (γ.1.2 : ℕ) < (β.1.2 : ℕ)
          · rw [ih β (by omega), zero_smul]
          · rw [if_pos h3, if_neg h4, if_neg h5, smul_zero]
        · rw [if_neg h3, smul_zero]
      · intro h2
        exact absurd (Finset.mem_univ γ) h2
  funext γ
  exact key n γ (Nat.le_add_left _ _)

end Ring

section Domain

variable {k : Type*} [CommRing k] [IsDomain k] {q : k} {n : ℕ}

/-- At `t = 0`, a set of vectors that is stable under the matrices of the generators and on
which every cup–cap matrix `capMatrix q 0 n i` vanishes contains only the zero vector. -/
theorem eq_zero_of_capMatrix_mulVec_eq_zero (hq : q ≠ 0) (T : Set (Pair n → k))
    (hT : ∀ (i : Fin (n - 1)), ∀ v ∈ T, genMatrix q 0 n i *ᵥ v ∈ T)
    (hH : ∀ (i : Fin (n - 1)), ∀ v ∈ T, capMatrix q 0 n i *ᵥ v = 0) {v : Pair n → k}
    (hv : v ∈ T) : v = 0 := by
  have hself : ∀ (i : Fin (n - 1)), ∀ v ∈ T, lamc q n i ((i : ℕ) + 1) v = 0 := by
    intro i v hv
    have h1 : q • v = genMatrix q 0 n i *ᵥ (genMatrix q 0 n i *ᵥ v + (q - 1) • v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      have := smul_capMatrix_mulVec q 0 i v
      rw [hH i v hv, smul_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    have h2 := congrArg (lamc q n i ((i : ℕ) + 1)) h1
    rw [lamc_mulVec_self, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hq
  have hall : ∀ d j : ℕ, j + 1 + d < n → ∀ v ∈ T, lamc q n j (j + 1 + d) v = 0 := by
    intro d
    induction d with
    | zero => intro j hj v hv; exact hself ⟨j, by omega⟩ v hv
    | succ d ih =>
      intro j hj v hv
      have h1 := lamc_mulVec_right q (⟨j + 1 + d, by omega⟩ : Fin (n - 1)) (j := j)
        (by simp only; omega) v
      simp only at h1
      rw [ih j (by omega) _ (hT _ v hv), ih j (by omega) v hv, mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hq
  apply eq_zero_of_lamc_eq_zero q
  intro a b hab hb
  have := hall (b - a - 1) a (by omega) v hv
  have e : a + 1 + (b - a - 1) = b := by omega
  rwa [e] at this

end Domain

section Field

variable {F : Type*} [Field F] {q t : F} {n : ℕ} {W : Submodule F (Pair n → F)}

/-- A subspace that is stable under the matrix of a generator is stable under its inverse. -/
theorem mem_of_genMatrix_mulVec_mem (hq : q ≠ 0) (ht : t ≠ 0) {i : Fin (n - 1)}
    (hW : ∀ x ∈ W, genMatrix q t n i *ᵥ x ∈ W) {x : Pair n → F}
    (hx : genMatrix q t n i *ᵥ x ∈ W) : x ∈ W := by
  have h1 : genAdjoint q t n i *ᵥ (genMatrix q t n i *ᵥ x) ∈ W := by
    rw [genAdjoint]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    exact W.add_mem (W.add_mem (hW _ (hW _ hx)) (W.smul_mem _ (hW _ hx))) (W.smul_mem _ hx)
  rw [Matrix.mulVec_mulVec, genAdjoint_mul_genMatrix, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (W.smul_mem_iff (mul_ne_zero ht (pow_ne_zero 3 hq))).1 h1

/-- A subspace that is stable under the matrices of all generators and contains one of the basis
vectors `v_{i,i+1}` is the whole space. -/
theorem eq_top_of_basisVec_mem (hq : q ≠ 0) (ht : t ≠ 0)
    (hW : ∀ (i : Fin (n - 1)), ∀ x ∈ W, genMatrix q t n i *ᵥ x ∈ W) {i : ℕ} (hi : i + 1 < n)
    (hmem : basisVec n i (i + 1) ∈ W) : W = ⊤ := by
  -- moving the second index
  have hright : ∀ a b : ℕ, a < b → b + 1 < n →
      (basisVec n a b ∈ W ↔ basisVec n a (b + 1) ∈ W) := by
    intro a b hab hb
    have h := genMatrix_mulVec_basisVec_right q t (⟨b, by omega⟩ : Fin (n - 1)) (a := a) hab
    constructor
    · intro hm
      have := hW ⟨b, by omega⟩ _ hm
      rwa [h] at this
    · intro hm
      rw [← h] at hm
      exact mem_of_genMatrix_mulVec_mem hq ht (hW _) hm
  -- moving the first index
  have hleft : ∀ a b : ℕ, a + 1 < b → b < n →
      (basisVec n a b ∈ W ↔ basisVec n (a + 1) b ∈ W) := by
    intro a b hab hb
    have h := genMatrix_mulVec_basisVec_left q t (⟨a, by omega⟩ : Fin (n - 1)) (b := b) hab hb
    constructor
    · intro hm
      have := hW ⟨a, by omega⟩ _ hm
      rwa [h] at this
    · intro hm
      rw [← h] at hm
      exact mem_of_genMatrix_mulVec_mem hq ht (hW _) hm
  -- the vectors `v_{c,c+1}`
  have hdiag : ∀ c : ℕ, c + 1 < n → (basisVec n c (c + 1) ∈ W ↔ basisVec n 0 1 ∈ W) := by
    intro c
    induction c with
    | zero => intro _; rfl
    | succ c ih =>
      intro hc
      rw [← ih (by omega), hright c (c + 1) (by omega) hc, hleft c (c + 1 + 1) (by omega) hc]
  have h01 : basisVec n 0 1 ∈ W := (hdiag i hi).1 hmem
  -- all basis vectors
  have hall : ∀ d a : ℕ, a + 1 + d < n → basisVec n a (a + 1 + d) ∈ W := by
    intro d
    induction d with
    | zero => intro a ha; exact (hdiag a ha).2 h01
    | succ d ih =>
      intro a ha
      rw [hleft a (a + 1 + (d + 1)) (by omega) ha]
      have := ih (a + 1) (by omega)
      have e : a + 1 + 1 + d = a + 1 + (d + 1) := by omega
      rwa [e] at this
  rw [eq_top_iff]
  intro x _
  rw [eq_sum_basisVec x]
  refine W.sum_mem fun γ _ => W.smul_mem _ ?_
  have hγ : (γ.1.1 : ℕ) < (γ.1.2 : ℕ) := γ.2
  have hγ2 := γ.1.2.isLt
  have := hall ((γ.1.2 : ℕ) - (γ.1.1 : ℕ) - 1) (γ.1.1 : ℕ) (by omega)
  have e : (γ.1.1 : ℕ) + 1 + ((γ.1.2 : ℕ) - (γ.1.1 : ℕ) - 1) = (γ.1.2 : ℕ) := by omega
  rwa [e] at this

/-- A non-zero finite family of elements of a field can be rescaled so that all its members lie
in a given valuation subring and one of them is `1`. -/
theorem exists_coe_eq_mul {ι : Type*} [Finite ι] (A : ValuationSubring F) {x : ι → F}
    (hx : x ≠ 0) : ∃ (c : F) (y : ι → A) (γ₀ : ι), (∀ γ, (y γ : F) = c * x γ) ∧ y γ₀ = 1 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨γ₁, hγ₁⟩ := Function.ne_iff.1 hx
  obtain ⟨γ₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun γ => A.valuation (x γ))
    ⟨γ₁, Finset.mem_univ _⟩
  have hv0 : A.valuation (x γ₀) ≠ 0 := by
    intro h
    have h1 := hmax γ₁ (Finset.mem_univ _)
    rw [h] at h1
    exact hγ₁ (A.valuation.zero_iff.1 (le_antisymm h1 zero_le))
  have h0 : x γ₀ ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hmem : ∀ γ, (x γ₀)⁻¹ * x γ ∈ A := by
    intro γ
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hv0), mul_one]
    exact hmax γ (Finset.mem_univ _)
  exact ⟨(x γ₀)⁻¹, fun γ => ⟨_, hmem γ⟩, γ₀, fun γ => rfl, Subtype.ext (inv_mul_cancel₀ h0)⟩

/-- If `q` is a unit and `t` has positive valuation for some valuation of the field `F`, then a
subspace that is stable under the matrices of all generators and on which every cup–cap matrix
`capMatrix q t n i` vanishes is zero. -/
theorem eq_bot_of_capMatrix_mulVec_eq_zero (A : ValuationSubring F) (hq : A.valuation q = 1)
    (ht : A.valuation t < 1)
    (hW : ∀ (i : Fin (n - 1)), ∀ x ∈ W, genMatrix q t n i *ᵥ x ∈ W)
    (hH : ∀ (i : Fin (n - 1)), ∀ x ∈ W, capMatrix q t n i *ᵥ x = 0) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  obtain ⟨c, y, γ₀, hy, hy1⟩ := exists_coe_eq_mul A hx0
  have hyW : A.subtype ∘ y ∈ W := by
    have : A.subtype ∘ y = c • x := funext fun γ => hy γ
    rw [this]
    exact W.smul_mem c hx
  set qA : A := ⟨q, (A.valuation_le_one_iff q).1 hq.le⟩ with hqA
  set tA : A := ⟨t, (A.valuation_le_one_iff t).1 ht.le⟩ with htA
  have hres_t : IsLocalRing.residue A tA = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((A.valuation_lt_one_iff tA).2 ht)
  have hres_q : IsLocalRing.residue A qA ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit qA).2 ((A.valuation_eq_one_iff qA).2 hq)
  have hzero := eq_zero_of_capMatrix_mulVec_eq_zero hres_q
    {v | ∃ z : Pair n → A, A.subtype ∘ z ∈ W ∧ v = IsLocalRing.residue A ∘ z}
    (by
      rintro i v ⟨z, hz, rfl⟩
      refine ⟨genMatrix qA tA n i *ᵥ z, ?_, ?_⟩
      · rw [← genMatrix_mulVec_comp]
        exact hW i _ hz
      · rw [← genMatrix_mulVec_comp, hres_t])
    (by
      rintro i v ⟨z, hz, rfl⟩
      have h1 : A.subtype ∘ (capMatrix qA tA n i *ᵥ z) = 0 := by
        rw [← capMatrix_mulVec_comp]
        exact hH i _ hz
      have h2 : capMatrix qA tA n i *ᵥ z = 0 := by
        funext γ
        exact A.subtype_injective (congrFun h1 γ)
      have h3 := capMatrix_mulVec_comp qA tA (IsLocalRing.residue A) i z
      rw [hres_t, h2] at h3
      rw [h3]
      funext γ
      simp)
    (v := IsLocalRing.residue A ∘ y) ⟨y, hyW, rfl⟩
  have := congrFun hzero γ₀
  rw [Function.comp_apply, hy1, map_one] at this
  exact one_ne_zero this

/-- **Irreducibility of the Lawrence–Krammer matrices.** If `q` is a unit and `t` is a non-zero
element of positive valuation for some valuation of the field `F`, then a subspace that is
stable under the matrices of all generators is zero or the whole space. -/
theorem eq_bot_or_eq_top_of_mulVec_mem (A : ValuationSubring F) (hq : A.valuation q = 1)
    (ht : A.valuation t < 1) (ht0 : t ≠ 0) (W : Submodule F (Pair n → F))
    (hW : ∀ (i : Fin (n - 1)), ∀ x ∈ W, genMatrix q t n i *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact zero_ne_one hq
  by_cases h : ∀ (i : Fin (n - 1)), ∀ x ∈ W, capMatrix q t n i *ᵥ x = 0
  · exact Or.inl (eq_bot_of_capMatrix_mulVec_eq_zero A hq ht hW h)
  · right
    simp only [not_forall] at h
    obtain ⟨i, x, hx, hne⟩ := h
    obtain ⟨r, hr⟩ := exists_capMatrix_mulVec q t i x
    have hmem : q • (capMatrix q t n i *ᵥ x) ∈ W := by
      rw [smul_capMatrix_mulVec]
      exact W.sub_mem (W.add_mem (hW i _ (hW i _ hx)) (W.smul_mem _ (hW i _ hx)))
        (W.smul_mem _ hx)
    rw [hr] at hmem hne
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hne (zero_smul _ _)
    exact eq_top_of_basisVec_mem hq0 ht0 hW (i := i) (by have := i.isLt; omega)
      ((W.smul_mem_iff hr0).1 ((W.smul_mem_iff hq0).1 hmem))

/-- Irreducibility of the Lawrence–Krammer matrices, for the linear maps of the matrices. -/
theorem eq_bot_or_eq_top_of_forall_le_comap (A : ValuationSubring F) (hq : A.valuation q = 1)
    (ht : A.valuation t < 1) (ht0 : t ≠ 0) (W : Submodule F (Pair n → F))
    (hW : ∀ i : Fin (n - 1), W ≤ W.comap (Matrix.toLin' (genMatrix q t n i))) :
    W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_eq_top_of_mulVec_mem A hq ht ht0 W fun i x hx => by
    have := hW i hx
    rwa [Submodule.mem_comap, Matrix.toLin'_apply] at this

end Field

section Representation

/-- For a prime ideal `P` of a ring `R` that embeds into a field `F`, there is a valuation of
`F` for which the elements of `P` have valuation less than one and the elements of `R` outside
`P` have valuation one. -/
theorem exists_valuationSubring_of_isPrime {R F : Type*} [CommRing R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) (P : Ideal R) [P.IsPrime] :
    ∃ A : ValuationSubring F, (∀ r ∈ P, A.valuation (algebraMap R F r) < 1) ∧
      ∀ r ∉ P, A.valuation (algebraMap R F r) = 1 := by
  have hunit : ∀ y : P.primeCompl, IsUnit (algebraMap R F y) := by
    intro y
    refine IsUnit.mk0 _ fun h => y.2 ?_
    have : (y : R) = 0 := hinj (by rw [h, map_zero])
    rw [this]
    exact P.zero_mem
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    (IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P) hunit)
  have hval : ∀ r : R, ((IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
      hunit).codRestrict A.toSubring hA (algebraMap R (Localization.AtPrime P) r) : F) =
      algebraMap R F r := fun r => IsLocalization.lift_eq hunit r
  refine ⟨A, fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hval r, ← A.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h1 := hloc.map_nonunit _ h
    rw [IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P] at h1
    exact h1 hr
  · rw [← hval r, ← A.valuation_eq_one_iff]
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P r).2 hr).map _

/-- The field of fractions of the polynomial ring in two variables `κ = X 0` and `t = X 1` over
`ℚ` has a valuation for which `κ` has valuation one and `t` has valuation less than one. -/
theorem exists_valuationSubring_fractionRing {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] :
    ∃ A : ValuationSubring F,
      A.valuation (algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0)) = 1 ∧
      A.valuation (algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1)) < 1 := by
  have : (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ))).IsPrime :=
    RingHom.ker_isPrime _
  obtain ⟨A, h1, h2⟩ := exists_valuationSubring_of_isPrime
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F)
    (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)))
  refine ⟨A, h2 _ ?_, h1 _ ?_⟩
  · simp [RingHom.mem_ker]
  · simp [RingHom.mem_ker]

variable {F : Type*} [Field F] {n : ℕ}

/-- If `q` has valuation one and `t` has valuation less than one for some valuation of the
field `F`, then the Lawrence–Krammer representation of the braid group on `n ≥ 2` strands over
`F`, acting on coordinate vectors, is irreducible. -/
theorem isIrreducible_of_valuation (A : ValuationSubring F) (q t : Fˣ)
    (hq : A.valuation (q : F) = 1) (ht : A.valuation (t : F) < 1) (hn : 2 ≤ n)
    (ρ : Representation F (Braid.BraidGroup n) (Pair n → F))
    (hρ : ∀ b v, ρ b v = (rep q t n b : Matrix (Pair n) (Pair n) F) *ᵥ v) :
    ρ.IsIrreducible := by
  have : Nonempty (Pair n) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have h1 : (⊥ : Submodule F (Pair n → F)) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h1
  refine ⟨fun W => ?_⟩
  have hW : ∀ (i : Fin (n - 1)), ∀ x ∈ W.toSubmodule,
      genMatrix (q : F) (t : F) n i *ᵥ x ∈ W.toSubmodule := by
    intro i x hx
    have := W.apply_mem_toSubmodule (Braid.BraidGroup.σ i) hx
    rwa [hρ, rep_σ_val] at this
  rcases eq_bot_or_eq_top_of_mulVec_mem A hq ht t.ne_zero W.toSubmodule hW with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- Over the field of fractions `F` of the polynomial ring in two variables `κ = X 0` and
`t = X 1` over `ℚ`, the Lawrence–Krammer representation of the braid group on `n ≥ 2` strands
with parameters `q = -κ⁻²` and `t`, acting on coordinate vectors, is irreducible. -/
theorem isIrreducible_fractionRing [Algebra (MvPolynomial (Fin 2) ℚ) F]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (κ t : Fˣ)
    (hκ : (κ : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0))
    (ht : (t : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1)) (hn : 2 ≤ n)
    (ρ : Representation F (Braid.BraidGroup n) (Pair n → F))
    (hρ : ∀ b v, ρ b v = (rep (-(κ ^ 2)⁻¹) t n b : Matrix (Pair n) (Pair n) F) *ᵥ v) :
    ρ.IsIrreducible := by
  obtain ⟨A, h1, h2⟩ := exists_valuationSubring_fractionRing (F := F)
  refine isIrreducible_of_valuation A (-(κ ^ 2)⁻¹) t ?_ (by rwa [ht]) hn ρ hρ
  rw [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Valuation.map_neg,
    map_inv₀, map_pow, hκ, h1, one_pow, inv_one]

end Representation

end LawrenceKrammer
