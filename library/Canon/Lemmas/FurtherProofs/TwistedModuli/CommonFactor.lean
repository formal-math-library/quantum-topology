/-
The common factor of two representations whose tensor products agree.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointIrreducible
import Mathlib.Analysis.Matrix.PosDef

/-!
# The common factor of two representations

Let `σ` be an adjoint-irreducible family of unitary matrices of large size, `σ*` its conjugate
and `σ₀` a family of small size.  If unitary families `τ` and `τ₀` satisfy
`τ ⊗ σ₀ ⊗ σ* ≅ τ₀ ⊗ σ ⊗ σ*` and their sizes are the same multiple `n` of those of `σ` and `σ₀`, then
`τ ≅ ω ⊗ σ` and `τ₀ ≅ ω ⊗ σ₀` for a family `ω` of unitary matrices of size `n`.

## Main results

* `TwistedModuli.IsAdjointIrreducible.exists_commonFactor`
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace TwistedModuli

/-- **A positive semidefinite matrix is the Gram matrix of vectors that span a space.** -/
theorem exists_conjTranspose_mul_self_eq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℂ}
    (hS : S.PosSemidef) :
    ∃ (m : ℕ) (L : Matrix (Fin m) ι ℂ) (R : Matrix ι (Fin m) ℂ), Lᴴ * L = S ∧ L * R = 1 := by
  classical
  let U : Matrix ι ι ℂ := hS.1.eigenvectorUnitary
  let l : ι → ℝ := hS.1.eigenvalues
  have hU : star U * U = 1 := mem_unitaryGroup_iff'.1 hS.1.eigenvectorUnitary.2
  have hl : ∀ i, (√(l i) : ℂ) * √(l i) = l i := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hS.eigenvalues_nonneg i)]
  have h1 : S = U * diagonal (fun i => (l i : ℂ)) * star U := by
    conv_lhs => rw [hS.1.spectral_theorem]
    rfl
  let e := (Fintype.equivFin {i // l i ≠ 0}).symm
  refine ⟨_, of fun k j => (√(l (e k)) : ℂ) * star (U j (e k)),
    of fun j k => (√(l (e k)) : ℂ)⁻¹ * U j (e k), ?_, ?_⟩
  · ext i j
    rw [h1, mul_apply, mul_apply]
    simp only [conjTranspose_apply, of_apply, mul_diagonal, star_apply, star_mul', star_star]
    rw [e.sum_comp fun x : {i // l i ≠ 0} => star (√(l x) : ℂ) * U i x *
        ((√(l x) : ℂ) * star (U j x)),
      ← Finset.sum_subtype (Finset.univ.filter fun x => l x ≠ 0) (by simp) fun x =>
        star (√(l x) : ℂ) * U i x * ((√(l x) : ℂ) * star (U j x)), Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hl x, Complex.star_def, Complex.conj_ofReal]
      ring
    · intro x _ hx h
      exact hx (by simp [h])
  · ext i j
    have h2 := congrFun (congrFun hU (e i)) (e j)
    have h3 : (√(l (e j)) : ℂ) ≠ 0 := fun h => (e j).2 (by
      have := hl (e j)
      rw [h, mul_zero] at this
      exact_mod_cast this.symm)
    rw [mul_apply] at h2 ⊢
    simp only [of_apply, star_apply] at h2 ⊢
    calc _ = (√(l (e i)) : ℂ) * (√(l (e j)) : ℂ)⁻¹ * ∑ x, star (U x (e i)) * U x (e j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [h2, one_apply, one_apply]
        by_cases h : i = j
        · subst h
          simp [h3]
        · rw [if_neg h, if_neg fun h' => h (e.injective (Subtype.ext h')), mul_zero]

variable {X r s t b : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype b] [DecidableEq r]
  [DecidableEq s]

/-- The columns of a matrix with rows `t × (s × r)`, read as matrices with rows `t`. -/
def reshape (G : Matrix (t × (s × r)) b ℂ) : Matrix t ((b × s) × r) ℂ :=
  of fun p u => G (p, (u.1.2, u.2)) u.1.1

theorem mul_reshape {G : Matrix (t × (s × r)) b ℂ} {M : Matrix t t ℂ} {A : Matrix b b ℂ}
    {C : Matrix s s ℂ} {U : Matrix r r ℂ} (hC : C ∈ unitaryGroup s ℂ) (hU : U ∈ unitaryGroup r ℂ)
    (h : M ⊗ₖ (C ⊗ₖ U.map star) * G = G * A) :
    M * reshape G = reshape G * (A ⊗ₖ C.map star) ⊗ₖ U := by
  classical
  have hC' : Cᴴ * C = 1 := mem_unitaryGroup_iff'.1 hC
  have hU' : Uᵀ * U.map star = 1 := by
    have h1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
    have h2 := congrArg transpose h1
    rw [transpose_mul, transpose_one] at h2
    exact h2
  have h1 : M ⊗ₖ (1 : Matrix (s × r) (s × r) ℂ) * G =
      (1 : Matrix t t ℂ) ⊗ₖ (Cᴴ ⊗ₖ Uᵀ) * (G * A) := by
    rw [← h, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hC', hU', one_mul,
      one_kronecker_one]
  ext p ⟨⟨i, j⟩, q⟩
  have h2 := congrFun (congrFun h1 (p, (j, q))) i
  simp only [mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, ite_mul, mul_ite,
    zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  simp only [reshape, mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, map_apply]
  rw [h2]
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_))
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [conjTranspose_apply, transpose_apply]; ring

variable {σ : X → Matrix r r ℂ} {σ₀ : X → Matrix s s ℂ} {τ : X → Matrix t t ℂ}
  {τ₀ : X → Matrix b b ℂ}

theorem map_star_mem {C : Matrix s s ℂ} (hC : C ∈ unitaryGroup s ℂ) :
    C.map star ∈ unitaryGroup s ℂ := by
  have h := congrArg transpose (mem_unitaryGroup_iff'.1 hC)
  rw [transpose_mul, transpose_one] at h
  have h1 : star (C.map star) = Cᵀ := Matrix.ext fun i j => star_star (C j i)
  exact mem_unitaryGroup_iff'.2 (h1 ▸ h)

theorem card_le_card_of_conjTranspose_mul_self {u : Type*} [Fintype u] [DecidableEq u]
    {E : Matrix t u ℂ} (h : Eᴴ * E = 1) : Fintype.card u ≤ Fintype.card t := by
  rw [← rank_one (R := ℂ) (n := u), ← h]
  exact (rank_mul_le_right _ _).trans (rank_le_card_height _)

theorem eq_of_kronecker_eq [Nonempty r] {U : Matrix r r ℂ} (hU : U ∈ unitaryGroup r ℂ)
    {u v : Type*} [Finite v] {A B : Matrix u v ℂ} (h : A ⊗ₖ U = B ⊗ₖ U) : A = B := by
  classical
  have := Fintype.ofFinite v
  have h1 := congrArg (· * (1 : Matrix v v ℂ) ⊗ₖ star U) h
  simp only [← mul_kronecker_mul, Matrix.mul_one, mem_unitaryGroup_iff.1 hU] at h1
  ext i j
  simpa using congrFun (congrFun h1 (i, Classical.arbitrary r)) (j, Classical.arbitrary r)

/-- **The common factor**: if `τ ⊗ σ₀ ⊗ σ* ≅ τ₀ ⊗ σ ⊗ σ*`, then `τ ≅ ω ⊗ σ` and `τ₀ ≅ ω ⊗ σ₀`. -/
theorem IsAdjointIrreducible.exists_commonFactor [DecidableEq t] [DecidableEq b] [Nonempty r]
    [Nonempty s] (hσ : IsAdjointIrreducible σ) (hu : ∀ x, σ x ∈ unitaryGroup r ℂ)
    (hu₀ : ∀ x, σ₀ x ∈ unitaryGroup s ℂ) (hτ : ∀ x, τ x ∈ unitaryGroup t ℂ)
    (hτ₀ : ∀ x, τ₀ x ∈ unitaryGroup b ℂ) {n : ℕ} (ht : Fintype.card t = n * Fintype.card r)
    (hb : Fintype.card b = n * Fintype.card s)
    (hr : (Fintype.card b * Fintype.card s) ^ 2 + 1 < Fintype.card r ^ 2)
    {T : Matrix (t × (s × r)) (b × (r × r)) ℂ} (hT : Tᴴ * T = 1)
    (h : ∀ x, τ x ⊗ₖ (σ₀ x ⊗ₖ (σ x).map star) * T = T * τ₀ x ⊗ₖ (σ x ⊗ₖ (σ x).map star)) :
    ∃ (ω : X → Matrix (Fin n) (Fin n) ℂ) (E : Matrix t (Fin n × r) ℂ)
      (B : Matrix (Fin n × s) b ℂ), (∀ x, ω x ∈ unitaryGroup (Fin n) ℂ) ∧ Eᴴ * E = 1 ∧
        Bᴴ * B = 1 ∧ (∀ x, τ x * E = E * ω x ⊗ₖ σ x) ∧ ∀ x, ω x ⊗ₖ σ₀ x * B = B * τ₀ x := by
  -- the invariant vector of `σ ⊗ σ*`
  let D : Matrix (b × (r × r)) b ℂ := of fun p i => if p.1 = i ∧ p.2.1 = p.2.2 then 1 else 0
  have hD1 : ∀ x, τ₀ x ⊗ₖ (σ x ⊗ₖ (σ x).map star) * D = D * τ₀ x := fun x => by
    ext ⟨i, k, l⟩ j
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff.1 (hu x)) k) l
    simp only [mul_apply, star_apply] at h1
    simp only [D, mul_apply, Fintype.sum_prod_type, ite_and, kroneckerMap_apply, map_apply,
      of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul]
    rw [← Finset.mul_sum, h1, one_apply, mul_ite, mul_one, mul_zero]
  have hD2 : Dᴴ * D = (Fintype.card r : ℂ) • 1 := by
    ext i j
    simp [D, mul_apply, Fintype.sum_prod_type, ite_and, one_apply, eq_comm]
  let G := T * D
  have hG1 : ∀ x, τ x ⊗ₖ (σ₀ x ⊗ₖ (σ x).map star) * G = G * τ₀ x := fun x => by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hD1, ← Matrix.mul_assoc]
  have hG2 : Gᴴ * G = (Fintype.card r : ℂ) • 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul, hD2]
  -- the blocks of the intertwiner have scalar products
  let A' : X → Matrix (b × s) (b × s) ℂ := fun x => τ₀ x ⊗ₖ (σ₀ x).map star
  have hA' : ∀ x, A' x ∈ unitaryGroup (b × s) ℂ := fun x =>
    kronecker_mem_unitary (hτ₀ x) (map_star_mem (hu₀ x))
  have hG3 : ∀ x, τ x * reshape G = reshape G * A' x ⊗ₖ σ x := fun x =>
    mul_reshape (hu₀ x) (hu x) (hG1 x)
  obtain ⟨S, hS⟩ := hσ.exists_eq_kronecker_one hu (A := A') (B := A')
    (T := (reshape G)ᴴ * reshape G) (by rwa [Fintype.card_prod, ← sq])
    (fun x => ⟨⟨A' x, star (A' x), mem_unitaryGroup_iff.1 (hA' x),
      mem_unitaryGroup_iff'.1 (hA' x)⟩, rfl⟩) fun x => by
    have hV := kronecker_mem_unitary (hA' x) (hu x)
    have h1 : (A' x ⊗ₖ σ x)ᴴ * ((reshape G)ᴴ * reshape G * A' x ⊗ₖ σ x) =
        (reshape G)ᴴ * reshape G := by
      have h2 : (reshape G * A' x ⊗ₖ σ x)ᴴ * (reshape G * A' x ⊗ₖ σ x) =
          (reshape G)ᴴ * reshape G := by
        rw [← hG3, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (τ x)ᴴ]
        exact (congrArg (fun M => (reshape G)ᴴ * (M * reshape G))
          (mem_unitaryGroup_iff'.1 (hτ x))).trans (by rw [Matrix.one_mul])
      rwa [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (reshape G)ᴴ] at h2
    have h2 := congrArg (A' x ⊗ₖ σ x * ·) h1
    rw [← Matrix.mul_assoc] at h2
    exact (h2.symm.trans (by rw [show A' x ⊗ₖ σ x * (A' x ⊗ₖ σ x)ᴴ = 1 from hV.2, Matrix.one_mul]))
  have hSp : S.PosSemidef := by
    let q := Classical.arbitrary r
    have h1 : S = ((reshape G).submatrix id fun i => (i, q))ᴴ *
        (reshape G).submatrix id fun i => (i, q) := by
      ext i j
      have h2 := congrFun (congrFun hS (i, q)) (j, q)
      simpa [mul_apply] using h2.symm
    rw [h1]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨m, L, R, hL, hR⟩ := exists_conjTranspose_mul_self_eq hSp
  -- an orthonormal basis of the space of the blocks
  let E := reshape G * R ⊗ₖ (1 : Matrix r r ℂ)
  have hE : Eᴴ * E = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (reshape G), hS,
      conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hL, Matrix.mul_assoc Lᴴ,
      hR, Matrix.mul_one, ← conjTranspose_mul, hR]
    simp
  have hGE : reshape G = E * L ⊗ₖ (1 : Matrix r r ℂ) := by
    have h1 : reshape G * (1 - R * L) ⊗ₖ (1 : Matrix r r ℂ) = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ (reshape G), hS, ← mul_kronecker_mul, ← hL, Matrix.mul_assoc Lᴴ,
        Matrix.mul_sub, ← Matrix.mul_assoc L, hR, Matrix.one_mul, Matrix.mul_one, sub_self,
        Matrix.mul_zero, zero_kronecker, Matrix.mul_zero]
    have h2 : reshape G * (1 - R * L + R * L) ⊗ₖ (1 : Matrix r r ℂ) = reshape G := by
      rw [sub_add_cancel, one_kronecker_one, Matrix.mul_one]
    rw [add_kronecker, Matrix.mul_add, h1, zero_add] at h2
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, h2]
  -- the blocks as a matrix that intertwines with the second family
  let B : Matrix (Fin m × s) b ℂ := of fun u i => L u.1 (i, u.2)
  have hB : Bᴴ * B = 1 := by
    have hr0 : (Fintype.card r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine smul_right_injective _ hr0 (Eq.trans ?_ hG2)
    ext i i'
    have h1 : ∀ j q, ∑ p, star (G (p, (j, q)) i) * G (p, (j, q)) i' =
        ∑ k, star (L k (i, j)) * L k (i', j) := fun j q => by
      have h2 := congrFun (congrFun hS ((i, j), q)) ((i', j), q)
      rw [← hL] at h2
      simpa [reshape, mul_apply] using h2
    have h2 : ∑ p, ∑ j, ∑ q, star (G (p, (j, q)) i) * G (p, (j, q)) i' =
        ∑ j, ∑ q : r, ∑ k, star (L k (i, j)) * L k (i', j) :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => h1 j q))
    simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.smul_apply, h2]
    rw [Finset.sum_comm, Finset.smul_sum]
    simp [B]
  obtain rfl : m = n := by
    have h1 := card_le_card_of_conjTranspose_mul_self hE
    have h2 := card_le_card_of_conjTranspose_mul_self hB
    rw [Fintype.card_prod, Fintype.card_fin, ht] at h1
    rw [Fintype.card_prod, Fintype.card_fin, hb] at h2
    exact le_antisymm (Nat.le_of_mul_le_mul_right h1 Fintype.card_pos)
      (Nat.le_of_mul_le_mul_right h2 Fintype.card_pos)
  obtain ⟨ω, hω⟩ : ∃ ω : X → Matrix (Fin m) (Fin m) ℂ, ∀ x, ω x = L * A' x * R := ⟨_, fun _ => rfl⟩
  have hτE : ∀ x, τ x * E = E * ω x ⊗ₖ σ x := fun x => by
    have h1 : τ x * E = reshape G * (A' x ⊗ₖ σ x * R ⊗ₖ (1 : Matrix r r ℂ)) := by
      rw [← Matrix.mul_assoc, hG3, Matrix.mul_assoc]
    rw [h1, hGE, Matrix.mul_assoc E, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, hω, Matrix.mul_assoc L]
  clear_value E
  have hA : ∀ x, ω x ∈ unitaryGroup (Fin m) ℂ := fun x => by
    refine mem_unitaryGroup_iff'.2 (eq_of_kronecker_eq (one_mem (unitaryGroup r ℂ)) ?_)
    have h1 : (τ x * E)ᴴ * (τ x * E) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (τ x),
        show (τ x)ᴴ * τ x = 1 from mem_unitaryGroup_iff'.1 (hτ x), Matrix.one_mul, hE]
    rw [hτE, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul,
      conjTranspose_kronecker, ← mul_kronecker_mul,
      show (σ x)ᴴ * σ x = 1 from mem_unitaryGroup_iff'.1 (hu x)] at h1
    exact h1.trans one_kronecker_one.symm
  have hAL : ∀ x, ω x * L = L * A' x := fun x => by
    refine eq_of_kronecker_eq (hu x) ?_
    have h1 := hG3 x
    rw [hGE, ← Matrix.mul_assoc, hτE, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h1
    have h2 := congrArg (Eᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, hE, Matrix.one_mul] using h2
  refine ⟨ω, E, B, hA, hE, hB, hτE, fun x => ?_⟩
  have h1 : ω x ⊗ₖ (1 : Matrix s s ℂ) * B =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ star (σ₀ x) * (B * τ₀ x) := by
    ext ⟨k, j⟩ i
    have h2 := congrFun (congrFun (hAL x) k) (i, j)
    simp only [mul_apply, Fintype.sum_prod_type, A', kroneckerMap_apply, map_apply] at h2
    simp only [B, mul_apply, Fintype.sum_prod_type, one_apply, kroneckerMap_apply, of_apply,
      star_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 := congrArg ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ σ₀ x * ·) h1
  simpa only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    mem_unitaryGroup_iff.1 (hu₀ x), one_kronecker_one] using h2

end TwistedModuli
