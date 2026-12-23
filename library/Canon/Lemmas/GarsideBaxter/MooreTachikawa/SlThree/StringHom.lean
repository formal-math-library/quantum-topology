/-
Odd endomorphisms anticommuting with the endomorphism of a string basis.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.StringSplit
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Maps between strings

An odd endomorphism anticommuting with `X` is a combination of the maps that send one string of a
string basis into another, shifted and with alternating signs.  Such a map between different
strings squares to zero, and one from a string to itself is a commutator of `X` with an even
endomorphism that commutes with `X ^ 2`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.IsStringBasis.basis`: the basis.
* `GarsideBaxter.MooreTachikawa.SlThree.IsStringBasis.stringHom`: the maps between strings.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.IsStringBasis.mem_of_anticomm`: they span.
* `GarsideBaxter.MooreTachikawa.SlThree.IsStringBasis.exists_commutator`: the maps of a string
  to itself.
-/

open Module

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {U : Type*} [AddCommGroup U] [Module ℂ U] {σ X : End ℂ U} {ι : Type} {L : ι → ℕ}
  {u : ι → U}

namespace IsStringBasis

variable (hu : IsStringBasis σ X L u)

/-- Applying `X` to a power of `X`. -/
theorem apply_pow_apply (X : End ℂ U) (z : U) (k : ℕ) : X ((X ^ k) z) = (X ^ (k + 1)) z := by
  rw [pow_succ', End.mul_apply]

/-- The basis of a string basis. -/
noncomputable def basis : Basis (Σ i, Fin (L i)) ℂ U :=
  Basis.mk hu.linearIndependent hu.span_eq_top.ge

/-- The basis vectors. -/
theorem basis_apply (p : Σ i, Fin (L i)) : hu.basis p = (X ^ (p.2 : ℕ)) (u p.1) :=
  Basis.mk_apply _ _ p

include hu in
/-- Powers beyond the length of a string kill its start. -/
theorem pow_apply_eq_zero {i : ι} {k : ℕ} (hk : L i ≤ k) : (X ^ k) (u i) = 0 := by
  rw [← Nat.sub_add_cancel hk, pow_add, End.mul_apply, hu.pow_eq_zero i, map_zero]

/-- The shifted alternating map from the string `i` into the string `j`. -/
noncomputable def stringHom [DecidableEq ι] (i j : ι) (m : ℕ) : End ℂ U :=
  hu.basis.constr ℂ fun p ↦
    if p.1 = i then (-1 : ℂ) ^ (p.2 : ℕ) • (X ^ (m + (p.2 : ℕ))) (u j) else 0

/-- The shifted alternating map on the vectors of the strings. -/
theorem stringHom_apply [DecidableEq ι] {i j : ι} {m : ℕ} (h : L j ≤ m + L i) (l : ι) (k : ℕ) :
    hu.stringHom i j m ((X ^ k) (u l)) =
      if l = i then (-1 : ℂ) ^ k • (X ^ (m + k)) (u j) else 0 := by
  rcases lt_or_ge k (L l) with hk | hk
  · rw [show (X ^ k) (u l) = hu.basis ⟨l, ⟨k, hk⟩⟩ from (hu.basis_apply ⟨l, ⟨k, hk⟩⟩).symm,
      stringHom, Basis.constr_basis]
  · rw [hu.pow_apply_eq_zero hk, map_zero]
    split_ifs with hl
    · rw [hu.pow_apply_eq_zero (by subst hl; omega), smul_zero]
    · rfl

/-- The shifted map anticommutes with `X`. -/
theorem stringHom_anticomm [DecidableEq ι] {i j : ι} {m : ℕ} (h : L j ≤ m + L i) (z : U) :
    hu.stringHom i j m (X z) = -X (hu.stringHom i j m z) := by
  suffices hu.stringHom i j m ∘ₗ X = -(X ∘ₗ hu.stringHom i j m) from LinearMap.congr_fun this z
  refine hu.basis.ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hu.basis_apply, apply_pow_apply,
    hu.stringHom_apply h]
  split_ifs with hl
  · rw [map_smul, apply_pow_apply, ← Nat.add_assoc, pow_succ (-1 : ℂ), mul_neg_one, neg_smul]
  · rw [map_zero, neg_zero]

/-- The shifted map is odd when the parities of the two starts fit. -/
theorem stringHom_odd [DecidableEq ι] (h' : ∀ v, σ (X v) = -X (σ v)) {i j : ι} {m : ℕ}
    (h : L j ≤ m + L i) {εi εj : ℂ} (hi : σ (u i) = εi • u i) (hj : σ (u j) = εj • u j)
    (hε : εj * (-1) ^ m = -εi) (z : U) :
    hu.stringHom i j m (σ z) = -σ (hu.stringHom i j m z) := by
  suffices hu.stringHom i j m ∘ₗ σ = -(σ ∘ₗ hu.stringHom i j m) from LinearMap.congr_fun this z
  refine hu.basis.ext fun ⟨l, k⟩ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, hu.basis_apply]
  rw [apply_pow_of_anticomm h', hu.stringHom_apply h]
  rcases eq_or_ne l i with rfl | hl
  · rw [if_pos rfl, hi, map_smul, map_smul, map_smul, map_smul, hu.stringHom_apply h, if_pos rfl,
      apply_pow_of_anticomm h', hj, map_smul, ← neg_smul]
    simp only [smul_smul]
    congr 1
    rw [pow_add]
    linear_combination (((-1 : ℂ) ^ (k : ℕ)) * ((-1 : ℂ) ^ (k : ℕ))) * hε
  · rw [if_neg hl, map_zero, neg_zero, map_smul]
    rcases hu.eigen l with e | e <;>
      simp [e, hu.stringHom_apply h, hl]

/-- A shifted map between different strings squares to zero. -/
theorem stringHom_mul_self [DecidableEq ι] {i j : ι} {m : ℕ} (h : L j ≤ m + L i) (hij : i ≠ j) :
    hu.stringHom i j m * hu.stringHom i j m = 0 := by
  refine hu.basis.ext fun p ↦ ?_
  rw [End.mul_apply, hu.basis_apply, hu.stringHom_apply h, LinearMap.zero_apply]
  split_ifs
  · rw [map_smul, hu.stringHom_apply h, if_neg hij.symm, smul_zero]
  · rw [map_zero]

/-- A shifted odd map of a string to itself is a commutator of `X` with an even endomorphism
that commutes with `X ^ 2`. -/
theorem exists_commutator [DecidableEq ι] (h' : ∀ v, σ (X v) = -X (σ v)) {i : ι} {m : ℕ} {ε : ℂ}
    (hi : σ (u i) = ε • u i) (hε : ε * (-1) ^ m = -ε) (hε1 : ε * ε = 1) :
    ∃ ξ : End ℂ U, (∀ v, σ (ξ v) = ξ (σ v)) ∧ (∀ v, ξ (X (X v)) = X (X (ξ v))) ∧
      ∀ v, hu.stringHom i i m v = ξ (X v) - X (ξ v) := by
  have hm : Odd m := by
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, mul_one] at hε
      exact absurd (show ε * ε = 0 by linear_combination (ε / 2) * hε) (by rw [hε1]; norm_num)
    · exact ho
  obtain ⟨r, rfl⟩ := hm
  -- `ξ` is a multiple of `σ X ^ (2 r)` on the string
  let ξ : End ℂ U := hu.basis.constr ℂ fun p ↦
    if p.1 = i then (-(2⁻¹ : ℂ) * ((-1) ^ (p.2 : ℕ))) • (X ^ (2 * r + (p.2 : ℕ))) (u i) else 0
  have hξ : ∀ l k, ξ ((X ^ k) (u l)) =
      if l = i then (-(2⁻¹ : ℂ) * ((-1) ^ k)) • (X ^ (2 * r + k)) (u i) else 0 := fun l k ↦ by
    rcases lt_or_ge k (L l) with hk | hk
    · rw [show (X ^ k) (u l) = hu.basis ⟨l, ⟨k, hk⟩⟩ from (hu.basis_apply ⟨l, ⟨k, hk⟩⟩).symm,
        Basis.constr_basis]
    · rw [hu.pow_apply_eq_zero hk, map_zero]
      split_ifs with hl
      · rw [hu.pow_apply_eq_zero (by subst hl; omega), smul_zero]
      · rfl
  refine ⟨ξ, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · suffices σ ∘ₗ ξ = ξ ∘ₗ σ from LinearMap.congr_fun this v
    refine hu.basis.ext fun ⟨l, k⟩ ↦ ?_
    simp only [LinearMap.comp_apply, hu.basis_apply]
    rw [apply_pow_of_anticomm h', hξ]
    rcases eq_or_ne l i with rfl | hl
    · rw [if_pos rfl, hi, map_smul σ, apply_pow_of_anticomm h', hi]
      simp only [map_smul, hξ, if_pos, smul_smul]
      congr 1
      rw [pow_add, pow_mul, neg_one_sq, one_pow]
      ring
    · rw [if_neg hl, map_zero, map_smul]
      rcases hu.eigen l with e | e <;> simp [e, hξ, hl]
  · suffices ξ ∘ₗ X ∘ₗ X = X ∘ₗ X ∘ₗ ξ from LinearMap.congr_fun this v
    refine hu.basis.ext fun ⟨l, k⟩ ↦ ?_
    simp only [LinearMap.comp_apply, hu.basis_apply, apply_pow_apply, hξ]
    split_ifs with hl
    · rw [map_smul, map_smul, apply_pow_apply, apply_pow_apply, ← Nat.add_assoc,
        ← Nat.add_assoc, pow_succ (-1 : ℂ), pow_succ (-1 : ℂ)]
      congr 1
      ring
    · rw [map_zero, map_zero]
  · suffices hu.stringHom i i (2 * r + 1) = ξ ∘ₗ X - X ∘ₗ ξ from LinearMap.congr_fun this v
    refine hu.basis.ext fun ⟨l, k⟩ ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hu.basis_apply, apply_pow_apply, hξ,
      hu.stringHom_apply (show L i ≤ 2 * r + 1 + L i by omega)]
    split_ifs with hl
    · rw [map_smul, apply_pow_apply, show 2 * r + (↑k + 1) = 2 * r + 1 + ↑k by omega,
        show 2 * r + ↑k + 1 = 2 * r + 1 + ↑k by omega, ← sub_smul, pow_succ (-1 : ℂ)]
      congr 1
      ring
    · rw [map_zero, sub_self]

/-- An odd endomorphism anticommuting with `X` is a combination of shifted odd maps. -/
theorem mem_of_anticomm [Finite ι] [DecidableEq ι] (h' : ∀ v, σ (X v) = -X (σ v))
    {a : End ℂ U} (haσ : ∀ v, a (σ v) = -σ (a v)) (haX : ∀ v, a (X v) = -X (a v))
    {ε : ι → ℂ} (hε : ∀ i, σ (u i) = ε i • u i) :
    a ∈ Submodule.span ℂ {b | ∃ i j m, L j ≤ m + L i ∧ m < L j ∧ ε j * (-1) ^ m = -ε i ∧
      b = hu.stringHom i j m} := by
  have := Fintype.ofFinite ι
  let c : ι → (Σ j, Fin (L j)) → ℂ := fun i q ↦ hu.basis.repr (a (u i)) q
  have hau : ∀ i, a (u i) = ∑ q, c i q • (X ^ (q.2 : ℕ)) (u q.1) := fun i ↦ by
    conv_lhs => rw [← hu.basis.sum_repr (a (u i))]
    simp only [hu.basis_apply]
    rfl
  have hcomm : ∀ k z, a ((X ^ k) z) = (-1 : ℂ) ^ k • (X ^ k) (a z) := fun k z ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' X, End.mul_apply, haX, ih, map_smul, End.mul_apply, pow_succ',
        mul_smul, neg_one_smul]
  -- coefficients vanish unless the lengths and parities fit
  have hindep := Fintype.linearIndependent_iff.1 hu.linearIndependent
  have hlen : ∀ i q, L q.1 ≤ (q.2 : ℕ) + L i ∨ c i q = 0 := fun i q ↦ by
    by_contra hc
    push Not at hc
    have h0 : (X ^ L i) (a (u i)) = 0 := by
      have := hcomm (L i) (u i)
      rw [hu.pow_eq_zero i, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by norm_num))
    rw [hau, map_sum] at h0
    let d : (Σ j, Fin (L j)) → ℂ := fun p ↦
      if hp : L i ≤ (p.2 : ℕ) then c i ⟨p.1, ⟨(p.2 : ℕ) - L i, by omega⟩⟩ else 0
    have hd : ∑ p, d p • (X ^ (p.2 : ℕ)) (u p.1) =
        ∑ q : Σ j, Fin (L j), (X ^ L i) (c i q • (X ^ (q.2 : ℕ)) (u q.1)) := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine (Finset.sum_bij_ne_zero (fun p _ _ ↦ (⟨(p : ℕ) - L i, by omega⟩ : Fin (L j)))
        (fun _ _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_)
      · intro p _ hp q _ hq hpq
        have hp' : L i ≤ (p : ℕ) := by by_contra hlt; exact hp (by simp [d, hlt])
        have hq' : L i ≤ (q : ℕ) := by by_contra hlt; exact hq (by simp [d, hlt])
        have := congrArg Fin.val hpq
        exact Fin.ext (by simp only at this; omega)
      · intro q _ hq
        have hqlt : L i + (q : ℕ) < L j := by
          by_contra hge
          apply hq
          rw [map_smul, ← End.mul_apply, ← pow_add, hu.pow_apply_eq_zero (Nat.le_of_not_lt hge),
            smul_zero]
        refine ⟨⟨L i + q, hqlt⟩, Finset.mem_univ _, ?_, by simp⟩
        rw [map_smul, ← End.mul_apply, ← pow_add] at hq
        simpa [d] using hq
      · intro p _ hp
        have hp' : L i ≤ (p : ℕ) := by by_contra hlt; exact hp (by simp [d, hlt])
        simp only [d, dif_pos hp', map_smul]
        rw [← End.mul_apply, ← pow_add, Nat.add_sub_cancel' hp']
    have hz := hindep d (hd.trans h0) ⟨q.1, ⟨L i + q.2, by omega⟩⟩
    exact hc.2 (by simpa [d] using hz)
  have hpar : ∀ i q, ε q.1 * (-1) ^ (q.2 : ℕ) = -ε i ∨ c i q = 0 := fun i q ↦ by
    have h1 := haσ (u i)
    rw [hε, map_smul, hau, map_sum, Finset.smul_sum, ← sub_eq_zero, sub_neg_eq_add,
      ← Finset.sum_add_distrib] at h1
    have h2 := hindep (fun p ↦ c i p * (ε i + ε p.1 * (-1) ^ (p.2 : ℕ))) ((Finset.sum_congr rfl
      fun p _ ↦ by
        rw [map_smul, apply_pow_of_anticomm h', hε, map_smul]
        module).trans h1) q
    exact (mul_eq_zero.1 h2).symm.imp (fun e ↦ by linear_combination e) id
  have key : a = ∑ i, ∑ q, c i q • hu.stringHom i q.1 (q.2 : ℕ) := by
    refine hu.basis.ext fun p ↦ ?_
    rw [hu.basis_apply, hcomm, hau, map_sum, Finset.smul_sum, LinearMap.sum_apply,
      Finset.sum_eq_single p.1 (fun i _ hi ↦ ?_) (fun e ↦ absurd (Finset.mem_univ _) e),
      LinearMap.sum_apply]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rcases hlen p.1 q with hq | hq
      · rw [LinearMap.smul_apply, hu.stringHom_apply hq, if_pos rfl, map_smul, ← End.mul_apply,
          ← pow_add, smul_comm, Nat.add_comm]
      · rw [hq, zero_smul, zero_smul, map_zero, smul_zero, LinearMap.zero_apply]
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases hlen i q with hq | hq
      · rw [LinearMap.smul_apply, hu.stringHom_apply hq, if_neg hi.symm, smul_zero]
      · rw [hq, zero_smul, LinearMap.zero_apply]
  rw [key]
  refine sum_mem fun i _ ↦ sum_mem fun q _ ↦ ?_
  rcases hlen i q with h₁ | h₁
  · rcases hpar i q with h₂ | h₂
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, q.1, q.2, h₁, q.2.2, h₂, rfl⟩)
    · simp [h₂]
  · simp [h₁]

include hu in
/-- An eigenvector relation along a string. -/
theorem sigma_pow_apply (h' : ∀ v, σ (X v) = -X (σ v)) (i : ι) (k : ℕ) :
    σ ((X ^ k) (u i)) = (X ^ k) (u i) ∨ σ ((X ^ k) (u i)) = -(X ^ k) (u i) := by
  rw [apply_pow_of_anticomm h']
  rcases hu.eigen i with e | e <;> rcases Nat.even_or_odd k with hk | hk <;>
    simp [e, hk.neg_one_pow]

/-- The coordinate at a later place of a string after applying `X`. -/
theorem repr_apply_succ (z : U) {i : ι} (k : ℕ) (hk : k + 1 < L i) :
    hu.basis.repr (X z) ⟨i, ⟨k + 1, hk⟩⟩ = hu.basis.repr z ⟨i, ⟨k, by omega⟩⟩ := by
  suffices hu.basis.coord ⟨i, ⟨k + 1, hk⟩⟩ ∘ₗ X = hu.basis.coord ⟨i, ⟨k, by omega⟩⟩ from
    LinearMap.congr_fun this z
  classical
  refine hu.basis.ext fun ⟨l, r⟩ ↦ ?_
  rw [LinearMap.comp_apply, hu.basis_apply, apply_pow_apply, ← hu.basis_apply ⟨l, r⟩]
  rcases lt_or_ge ((r : ℕ) + 1) (L l) with hr | hr
  · rw [show (X ^ ((r : ℕ) + 1)) (u l) = hu.basis ⟨l, ⟨r + 1, hr⟩⟩ from
      (hu.basis_apply ⟨l, ⟨r + 1, hr⟩⟩).symm, Basis.coord_apply, Basis.coord_apply,
      Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ⟨fun e ↦ ?_, fun e ↦ ?_⟩ rfl rfl <;>
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e <;>
      simp only [heq_eq_eq, Fin.ext_iff] at e <;>
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using e)))
  · rw [hu.pow_apply_eq_zero hr, map_zero, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne]
    rintro e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    simp only [heq_eq_eq, Fin.ext_iff] at e
    omega

/-- The coordinate at the start of a string after applying `X`. -/
theorem repr_apply_zero (z : U) {i : ι} (hi : 0 < L i) :
    hu.basis.repr (X z) ⟨i, ⟨0, hi⟩⟩ = 0 := by
  suffices hu.basis.coord ⟨i, ⟨0, hi⟩⟩ ∘ₗ X = 0 from LinearMap.congr_fun this z
  classical
  refine hu.basis.ext fun ⟨l, r⟩ ↦ ?_
  rw [LinearMap.comp_apply, hu.basis_apply, apply_pow_apply, LinearMap.zero_apply]
  rcases lt_or_ge ((r : ℕ) + 1) (L l) with hr | hr
  · rw [show (X ^ ((r : ℕ) + 1)) (u l) = hu.basis ⟨l, ⟨r + 1, hr⟩⟩ from
      (hu.basis_apply ⟨l, ⟨r + 1, hr⟩⟩).symm, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne]
    rintro e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    simp only [heq_eq_eq, Fin.ext_iff] at e
    omega
  · rw [hu.pow_apply_eq_zero hr, map_zero]

include hu in
/-- The kernel of `X` is spanned by the ends of the strings. -/
theorem mem_span_ends {z : U} (hz : X z = 0) :
    z ∈ Submodule.span ℂ {w | ∃ i, 0 < L i ∧ w = (X ^ (L i - 1)) (u i)} := by
  rw [← hu.basis.linearCombination_repr z, Finsupp.linearCombination_apply]
  refine sum_mem fun ⟨i, k⟩ _ ↦ ?_
  by_cases hk : (k : ℕ) + 1 < L i
  · simp [← hu.repr_apply_succ z (i := i) k hk, hz]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by omega, by
      rw [hu.basis_apply, show L i - 1 = k by omega]⟩)

end IsStringBasis

end GarsideBaxter.MooreTachikawa.SlThree
