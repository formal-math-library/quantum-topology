/-
The parity of the Cartan matrix and the image at `q = 1` of a quantum symmetric pair.
-/
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Image
import Canon.Lemmas.FurtherTheorems.SymmetricPair.Enveloping
import Canon.Lemmas.QuantumGroup.SerreTwo
import Canon.Lemmas.QuantumGroup.SymmetricPair.AntiFixed
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreValue

/-!
# The parity condition on the parameters `s` of a quantum symmetric pair

Let `i` and `j` be nodes that `τ` fixes and that are orthogonal to `X`, with `a i j = -1`. If
`s_i = 0` and `s_j ≠ 0`, then the quantum Serre expression of `B_i`, `B_i`, `B_j` is a combination
of `B_j` and `K_i⁻² K_j⁻¹`, so `K_i⁻² K_j⁻¹` lies in `B`. At `q = 1` the element
`(K_i⁻² K_j⁻¹ - 1) / (q - 1)` becomes `-(2 d_i h_i + d_j h_j)`, which the involution negates.

## Main results

* `FurtherTheorems.SymmetricPair.K_mem_wordSubalgebra`: `K_i⁻² K_j⁻¹` lies in `B`.
* `FurtherTheorems.SymmetricPair.not_image_subset`: the image of `B` at `q = 1` is not in `U(𝔨)`.
-/

namespace FurtherTheorems.SymmetricPair

section Relation

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {p : k}

/-- The quantum Serre expression of `b`, `b`, `x` for `b = F + c e` and `x = F₂ + e₂ + s t`, where
`F`, `F₂` and `e`, `e₂` satisfy the quantum Serre relation with `[2] = p + p⁻¹`. -/
theorem serre_add (hp : p ≠ 0) (hp' : p ^ 2 - 1 ≠ 0) {F e F₂ e₂ t h : A} (c s : k)
    (hS : F * (F * F₂) = (p + p⁻¹) • (F * (F₂ * F)) - F₂ * (F * F))
    (hS' : e * (e * e₂) = (p + p⁻¹) • (e * (e₂ * e)) - e₂ * (e * e))
    (h1 : e * F = p ^ 2 • (F * e) + (p ^ 3 / (p ^ 2 - 1)) • (1 - h))
    (h2 : e * F₂ = p⁻¹ • (F₂ * e)) (h3 : e₂ * F = p⁻¹ • (F * e₂))
    (h4 : h * F₂ = (p ^ 2)⁻¹ • (F₂ * h)) (h5 : h * e₂ = p ^ 2 • (e₂ * h))
    (h6 : t * F = p⁻¹ • (F * t)) (h7 : t * e = p • (e * t)) (h8 : t * h = h * t) :
    (F + c • e) * ((F + c • e) * (F₂ + e₂ + s • t)) -
        (p + p⁻¹) • ((F + c • e) * ((F₂ + e₂ + s • t) * (F + c • e))) +
      (F₂ + e₂ + s • t) * ((F + c • e) * (F + c • e)) - (c * p) • (F₂ + e₂ + s • t) =
        -(c * p * s) • (h * t) := by
  have h1' (z : A) : e * (F * z) = p ^ 2 • (F * (e * z)) + (p ^ 3 / (p ^ 2 - 1)) • (z - h * z) := by
    rw [← mul_assoc, h1, add_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, one_mul, mul_assoc]
  have h2' (z : A) : e * (F₂ * z) = p⁻¹ • (F₂ * (e * z)) := by
    rw [← mul_assoc, h2, smul_mul_assoc, mul_assoc]
  have h3' (z : A) : e₂ * (F * z) = p⁻¹ • (F * (e₂ * z)) := by
    rw [← mul_assoc, h3, smul_mul_assoc, mul_assoc]
  have h6' (z : A) : t * (F * z) = p⁻¹ • (F * (t * z)) := by
    rw [← mul_assoc, h6, smul_mul_assoc, mul_assoc]
  have h7' (z : A) : t * (e * z) = p • (e * (t * z)) := by
    rw [← mul_assoc, h7, smul_mul_assoc, mul_assoc]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h1', h2', h3', h6',
    h7', h1, h2, h3, h4, h5, h6, h7, h8, hS, hS', mul_one, smul_add, smul_sub, mul_sub]
  match_scalars <;> field_simp <;> ring

/-- A subalgebra that contains `F + c E K⁻¹` and `F₂ + c₂ E₂ t + s t`, with `c`, `s ≠ 0` and `t` in
the place of `K₂⁻¹`, contains `K⁻² t`. -/
theorem mul_mul_mem {B : Subalgebra k A} {c c₂ s : k} (hp : p ≠ 0) (hp' : p ^ 2 - 1 ≠ 0)
    (hc : c ≠ 0) (hs : s ≠ 0) {E F E₂ F₂ K K' t : A} (hK : K * K' = 1)
    (hF : F ^ 2 * F₂ - (p + p⁻¹) • (F * F₂ * F) + F₂ * F ^ 2 = 0)
    (hE : E ^ 2 * E₂ - (p + p⁻¹) • (E * E₂ * E) + E₂ * E ^ 2 = 0)
    (hEF : E * F - F * E = (p - p⁻¹)⁻¹ • (K - K'))
    (hEF₂ : E * F₂ = F₂ * E) (hE₂F : E₂ * F = F * E₂)
    (hK'E : K' * E = (p ^ 2)⁻¹ • (E * K')) (hK'F : K' * F = p ^ 2 • (F * K'))
    (hK'E₂ : K' * E₂ = p • (E₂ * K')) (hK'F₂ : K' * F₂ = p⁻¹ • (F₂ * K'))
    (htE : t * E = p • (E * t)) (htF : t * F = p⁻¹ • (F * t)) (htK : t * K' = K' * t)
    (hb : F + c • (E * K') ∈ B) (hx : F₂ + c₂ • (E₂ * t) + s • t ∈ B) : K' * K' * t ∈ B := by
  have e1 (z : A) : K' * (E * z) = (p ^ 2)⁻¹ • (E * (K' * z)) := by
    rw [← mul_assoc, hK'E, smul_mul_assoc, mul_assoc]
  have e2 (z : A) : K' * (E₂ * z) = p • (E₂ * (K' * z)) := by
    rw [← mul_assoc, hK'E₂, smul_mul_assoc, mul_assoc]
  have e3 (z : A) : t * (E * z) = p • (E * (t * z)) := by
    rw [← mul_assoc, htE, smul_mul_assoc, mul_assoc]
  have e4 (z : A) : t * (K' * z) = K' * (t * z) := by rw [← mul_assoc, htK, mul_assoc]
  have h := serre_add (F := F) (e := E * K') (F₂ := F₂) (e₂ := c₂ • (E₂ * t)) (t := t)
    (h := K' * K') hp hp' c s ?_ ?_ ?_ ?_ ?_ ?_ ?_ htF ?_ ?_
  · have h' := sub_mem (add_mem (sub_mem (mul_mem hb (mul_mem hb hx))
      (B.smul_mem (mul_mem hb (mul_mem hx hb)) (p + p⁻¹))) (mul_mem hx (mul_mem hb hb)))
      (B.smul_mem hx (c * p))
    rw [h] at h'
    exact ((Subalgebra.toSubmodule B).smul_mem_iff
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hc hp) hs))).1 h'
  · simp only [pow_two, mul_assoc] at hF
    linear_combination (norm := module) hF
  · have h := congrArg (· * (K' * (K' * t))) hE
    simp only [pow_two, sub_mul, add_mul, smul_mul_assoc, mul_assoc, zero_mul] at h
    simp only [mul_assoc, e1, e2, e3, e4, htK, mul_smul_comm, smul_mul_assoc]
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) c₂ • h
  · have h := congrArg (· * K') hEF
    simp only [sub_mul, smul_mul_assoc, hK, mul_assoc] at h
    rw [mul_assoc, hK'F, mul_smul_comm]
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) p ^ 2 • h
  · rw [mul_assoc, hK'F₂, mul_smul_comm, ← mul_assoc, hEF₂, mul_assoc]
  · rw [smul_mul_assoc, mul_assoc, htF, mul_smul_comm, ← mul_assoc, hE₂F, mul_assoc, smul_comm,
      mul_smul_comm]
  · rw [mul_assoc, hK'F₂, mul_smul_comm, ← mul_assoc, hK'F₂, smul_mul_assoc, smul_smul, mul_assoc,
      ← mul_inv, pow_two]
  · simp only [mul_assoc, e2, e4, htK, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]
    match_scalars
    ring
  · simp only [mul_assoc, e3, htK]
  · simp only [mul_assoc, e4, htK]

end Relation

section Coideal

open QuantumGroup Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- Let `i` and `j` be fixed by `τ` and orthogonal to `X`, with `a i j = -1`. If `s_i = 0` and
`s_j ≠ 0`, then the subalgebra `B` contains `K_i⁻² K_j⁻¹`. -/
theorem K_mem_wordSubalgebra (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {X : Set I}
    {τ : Equiv.Perm I} {w : List I} {c s : {i // i ∉ X} → k} {i j : {i // i ∉ X}}
    (hi : τ i = i ∧ ∀ l ∈ w, C.cartan l i = 0) (hj : τ j = j ∧ ∀ l ∈ w, C.cartan l j = 0)
    (hij : C.cartan i j = -1) (hc : c i ≠ 0) (hsi : s i = 0) (hsj : s j ≠ 0) :
    Uq.K k q (RootDatum.rootLattice C) (single (i : I) (-2) + single (j : I) (-1)) ∈
      Uq.wordSubalgebra k q C X τ w c s := by
  have hne : (i : I) ≠ j := fun h => by
    rw [h, C.cartan_diag] at hij
    exact absurd hij (by decide)
  have sE := Uq.qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) hne
  have sF := Uq.qSerre_F (k := k) (q := q) (R := RootDatum.rootLattice C) hne
  rw [CartanDatum.serreExp, hij, show (1 - (-1 : ℤ)).toNat = 2 from rfl, qSerre_exp_two] at sE sF
  have hB (i : {i // i ∉ X}) (hi : τ i = i ∧ ∀ l ∈ w, C.cartan l i = 0) :
      Uq.F k q (RootDatum.rootLattice C) i + c i • (Uq.E k q (RootDatum.rootLattice C) i *
        Uq.K k q (RootDatum.rootLattice C) (-single (i : I) 1)) +
      s i • Uq.K k q (RootDatum.rootLattice C) (-single (i : I) 1) ∈
        Uq.wordSubalgebra k q C X τ w c s :=
    Algebra.subset_adjoin (Or.inr ⟨i, by
      rw [hi.1, Uq.braidImageE_eq_E_of_orthogonal hC hq hi.2, single_neg]⟩)
  have hji : (q ^ C.d j) ^ C.cartan j i = (q ^ C.d i)⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul, C.symm j i, hij, mul_neg_one, zpow_neg, zpow_natCast]
  have h := mul_mul_mem (p := ((q ^ C.d i : kˣ) : k)) (Units.ne_zero _) ?_ hc hsj
    (Uq.K_mul_K_neg (k := k) (q := q) (R := RootDatum.rootLattice C) (single (i : I) 1))
    (by simpa using sF) (by simpa using sE)
    (by simpa using Uq.E_mul_F_sub (q := q) (R := RootDatum.rootLattice C) (i : I))
    (Uq.E_mul_F_comm hne) (Uq.E_mul_F_comm hne.symm)
    (by simpa [C.cartan_diag] using Uq.K_single_mul_E (q := q) (C := C) i i (-1))
    (by simpa [C.cartan_diag] using Uq.K_single_mul_F (q := q) (C := C) i i (-1))
    (by simpa [hij] using Uq.K_single_mul_E (q := q) (C := C) i j (-1))
    (by simpa [hij] using Uq.K_single_mul_F (q := q) (C := C) i j (-1))
    (by simpa [hji] using Uq.K_single_mul_E (q := q) (C := C) j i (-1))
    (by simpa [hji] using Uq.K_single_mul_F (q := q) (C := C) j i (-1))
    (Uq.K_comm _ _) (by simpa [hsi] using hB i hi) (hB j hj)
  · rw [Uq.K_mul_K, Uq.K_mul_K] at h
    convert h using 2
    rw [← single_neg, ← single_neg, ← single_add]
    rfl
  · rw [sub_ne_zero, ← Units.val_pow_eq_pow_val, ← pow_mul]
    exact Units.val_eq_one.not.2 (hq _ (mul_ne_zero (C.d_pos i).ne' two_ne_zero))

end Coideal

section Classical

open QuantumGroup CartanDatum FurtherTheory.ClassicalLimit Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- If `a i j` is odd and `a j i` is even, then `a i j = -1`. -/
theorem cartan_eq_neg_one (hC : C.IsFiniteType) {i j : I} (h : i ≠ j) (hij : ¬Even (C.cartan i j))
    (hji : Even (C.cartan j i)) : C.cartan i j = -1 := by
  obtain ⟨m, hm⟩ := Int.not_even_iff_odd.1 hij
  obtain ⟨n, hn⟩ := hji
  have h0 : C.cartan j i ≠ 0 := fun h0 => hij (by simp [C.cartan_eq_zero_symm h0])
  have h1 := C.cartan_nonpos i j h
  have h2 := C.cartan_nonpos j i h.symm
  have h3 := hC.cartan_mul_cartan_lt_four h
  have h4 : C.cartan j i ≤ -2 := by omega
  by_contra h5
  have h6 : C.cartan i j ≤ -3 := by omega
  nlinarith

/-- For such `i` and `j` the image of `B` at `q = 1` does not lie in `U(𝔨)`. -/
theorem not_image_subset (hC : C.IsFiniteType) {X : Set I} {τ : Equiv.Perm I} {w : List I}
    (hw : ∀ l ∈ w, l ∈ X) {c s : {i // i ∉ X} → RatFunc ℂ} {i j : {i // i ∉ X}}
    (hi : τ i = i ∧ ∀ l ∈ X, C.cartan i l = 0) (hj : τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    (hij : C.cartan i j = -1) (hc : c i ≠ 0) (hsi : s i = 0) (hsj : s j ≠ 0) {σ : I → ℂ}
    {sp : Uq.classicalForm C →+* C.Enveloping}
    {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    (hsp : Uq.IsQuotientSpecialisation C sp) (hθ : IsWordInvolution C X τ w σ sp θ) :
    ¬ sp '' {x | (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) ∈ Uq.wordSubalgebra (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ w c s} ⊆
      (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
        z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)} : Set C.Enveloping) := by
  intro h
  have hi' : ∀ l ∈ w, C.cartan l i = 0 := fun l hl => C.cartan_eq_zero_symm (hi.2 l (hw l hl))
  have hj' : ∀ l ∈ w, C.cartan l j = 0 := fun l hl => C.cartan_eq_zero_symm (hj.2 l (hw l hl))
  have hne : (i : I) ≠ j := fun h => by
    rw [h, C.cartan_diag] at hij
    exact absurd hij (by decide)
  have hs (i : {i // i ∉ X}) (hi : τ i = i) (hi' : ∀ l ∈ w, C.cartan l i = 0) (n : ℤ) :
      C.wordProd w (mapDomain τ (single (i : I) n)) = single (i : I) n := by
    rw [mapDomain_single, hi, ← mul_one n, ← smul_eq_mul, ← smul_single, map_zsmul,
      wordProd_single_of_orthogonal _ hi']
  have hK := K_mem_wordSubalgebra hC (q := Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
    (fun n hn h => X_pow_sub_one_ne_zero hn (sub_eq_zero.2 (by simpa using congrArg Units.val h)))
    ⟨hi.1, hi'⟩ ⟨hj.1, hj'⟩ hij hc hsi hsj
  obtain ⟨β, hβ⟩ : ∃ β : I →₀ ℤ, β = single (i : I) (-2) + single (j : I) (-1) := ⟨_, rfl⟩
  have hθβ : C.thetaWord τ w β = -β := by
    simp only [hβ, thetaWord, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      mapDomain.addMonoidHom_apply, map_add, hs i hi.1 hi', hs j hj.1 hj', neg_add]
  rw [← hβ] at hK
  have hmem := h ⟨⟨_, Uq.smul_K_sub_one_mem_classicalForm β⟩, Subalgebra.smul_mem _
    (sub_mem hK (one_mem _)) _, rfl⟩
  rw [hsp.apply_smul_K_sub_one, ← Uq.ι_cartanVec] at hmem
  have e := ι_apply_eq_of_mem_adjoin θ hmem
  rw [Uq.map_cartanVec hθ, hθβ, Uq.ι_cartanVec, Uq.ι_cartanVec] at e
  have h0 := congrFun ((linearIndependent_h hC).fintypeLinearCombination_injective e) (j : I)
  exact (C.d_pos j).ne' (by simpa [hβ, hne, self_eq_neg] using h0)

end Classical

end FurtherTheorems.SymmetricPair
