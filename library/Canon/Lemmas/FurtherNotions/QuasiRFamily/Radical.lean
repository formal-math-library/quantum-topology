/-
The radical of Lusztig's form and the positive part of a quantum group, for every Cartan datum.
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Restrict
import Canon.Lemmas.QuantumGroup.PBW.Positive
import Canon.Lemmas.QuantumGroup.PBW.TriangularBasis
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Canonical

/-!
# The positive part of a quantum group of arbitrary type

By the quantum Gabber–Kac theorem the positive part of `U_q(𝔤)` is the space of words modulo the
radical of Lusztig's form, for every Cartan datum and `q` not a root of unity.  So the radical
acts by zero, and an element of positive degree that commutes with all `F_j` is zero.

* `FurtherNotions.QuasiRFamily.eq_zero_of_mem_wordSpan_E`: such an element is zero.
* `FurtherNotions.QuasiRFamily.eq_of_comul_F_mul`: an element of `U ⊗ U⁺` of positive height is
  determined by the relation of the quasi-R-matrix with the `F_i` and the components of lower degree.
* `FurtherNotions.QuasiRFamily.eq_smul_tmul_of_comul_F_mul`: in the degree `α_i` this is
  `-(q_i - q_i⁻¹) • F_i ⊗ E_i`.
-/

open scoped TensorProduct

namespace FurtherNotions.QuasiRFamily

open QuantumGroup QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- The value at the `E_i` of a combination of words vanishes exactly on the radical of the form,
for every Cartan datum and `q` not a root of unity. -/
theorem eval_E_eq_zero_iff_mem_radical (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : List I →₀ k) :
    Words.eval (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C :=
  eval_E_eq_zero_iff hq (fun _ hx => (Words.eval_E_eq_zero_iff q (RootDatum.rootLattice C) _).2
    (Words.radical_le_serreSub q (RootDatum.rootLattice C) hq hx)) x

omit [DecidableEq I] in
/-- By the triangular decomposition, `K_μ u = K_ν v` for `u`, `v` in the positive part and
`μ ≠ ν` only for `u = 0`. -/
theorem eq_zero_of_K_mul_eq {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} {μ ν : Λ}
    (hμν : μ ≠ ν) {u v : Uq k q R} (hu : u ∈ posSub q R) (hv : v ∈ posSub q R)
    (h : K k q R μ * u = K k q R ν * v) : u = 0 := by
  classical
  have hmem : ∀ w ∈ posSub q R, w ∈ Algebra.adjoin k (Set.range (E k q R)) := by
    rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single w c =>
      rw [Words.eval_single]
      exact Subalgebra.smul_mem _ (list_prod_mem fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact Algebra.subset_adjoin ⟨i, rfl⟩) c
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  obtain ⟨b, hb⟩ := exists_basis_adjoin_K k q R
  have h1 : φ ((1 ⊗ₜ[k] b μ) ⊗ₜ[k] ⟨u, hmem u hu⟩) = φ ((1 ⊗ₜ[k] b ν) ⊗ₜ[k] ⟨v, hmem v hv⟩) := by
    rw [hφ, hφ, hb, hb]
    simpa using h
  let N := Algebra.adjoin k (Set.range (F k q R))
  let P := Algebra.adjoin k (Set.range (E k q R))
  let f : (N ⊗[k] Algebra.adjoin k (Set.range (K k q R))) ⊗[k] P →ₗ[k] P :=
    TensorProduct.lift (LinearMap.toSpanSingleton k (P →ₗ[k] P) LinearMap.id ∘ₗ
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ ((counit k q R).comp N.val).toLinearMap
        (b.coord μ)))
  have h2 : (⟨u, hmem u hu⟩ : P) = 0 := by
    simpa [f, hμν, hμν.symm] using congrArg f (φ.injective h1)
  exact congrArg Subtype.val h2

/-- An element of the span of the words of a positive length in the `E_i` that commutes with all
`F_j` is zero, for every Cartan datum and `q` not a root of unity. -/
theorem eq_zero_of_mem_wordSpan_E (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {n : ℕ} (hn : n ≠ 0)
    {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n)
    (h : ∀ j, F k q (RootDatum.rootLattice C) j * u = u * F k q (RootDatum.rootLattice C) j) :
    u = 0 := by
  obtain ⟨x, hx, rfl⟩ := Words.exists_eval_eq_of_mem_wordSpan hu
  have hker := eval_E_eq_zero_iff_mem_radical (C := C) hq
  have hmem : Words.eval (E k q (RootDatum.rootLattice C)) x ∈ posSub q (RootDatum.rootLattice C) :=
    LinearMap.mem_range_self _ x
  -- the skew derivatives of `x` lie in the radical
  have hder : ∀ j, Words.derR q C j x ∈ Words.radical q C := by
    intro j
    have h1 := mul_F_sub hq hker j hmem
    rw [h j, sub_self] at h1
    have h2 := (smul_eq_zero.1 h1.symm).resolve_left (Words.cst_ne_zero hq j)
    rw [sub_eq_zero, mul_K_eq_K_mul_conjK] at h2
    have hne : (RootDatum.rootLattice C).root j ≠ -(RootDatum.rootLattice C).root j := by
      intro h0
      have h1 := DFunLike.congr_fun h0 j
      simp at h1
    have h3 := eq_zero_of_K_mul_eq hne (conjK_mem_posSub _ (derRU_mem_posSub j _))
      (derLU_mem_posSub j _) h2
    have h4 := congrArg (conjK q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j)) h3
    rw [conjK_conjK_neg, map_zero, derRU_eval hq hker] at h4
    exact (hker _).1 h4
  refine (hker x).2 ((Words.mem_radical q C).2 fun y => ?_)
  rw [Words.form_symm]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', add_zero]
  | single w c =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨w', i, rfl⟩
    · have h0 : x [] = 0 := by
        by_contra h0
        exact hn (hx [] (Finsupp.mem_support_iff.2 h0)).symm
      rw [Words.form_nil, h0, mul_zero]
    · rw [← Words.snocR_single, Words.form_snocR, Words.form_symm,
        (Words.mem_radical q C).1 (hder i), mul_zero]

/-- The radical of the form vanishes at the `E_i`, for every Cartan datum and `q` not a root of
unity. -/
theorem evalRev_E_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : List I →₀ k}
    (hy : y ∈ Words.radical q C) : Words.evalRev (E k q (RootDatum.rootLattice C)) y = 0 := by
  rw [Words.evalRev_eq_eval_rev, eval_E_eq_zero_iff_mem_radical hq]
  exact Words.rev_mem_radical q C hy

/-- The radical of the form vanishes at the `F_i`, for every Cartan datum and `q` not a root of
unity. -/
theorem evalRev_F_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {y : List I →₀ k}
    (hy : y ∈ Words.radical q C) : Words.evalRev (F k q (RootDatum.rootLattice C)) y = 0 := by
  have h := congrArg (chevalleyHom k q (RootDatum.rootLattice C)) (evalRev_E_eq_zero hq hy)
  rw [map_zero, Words.map_evalRev] at h
  simpa only [chevalleyHom_E] using h


/-- An element `t` of `U ⊗ U⁺` of a positive height is determined by the relation
`(1 ⊗ F_i) t + (F_i ⊗ K_i⁻¹) t_i = t (1 ⊗ F_i) + t_i (F_i ⊗ K_i)` with the `F_i`, for given `t_i`. -/
theorem eq_of_comul_F_mul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {n : ℕ} (hn : n ≠ 0)
    {s : I → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    {t t' : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (ht : t ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n))
    (ht' : t' ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n))
    (h : ∀ i, (1 ⊗ₜ[k] F k q _ i) * t +
          (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) * s i =
        t * (1 ⊗ₜ[k] F k q _ i) + s i * (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i)))
    (h' : ∀ i, (1 ⊗ₜ[k] F k q _ i) * t' +
          (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root i)) * s i =
        t' * (1 ⊗ₜ[k] F k q _ i) +
          s i * (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root i))) : t = t' := by
  refine sub_eq_zero.1 (Words.eq_zero_of_mem_tensorSpan_of_commute
    (fun u hu hc => eq_zero_of_mem_wordSpan_E hq hn hu hc) (Submodule.sub_mem _ ht ht') fun i => ?_)
  rw [mul_sub, sub_mul, eq_sub_of_add_eq (h i), eq_sub_of_add_eq (h' i)]
  abel

/-- The element `-(q_i - q_i⁻¹) • F_i ⊗ E_i` is the only one of `U ⊗ U⁺` of height one that
satisfies the relation of the quasi-R-matrix with the `F_j` in the degree `α_i`. -/
theorem eq_smul_tmul_of_comul_F_mul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i : I}
    {s : I → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    {t : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (ht : t ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) 1))
    (hi : s i = 1) (hs : ∀ j, j ≠ i → s j = 0)
    (h : ∀ j, (1 ⊗ₜ[k] F k q _ j) * t +
          (F k q _ j ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice C).root j)) * s j =
        t * (1 ⊗ₜ[k] F k q _ j) +
          s j * (F k q _ j ⊗ₜ[k] K k q _ ((RootDatum.rootLattice C).root j))) :
    t = -(((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) • (F k q _ i ⊗ₜ[k] E k q _ i) := by
  have hc : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 :=
    fun h0 => Words.cst_ne_zero (C := C) hq i (by rw [Words.cst, h0, inv_zero])
  refine eq_of_comul_F_mul hq one_ne_zero ht
    (Submodule.smul_mem _ _ (Words.tmul_mem_tensorSpan _ (Submodule.subset_span ⟨[i], rfl, by simp⟩)))
    h fun j => ?_
  by_cases hij : j = i
  · subst hij
    have h1 := sub_eq_iff_eq_add'.1 (E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) j)
    rw [hi, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h1,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_add, smul_smul, neg_mul,
      mul_inv_cancel₀ hc, TensorProduct.tmul_sub]
    module
  · rw [hs j hij]
    simp [E_mul_F_comm (Ne.symm hij)]

end FurtherNotions.QuasiRFamily
