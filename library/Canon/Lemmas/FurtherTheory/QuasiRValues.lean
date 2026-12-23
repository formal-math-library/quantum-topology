/-
The components of the quasi-R-matrix of lowest degree and their action on doublets.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.SourceValues
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule
import Canon.Lemmas.QuantumGroup.GeneratorSeparation
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.Lemmas.TensorCat.HomTensor

/-!
# Components of the quasi-R-matrix

A family `Θ` with `Θ_ν` in `U⁻_ν ⊗ U⁺_ν` has `Θ_(α_i) = c • F_i ⊗ E_i`; for the quasi-R-matrix
`c = -(q_i - q_i⁻¹)`.  On a doublet of quantum `sl₂` only `Θ_0` and `Θ_α` act.  An operator that
commutes with the action of `F` in the manner of a universal R-matrix has constrained values there.

## Main results

* `FurtherTheory.quasiR_apply_root`: `Θ_(α_i) = -(q_i - q_i⁻¹) • F_i ⊗ E_i`.
* `FurtherTheory.finsum_doublet`, `FurtherTheory.finsum_comm_doublet`: the sum on a doublet, and
  the sum with exchanged legs.
* `FurtherTheory.doublet_coefficients`: the constraints on the values of an intertwining operator.
-/

universe u

open scoped TensorProduct

open QuantumGroup QuantumGroup.OIntRep

namespace FurtherTheory

section Field

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}

/-- An element of `U⁻_(α_i) ⊗ U⁺_(α_i)` is a multiple of `F_i ⊗ E_i`. -/
theorem exists_apply_root_eq_smul
    (hspan : ∀ ν, Θ ν ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q C (Uq.F k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q C (Uq.E k q _) ν, t = x ⊗ₜ[k] y}) (i : I) :
    ∃ c : k, Θ ((RootDatum.rootLattice C).root i) =
      c • (Uq.F k q _ i ⊗ₜ[k] Uq.E k q _ i) := by
  have h : Θ ((RootDatum.rootLattice C).root i) ∈
      Submodule.span k {Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k] Uq.E k q _ i} := by
    refine Submodule.span_le.2 ?_ (hspan _)
    rintro t ⟨x, hx, y, hy, rfl⟩
    rw [Uq.monomialSpan_root, Submodule.mem_span_singleton] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact Submodule.mem_span_singleton.2
      ⟨a * b, by rw [TensorProduct.smul_tmul_smul]⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨c, hc.symm⟩

/-- The component of degree `α_i` of the quasi-R-matrix is `-(q_i - q_i⁻¹) • F_i ⊗ E_i`. -/
theorem quasiR_apply_root [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : Uq.IsQuasiRMatrix k q C Θ) (i : I) :
    Θ ((RootDatum.rootLattice C).root i) =
      -(((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) •
        (Uq.F k q _ i ⊗ₜ[k] Uq.E k q _ i) := by
  obtain ⟨c, hc⟩ := exists_apply_root_eq_smul h.mem_span i
  have hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 :=
    val_pow_sub_inv_ne_zero hq (C.d_pos i)
  have e := h.comul_E_mul ((RootDatum.rootLattice C).root i) i
  rw [sub_self, h.zero, hc] at e
  simp only [mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul] at e
  have e' : (c • (Uq.E k q _ i * Uq.F k q _ i - Uq.F k q _ i * Uq.E k q _ i) +
      (Uq.K k q _ ((RootDatum.rootLattice C).root i) -
        Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))) ⊗ₜ[k]
      Uq.E k q (RootDatum.rootLattice C) i = 0 := by
    simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, ← TensorProduct.smul_tmul',
      smul_sub]
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  rw [Uq.E_mul_F_sub, smul_smul] at e'
  set d := (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) with hd
  set K := Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) -
    Uq.K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) with hKdef
  have hK : K ≠ 0 := by
    refine sub_ne_zero.2 fun h0 => ?_
    have h1 := DFunLike.congr_fun (Uq.K_injective k q _ h0) i
    rw [LatticeDatum.rootLattice_root, Finsupp.neg_apply, Finsupp.single_eq_same] at h1
    omega
  have h2 : (c * d⁻¹ + 1) • K = 0 := by
    by_contra hne
    refine TensorCat.tmul_ne_zero_of_ne_zero (k := k) hne (Uq.E_ne_zero_of_isFiniteType hC hq i) ?_
    rw [add_smul, one_smul]
    exact e'
  rw [hc]
  refine congrArg (· • _) ?_
  have h3 := (smul_eq_zero.1 h2).resolve_right hK
  field_simp at h3
  linear_combination h3

end Field

section Action

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  {t : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)} {ν : I →₀ ℤ}

/-- An element of `U⁻_ν ⊗ U⁺_ν` kills `v ⊗ w` when the monomials of degree `ν` in the `E_i`
kill `w`. -/
theorem tensorAct_eq_zero_of_words
    (ht : t ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q C (Uq.F k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q C (Uq.E k q _) ν, t = x ⊗ₜ[k] y})
    {M N : OIntRep C q} (v : M.V) {w : N.V}
    (hw : ∀ l : List I, (l.map (RootDatum.rootLattice C).root).sum = ν →
      N.ρ (l.map (Uq.E k q _)).prod w = 0) :
    tensorAct M N t (v ⊗ₜ[k] w) = 0 := by
  have hy : ∀ y ∈ Uq.monomialSpan k q C (Uq.E k q _) ν, N.ρ y w = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact hw l hl
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, -, y, hy', rfl⟩ := ht
    rw [tensorAct_tmul, hy y hy', TensorProduct.tmul_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

/-- With exchanged legs an element of `U⁻_ν ⊗ U⁺_ν` kills `v ⊗ w` when the monomials of degree
`ν` in the `E_i` kill `v`. -/
theorem tensorAct_comm_eq_zero_of_words
    (ht : t ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q C (Uq.F k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q C (Uq.E k q _) ν, t = x ⊗ₜ[k] y})
    {M N : OIntRep C q} {v : M.V} (w : N.V)
    (hv : ∀ l : List I, (l.map (RootDatum.rootLattice C).root).sum = ν →
      M.ρ (l.map (Uq.E k q _)).prod v = 0) :
    tensorAct M N (Algebra.TensorProduct.comm k _ _ t) (v ⊗ₜ[k] w) = 0 := by
  have hy : ∀ y ∈ Uq.monomialSpan k q C (Uq.E k q _) ν, M.ρ y v = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact hv l hl
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, -, y, hy', rfl⟩ := ht
    rw [Algebra.TensorProduct.comm_tmul, tensorAct_tmul, hy y hy', TensorProduct.zero_tmul]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

end Action

section SlTwo

variable {k : Type u} [Field k] {q : kˣ} [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The words in `E` of a degree other than `0` and `α` kill a vector that `E * E` kills, and
those of non-zero degree a vector that `E` kills. -/
theorem word_apply_eq_zero {M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos) q} {w : M.V}
    {ν : Unit →₀ ℤ} {l : List Unit}
    (hl : (l.map (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root).sum = ν)
    (h0 : ν ≠ 0)
    (hw : M.ρ (Uq.E k q _ ()) w = 0 ∨
      (ν ≠ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root () ∧
        M.ρ (Uq.E k q _ ()) (M.ρ (Uq.E k q _ ()) w) = 0)) :
    M.ρ (l.map (Uq.E k q _)).prod w = 0 := by
  rw [List.eq_replicate_of_mem (a := ()) (l := l) fun _ _ => rfl] at hl ⊢
  rw [List.map_replicate, List.sum_replicate] at hl
  rw [List.map_replicate, List.prod_replicate, map_pow]
  match h : l.length with
  | 0 => exact absurd (hl.symm.trans (by rw [h, zero_smul])) h0
  | 1 =>
    rcases hw with hw | hw
    · rw [pow_one, hw]
    · exact absurd (hl.symm.trans (by rw [h, one_smul])) hw.1
  | n + 2 =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
    rcases hw with hw | hw
    · rw [hw, map_zero, map_zero]
    · rw [hw.2, map_zero]

variable {Θ : (Unit →₀ ℤ) → Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))
    ⊗[k] Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))}
  {c : k} {M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos) q} {v w : M.V}

/-- On a doublet the sum of a family in `U⁻ ⊗ U⁺` with `Θ_0 = 1`, `Θ_α = c • F ⊗ E` fixes `v ⊗ v`
and `w ⊗ v` and sends `v ⊗ w` to `v ⊗ w + c • w ⊗ v`. -/
theorem finsum_doublet (h0 : Θ 0 = 1)
    (hspan : ∀ ν, Θ ν ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q _ (Uq.F k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q _ (Uq.E k q _) ν, t = x ⊗ₜ[k] y})
    (hα : Θ ((RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root ()) =
      c • (Uq.F k q _ () ⊗ₜ[k] Uq.E k q _ ()))
    (hEv : M.ρ (Uq.E k q _ ()) v = 0) (hEw : M.ρ (Uq.E k q _ ()) w = v)
    (hFv : M.ρ (Uq.F k q _ ()) v = w) :
    ∑ᶠ ν, tensorAct M M (Θ ν) (v ⊗ₜ[k] v) = v ⊗ₜ[k] v ∧
      ∑ᶠ ν, tensorAct M M (Θ ν) (w ⊗ₜ[k] v) = w ⊗ₜ[k] v ∧
      ∑ᶠ ν, tensorAct M M (Θ ν) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w + c • (w ⊗ₜ[k] v) := by
  classical
  have hne : (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root () ≠ 0 := by
    rw [LatticeDatum.rootLattice_root]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hfix : ∀ u : M.V, ∑ᶠ ν, tensorAct M M (Θ ν) (u ⊗ₜ[k] v) = u ⊗ₜ[k] v := fun u => by
    rw [finsum_eq_single _ 0 fun ν hν => tensorAct_eq_zero_of_words (hspan ν) u
      fun l hl => word_apply_eq_zero hl hν (Or.inl hEv)]
    simp [h0]
  refine ⟨hfix v, hfix w, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := {0, (RootDatum.rootLattice
    (CartanDatum.rankOne 1 Nat.one_pos)).root ()}) _ fun ν hν => by
      by_contra hν'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hν'
      exact hν (tensorAct_eq_zero_of_words (hspan ν) v fun l hl =>
        word_apply_eq_zero hl hν'.1 (Or.inr ⟨hν'.2, by rw [hEw, hEv]⟩))]
  rw [Finset.sum_pair hne.symm, h0, hα]
  simp [tensorAct_tmul, hFv, hEw]

/-- The same with exchanged legs: `v ⊗ v`, `v ⊗ w` are fixed, `w ⊗ v` goes to
`w ⊗ v + c • v ⊗ w`. -/
theorem finsum_comm_doublet (h0 : Θ 0 = 1)
    (hspan : ∀ ν, Θ ν ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k q _ (Uq.F k q _) ν,
      ∃ y ∈ Uq.monomialSpan k q _ (Uq.E k q _) ν, t = x ⊗ₜ[k] y})
    (hα : Θ ((RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root ()) =
      c • (Uq.F k q _ () ⊗ₜ[k] Uq.E k q _ ()))
    (hEv : M.ρ (Uq.E k q _ ()) v = 0) (hEw : M.ρ (Uq.E k q _ ()) w = v)
    (hFv : M.ρ (Uq.F k q _ ()) v = w) :
    ∑ᶠ ν, tensorAct M M (Algebra.TensorProduct.comm k _ _ (Θ ν)) (v ⊗ₜ[k] v) = v ⊗ₜ[k] v ∧
      ∑ᶠ ν, tensorAct M M (Algebra.TensorProduct.comm k _ _ (Θ ν)) (w ⊗ₜ[k] v) =
        w ⊗ₜ[k] v + c • (v ⊗ₜ[k] w) ∧
      ∑ᶠ ν, tensorAct M M (Algebra.TensorProduct.comm k _ _ (Θ ν)) (v ⊗ₜ[k] w) = v ⊗ₜ[k] w := by
  classical
  have hne : (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)).root () ≠ 0 := by
    rw [LatticeDatum.rootLattice_root]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  have hfix : ∀ u : M.V, ∑ᶠ ν, tensorAct M M (Algebra.TensorProduct.comm k _ _ (Θ ν))
      (v ⊗ₜ[k] u) = v ⊗ₜ[k] u := fun u => by
    rw [finsum_eq_single _ 0 fun ν hν => tensorAct_comm_eq_zero_of_words (hspan ν) u
      fun l hl => word_apply_eq_zero hl hν (Or.inl hEv)]
    simp [h0]
  refine ⟨hfix v, ?_, hfix w⟩
  rw [finsum_eq_sum_of_support_subset (s := {0, (RootDatum.rootLattice
    (CartanDatum.rankOne 1 Nat.one_pos)).root ()}) _ fun ν hν => by
      by_contra hν'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hν'
      exact hν (tensorAct_comm_eq_zero_of_words (hspan ν) v fun l hl =>
        word_apply_eq_zero hl hν'.1 (Or.inr ⟨hν'.2, by rw [hEw, hEv]⟩))]
  rw [Finset.sum_pair hne.symm, h0, hα]
  simp [tensorAct_tmul, hFv, hEw]

end SlTwo

section RatTwo

variable [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 →
    (Sl2Braiding.ratTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)]

/-- At `s = 2` over `ℚ`: if `Δ(F) Φ = Φ Δᵒᵖ(F)` on the square of a doublet, and `Φ` sends
`v ⊗ v`, `w ⊗ v`, `v ⊗ w` to `a v ⊗ v`, `b w ⊗ v + e v ⊗ w`, `b' v ⊗ w + c w ⊗ v`, then
`a = b' / 4 + e` and `a / 4 = c / 4 + b`. -/
theorem doublet_coefficients
    {M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (Sl2Braiding.ratTwo ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    {v w : M.V} {Φ : Module.End ℚ (M.V ⊗[ℚ] M.V)}
    (hΦ : tensorRho M.ρ M.ρ
        (Uq.F ℚ _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ∘ₗ Φ =
      Φ ∘ₗ (TensorProduct.comm ℚ M.V M.V).toLinearMap ∘ₗ tensorRho M.ρ M.ρ
        (Uq.F ℚ _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ∘ₗ
          (TensorProduct.comm ℚ M.V M.V).toLinearMap)
    (hv : v ∈ M.weightPiece fun _ => 1) (hEv : M.ρ (Uq.E ℚ _ _ ()) v = 0)
    (hEw : M.ρ (Uq.E ℚ _ _ ()) w = v) (hFv : M.ρ (Uq.F ℚ _ _ ()) v = w)
    (hvv : v ⊗ₜ[ℚ] v ≠ 0) {a b b' c e : ℚ}
    (h₁ : Φ (v ⊗ₜ[ℚ] v) = a • (v ⊗ₜ[ℚ] v))
    (h₂ : Φ (w ⊗ₜ[ℚ] v) = b • (w ⊗ₜ[ℚ] v) + e • (v ⊗ₜ[ℚ] w))
    (h₃ : Φ (v ⊗ₜ[ℚ] w) = b' • (v ⊗ₜ[ℚ] w) + c • (w ⊗ₜ[ℚ] v)) :
    a = b' / 4 + e ∧ a / 4 = c / 4 + b := by
  have hK : M.ρ (Uq.K ℚ _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))
      (-Finsupp.single () 1)) v = (1 / 4 : ℚ) • v := by
    rw [mem_weightPiece.1 hv, Sl2Braiding.zpow_index]
    norm_num [Sl2Braiding.weight_datum, Sl2Braiding.ratTwo]
  have hΔ : tensorRho M.ρ M.ρ
      (Uq.F ℚ _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) (v ⊗ₜ[ℚ] v) =
      (1 / 4 : ℚ) • (w ⊗ₜ[ℚ] v) + v ⊗ₜ[ℚ] w := by
    rw [tensorRho_apply, Uq.comulOp_F]
    simp [Module.endTensorEndAlgHom_apply, hFv, hK, TensorProduct.tmul_smul]
  have h := LinearMap.congr_fun hΦ (v ⊗ₜ[ℚ] v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h
  rw [h₁, map_smul, hΔ, map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
    map_add, map_smul, h₂, h₃] at h
  constructor
  · have h' := congrArg (TensorProduct.map LinearMap.id (M.ρ (Uq.E ℚ _ _ ()))) h
    simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hEv, hEw,
      TensorProduct.tmul_zero, smul_zero, add_zero, zero_add, smul_smul, ← add_smul] at h'
    have h4 := smul_left_injective ℚ hvv h'
    linarith
  · have h' := congrArg (TensorProduct.map (M.ρ (Uq.E ℚ _ _ ())) LinearMap.id) h
    simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hEv, hEw,
      TensorProduct.zero_tmul, smul_zero, add_zero, zero_add, smul_smul, ← add_smul] at h'
    have h4 := smul_left_injective ℚ hvv h'
    linarith

end RatTwo

end FurtherTheory
