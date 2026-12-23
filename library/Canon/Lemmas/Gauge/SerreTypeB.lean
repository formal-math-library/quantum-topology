/-
The Lie algebra of type `B₃` has no faithful representation of dimension six.
-/
import Canon.Lemmas.Gauge.SerreTypeC
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Representations of the Lie algebra of type `B₃` of dimension at most six

In the convention `A i j = α_j (H i)` the matrix of type `B₃`, with the short root last, is
`!![2, -1, 0; -1, 2, -1; 0, -2, 2]`, the transpose of that of type `C₃`.

The weights of a finite-dimensional representation are integral, and with a weight `n` and an
index `i` they contain `n - k α_i` for `k` between `0` and `n i`
(`Gauge.isWeight_sub_of_mem_uIcc`). Measured by the height, which is `2` on every simple root and
at least `6` on the dominant integral weights other than zero, the weights of a nonzero
representation take seven values at least, so that its dimension is at least seven
(`Gauge.not_injective_of_serre_typeB3`).
-/

noncomputable section

namespace CartanMatrix

/-- The Cartan matrix of type `B₃` with entries `α_j (H i)`, the third root being short. -/
abbrev typeB3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -1; 0, -2, 2]

/-- The matrices of type `B₃` and `C₃` are transposes of each other. -/
theorem transpose_typeC3 : typeC3.transpose = typeB3 := by decide

/-- The generators `h` of the split orthogonal Lie algebra `so(7)`, over the integers. -/
def so7H : Fin 3 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![Matrix.diagonal ![1, -1, 0, 0, 0, 1, -1], Matrix.diagonal ![0, 1, -1, 0, 1, -1, 0],
    Matrix.diagonal ![0, 0, 2, 0, -2, 0, 0]]

/-- The generators `e` of the split orthogonal Lie algebra `so(7)`. -/
def so7E : Fin 3 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![Matrix.single 0 1 1 - Matrix.single 5 6 1, Matrix.single 1 2 1 - Matrix.single 4 5 1,
    Matrix.single 2 3 1 - Matrix.single 3 4 1]

/-- The generators `f` of the split orthogonal Lie algebra `so(7)`. -/
def so7F : Fin 3 → Matrix (Fin 7) (Fin 7) ℤ :=
  ![Matrix.single 1 0 1 - Matrix.single 6 5 1, Matrix.single 2 1 1 - Matrix.single 5 4 1,
    Matrix.single 3 2 2 - Matrix.single 4 3 2]

/-- The generators of `so(7)` satisfy the relations of Chevalley and Serre of type `B₃`. -/
theorem so7_relations :
    (∀ i j, so7H i * so7H j - so7H j * so7H i = 0) ∧
    (∀ i j, so7E i * so7F j - so7F j * so7E i = if i = j then so7H i else 0) ∧
    (∀ i j, so7H i * so7E j - so7E j * so7H i = typeB3 i j • so7E j) ∧
    (∀ i j, so7H i * so7F j - so7F j * so7H i = -(typeB3 i j • so7F j)) ∧
    (∀ i j, (fun z => so7E i * z - z * so7E i)^[(-typeB3 i j).toNat]
      (so7E i * so7E j - so7E j * so7E i) = 0) ∧
    (∀ i j, (fun z => so7F i * z - z * so7F i)^[(-typeB3 i j).toNat]
      (so7F i * so7F j - so7F j * so7F i) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The Cartan element `H 0` of the Lie algebra of type `B₃` is not zero: it acts on the vector
representation of `so(7)` by a nonzero matrix. -/
theorem serreH_typeB3_ne_zero : serreH typeB3 0 ≠ 0 := by
  obtain ⟨hHH, hEF, hHE, hHF, hadE, hadF⟩ := so7_relations
  let c : Matrix (Fin 7) (Fin 7) ℤ →+* Matrix (Fin 7) (Fin 7) ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  have hsemi : ∀ a, Function.Semiconj c (fun z => a * z - z * a)
      fun z => c a * z - z * c a := fun a z => by simp
  obtain ⟨φ, -, hH, -, -⟩ := exists_serre_lift typeB3 (c ∘ so7H) (c ∘ so7E) (c ∘ so7F)
    (fun i j => by simpa using congrArg c (hHH i j))
    (fun i j => by simpa [apply_ite c] using congrArg c (hEF i j))
    (fun i j => by
      simpa only [map_sub, map_mul, map_zsmul, Function.comp_apply] using congrArg c (hHE i j))
    (fun i j => by
      simpa only [map_sub, map_mul, map_neg, map_zsmul, Function.comp_apply] using
        congrArg c (hHF i j))
    (fun i j => by
      have h := congrArg c (hadE i j)
      rw [((hsemi _).iterate_right _).eq, map_zero, map_sub, map_mul, map_mul] at h
      exact h)
    (fun i j => by
      have h := congrArg c (hadF i j)
      rw [((hsemi _).iterate_right _).eq, map_zero, map_sub, map_mul, map_mul] at h
      exact h)
  intro h
  have h1 := hH 0
  rw [h, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [c, so7H] at h2

end CartanMatrix

namespace Gauge

open CartanMatrix

attribute [local instance] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} {A : Matrix ι ι ℤ} (h : ι → Module.End ℂ V)

/-- An integral weight of commuting operators `h i`: the values `n i` on a common eigenvector. -/
def IsWeight (n : ι → ℤ) : Prop :=
  ∃ w : V, w ≠ 0 ∧ ∀ i, h i w = (n i : ℂ) • w

variable {h}

/-- A representation of `sl₂` has integral eigenvalues `μ` of `h`, and a common eigenvector of
eigenvalue `μ = n ≥ 0` gives, for every `k ≤ n`, one of weight lowered by `k` times the root. -/
theorem exists_int_and_eigenvector {e f h0 : Module.End ℂ V} (hef : ⁅e, f⁆ = h0)
    (hhe : ⁅h0, e⁆ = (2 : ℤ) • e) (hhf : ⁅h0, f⁆ = -((2 : ℤ) • f)) {v : V} (hv : v ≠ 0)
    {μ : ℂ} (hμ : h0 v = μ • v) :
    ∃ n : ℤ, μ = n ∧ ∀ k : ℕ, (k : ℤ) ≤ n → ∃ w : V, w ≠ 0 ∧
      ∀ (K : Module.End ℂ V) (a : ℤ) (κ : ℂ), ⁅K, e⁆ = a • e → ⁅K, f⁆ = -(a • f) →
        K v = κ • v → K w = (κ - k * a) • w := by
  by_cases h00 : h0 = 0
  · refine ⟨0, ?_, fun k hk => ⟨v, hv, fun K a κ _ _ hK => ?_⟩⟩
    · rw [h00, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hμ
      simpa [hv] using hμ
    · obtain rfl : k = 0 := by omega
      simpa using hK
  have t : IsSl2Triple h0 e f :=
    ⟨h00, hef, by rw [hhe, two_zsmul, two_nsmul], by rw [hhf, two_zsmul, two_nsmul]⟩
  -- the eigenvalues of the `e ^ r v` are distinct, so that one of these vectors vanishes
  have hup : ∀ (K : Module.End ℂ V) (a : ℤ) (κ : ℂ), ⁅K, e⁆ = a • e → K v = κ • v →
      ∀ r : ℕ, K ((e ^ r) v) = (κ + r * a) • (e ^ r) v := by
    intro K a κ hKe hK r
    induction r with
    | zero => simpa using hK
    | succ r ih =>
      have h1 := LinearMap.congr_fun hKe ((e ^ r) v)
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Module.End.mul_apply, ih, map_smul, sub_eq_iff_eq_add,
        ← Int.cast_smul_eq_zsmul ℂ, ← add_smul] at h1
      rw [pow_succ', Module.End.mul_apply, h1]
      congr 1
      push_cast
      ring
  have hzero : ∃ r, (e ^ r) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective fun r : ℕ => μ + r * ((2 : ℤ) : ℂ) := fun r s hrs => by
      simpa using hrs
    have hli := h0.eigenvectors_linearIndependent' (fun r : ℕ => μ + r * ((2 : ℤ) : ℂ)) hinj
      (fun r => (e ^ r) v) fun r =>
        Module.End.hasEigenvector_iff.mpr
          ⟨Module.End.mem_eigenspace_iff.mpr (hup h0 2 μ hhe hμ r), hne r⟩
    have := hli.finite
    exact not_finite ℕ
  obtain ⟨r, hr, hr'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun r => (e ^ r) v = 0) (by simpa using hv) hzero
  have P : t.HasPrimitiveVectorWith ((e ^ r) v) (μ + r * ((2 : ℤ) : ℂ)) := by
    refine ⟨hr, hup h0 2 μ hhe hμ r, ?_⟩
    rw [pow_succ', Module.End.mul_apply] at hr'
    exact hr'
  obtain ⟨N, hN⟩ := P.exists_nat
  have hμn : μ = ((N : ℤ) - 2 * r : ℤ) := by
    push_cast
    push_cast at hN
    linear_combination hN
  refine ⟨(N : ℤ) - 2 * r, hμn, fun k hk => ?_⟩
  have hne := P.pow_toEnd_f_ne_zero_of_eq_nat hN (i := k + r) (by omega)
  refine ⟨(f ^ (k + r)) ((e ^ r) v), hne, fun K a κ hKe hKf hK => ?_⟩
  have hdown : ∀ m : ℕ, K ((f ^ m) ((e ^ r) v)) = (κ + r * a - m * a) • (f ^ m) ((e ^ r) v) := by
    intro m
    induction m with
    | zero => simpa using hup K a κ hKe hK r
    | succ m ih =>
      have h1 := LinearMap.congr_fun hKf ((f ^ m) ((e ^ r) v))
      rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, ih, map_smul,
        sub_eq_iff_eq_add, ← Int.cast_smul_eq_zsmul ℂ, ← neg_smul, ← add_smul] at h1
      rw [pow_succ', Module.End.mul_apply, h1]
      congr 1
      push_cast
      ring
  rw [hdown]
  congr 1
  push_cast
  ring

/-- With a weight `n` and an index `i`, every `n - k α_i` with `k` between `0` and `n i` is a
weight. -/
theorem isWeight_sub_of_mem_uIcc [DecidableEq ι] {e f : ι → Module.End ℂ V}
    (R : ChevalleyRelations A h e f) (hdiag : ∀ i, A i i = 2) {n : ι → ℤ} (hn : IsWeight h n)
    (i : ι) {k : ℤ} (hk : k ∈ Set.uIcc 0 (n i)) :
    IsWeight h fun j => n j - k * A j i := by
  obtain ⟨v, hv, hev⟩ := hn
  rcases le_total 0 (n i) with hi | hi
  · rw [Set.uIcc_of_le hi] at hk
    obtain ⟨m, hm, hw⟩ := exists_int_and_eigenvector (by rw [R.lie_E_F, if_pos rfl])
      (by rw [R.lie_H_E, hdiag]) (by rw [R.lie_H_F, hdiag]) hv (hev i)
    lift k to ℕ using hk.1
    have hmn := Int.cast_inj.mp hm
    obtain ⟨w, hw0, hwK⟩ := hw k (hmn ▸ hk.2)
    refine ⟨w, hw0, fun j => ?_⟩
    rw [hwK (h j) (A j i) (n j) (R.lie_H_E j i) (R.lie_H_F j i) (hev j)]
    push_cast
    rfl
  · rw [Set.uIcc_of_ge hi] at hk
    obtain ⟨m, hm, hw⟩ := exists_int_and_eigenvector (e := f i) (f := e i) (h0 := -h i)
      (μ := ((-n i : ℤ) : ℂ)) (by rw [← lie_skew, R.lie_E_F, if_pos rfl])
      (by rw [neg_lie, R.lie_H_F, hdiag, neg_neg]) (by rw [neg_lie, R.lie_H_E, hdiag]) hv
      (by rw [LinearMap.neg_apply, hev i, ← neg_smul]; push_cast; rfl)
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = -l := ⟨(-k).toNat, by have := hk.2; omega⟩
    have hmn := Int.cast_inj.mp hm
    obtain ⟨w, hw0, hwK⟩ := hw l (by have := hk.1; omega)
    refine ⟨w, hw0, fun j => ?_⟩
    rw [hwK (h j) (-A j i) (n j) (by rw [R.lie_H_F, neg_smul])
      (by rw [R.lie_H_E, neg_smul, neg_neg]) (hev j)]
    push_cast
    ring_nf

/-- Distinct weights have linearly independent eigenvectors: there are at most as many as the
dimension of the space. -/
theorem card_le_finrank_of_isWeight (s : Finset (ι → ℤ)) (hs : ∀ n ∈ s, IsWeight h n) :
    s.card ≤ Module.finrank ℂ V := by
  classical
  choose! w hw0 hw using hs
  have key : ∀ t ⊆ s, ∀ c : (ι → ℤ) → ℂ, ∑ n ∈ t, c n • w n = 0 → ∀ n ∈ t, c n = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      intro hts c hsum
      obtain ⟨ha, ht⟩ := Finset.insert_subset_iff.mp hts
      rw [Finset.sum_insert hat] at hsum
      have hzero : ∀ n ∈ t, c n = 0 := by
        intro n hn
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (show n ≠ a by rintro rfl; exact hat hn)
        have h1 := congrArg (h j - (a j : ℂ) • (1 : Module.End ℂ V)) hsum
        simp only [map_add, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
          Module.End.one_apply, map_zero] at h1
        rw [hw a ha, sub_self, smul_zero, zero_add] at h1
        have h2 := ih ht (fun n => c n * ((n j : ℂ) - a j)) ?_ n hn
        · exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hj))
        · rw [← h1]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hw m (ht hm), ← sub_smul, smul_smul]
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [Finset.sum_eq_zero fun m hm => by rw [hzero m hm, zero_smul], add_zero] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hw0 _ ha)
      · exact hzero n hn
  have hli : LinearIndependent ℂ fun n : s => w n := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    have := key s le_rfl (fun m => if hm : m ∈ s then c ⟨m, hm⟩ else 0) ?_ n n.2
    · simpa using this
    · rw [← Finset.sum_coe_sort]
      simpa using hc
  simpa using hli.fintype_card_le_finrank

/-- An operator has an eigenvector in every nonzero invariant subspace. -/
theorem exists_eigenvector_mem (T : Module.End ℂ V) {W : Submodule ℂ V} (hW : W ≠ ⊥)
    (hT : ∀ x ∈ W, T x ∈ W) : ∃ (v : V) (c : ℂ), v ∈ W ∧ v ≠ 0 ∧ T v = c • v := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (LinearMap.restrict T hT)
  obtain ⟨⟨v, hv⟩, hev⟩ := hc.exists_hasEigenvector
  exact ⟨v, c, hv, fun h0 => hev.2 (Subtype.ext h0), congrArg Subtype.val hev.apply_eq_smul⟩

/-- The height of a weight of type `B₃`: it is `2` on every simple root. -/
def heightB3 (n : Fin 3 → ℤ) : ℤ := 6 * n 0 + 10 * n 1 + 6 * n 2

/-- Operators satisfying the relations of Chevalley of type `B₃` with `h 0 ≠ 0` need a space of
dimension seven at least. -/
theorem seven_le_finrank_of_typeB3 {h e f : Fin 3 → Module.End ℂ V}
    (R : ChevalleyRelations typeB3 h e f) (h0 : h 0 ≠ 0) : 7 ≤ Module.finrank ℂ V := by
  have hcomm : ∀ i j x, h i (h j x) = h j (h i x) := fun i j x => by
    have := LinearMap.congr_fun (R.lie_H_H i j) x
    rwa [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.zero_apply,
      sub_eq_zero] at this
  have hdiag : ∀ i, typeB3 i i = 2 := by decide
  -- `h 0` has an eigenvalue other than zero
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ, (h 0).HasEigenvalue μ ∧ μ ≠ 0 := by
    by_contra! hall
    have hnil : IsNilpotent (h 0) :=
      Module.End.isNilpotent_iff_of_finite.mpr fun x => by
        have hx : x ∈ (h 0).maxGenEigenspace 0 := by
          have htop := Module.End.iSup_maxGenEigenspace_eq_top (h 0)
          have hbot : ∀ c : ℂ, c ≠ 0 → (h 0).maxGenEigenspace c = ⊥ := by
            intro c hc
            by_contra hne
            exact hc (hall c (Module.End.HasUnifEigenvalue.lt zero_lt_one
              (show (h 0).HasUnifEigenvalue c ⊤ from hne)))
          have hle : ⨆ c, (h 0).maxGenEigenspace c ≤ (h 0).maxGenEigenspace 0 := iSup_le fun c => by
            by_cases hc : c = 0
            · rw [hc]
            · rw [hbot c hc]
              exact bot_le
          exact hle (htop ▸ Submodule.mem_top)
        simpa [Module.End.mem_maxGenEigenspace] using hx
    obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) hnil
    have hpow : ∀ m : ℕ, (LieAlgebra.ad ℂ (Module.End ℂ V) (h 0) ^ m) (e 0) =
        (2 : ℂ) ^ m • e 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieAlgebra.ad_apply, R.lie_H_E,
          hdiag, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, pow_succ]
        norm_num
    have he : e 0 = 0 := by
      have := hpow k
      rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at this
      simpa using this
    apply h0
    have := R.lie_E_F 0 0
    rw [he, zero_lie, if_pos rfl] at this
    exact this.symm
  -- hence a weight other than zero
  obtain ⟨v, c, hvW, hv, hc⟩ := exists_eigenvector_mem (h 1)
    (W := (h 0).eigenspace μ) hμ fun x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hcomm, hx, map_smul]
  obtain ⟨u, d, huW, hu, hd⟩ := exists_eigenvector_mem (h 2)
    (W := (h 0).eigenspace μ ⊓ (h 1).eigenspace c)
    (fun hbot => hv (by
      have : v ∈ (h 0).eigenspace μ ⊓ (h 1).eigenspace c :=
        ⟨hvW, Module.End.mem_eigenspace_iff.mpr hc⟩
      simpa [hbot] using this))
    fun x hx => by
      simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hx ⊢
      exact ⟨by rw [hcomm, hx.1, map_smul], by rw [hcomm, hx.2, map_smul]⟩
  simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at huW
  have hint : ∀ (i : Fin 3) (κ : ℂ), h i u = κ • u → ∃ n : ℤ, κ = n := fun i κ hκ =>
    (exists_int_and_eigenvector (e := e i) (f := f i) (h0 := h i) (μ := κ) (by rw [R.lie_E_F, if_pos rfl])
      (by rw [R.lie_H_E, hdiag]) (by rw [R.lie_H_F, hdiag]) hu hκ).imp fun _ hm => hm.1
  obtain ⟨n0, rfl⟩ := hint 0 μ huW.1
  obtain ⟨n1, rfl⟩ := hint 1 c huW.2
  obtain ⟨n2, rfl⟩ := hint 2 d hd
  have hstart : IsWeight h ![n0, n1, n2] := ⟨u, hu, fun i => by
    fin_cases i
    · exact huW.1
    · exact huW.2
    · exact hd⟩
  have hstart0 : (![n0, n1, n2] : Fin 3 → ℤ) ≠ 0 := fun hz => hμ0 (by
    have := congrFun hz 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
    simp [this])
  by_contra! hlt
  have hfin : {n | IsWeight h n}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 7
    have := card_le_finrank_of_isWeight s fun n hn => hs hn
    omega
  have hht : ∀ (n : Fin 3 → ℤ) (k : ℤ) (i : Fin 3),
      heightB3 (fun j => n j - k * typeB3 j i) = heightB3 n - 2 * k := by
    intro n k i
    fin_cases i <;> simp [heightB3, typeB3] <;> ring
  -- a weight other than zero of height at least six
  obtain ⟨top, ⟨htop, htop0⟩, hmax⟩ :=
    (hfin.subset fun n hn => hn.1 : {n | IsWeight h n ∧ n ≠ 0}.Finite).exists_maximalFor
      heightB3 _ ⟨_, hstart, hstart0⟩
  have htop6 : 6 ≤ heightB3 top := by
    by_contra! hsmall
    obtain ⟨i, hi⟩ : ∃ i, top i < 0 := by
      by_contra! hpos
      refine htop0 (funext fun i => ?_)
      have h0' := hpos 0
      have h1' := hpos 1
      have h2' := hpos 2
      simp only [heightB3] at hsmall
      fin_cases i <;> simp <;> omega
    have h1 := isWeight_sub_of_mem_uIcc R hdiag htop i (k := -1)
      (by rw [Set.uIcc_of_ge hi.le]; exact ⟨by omega, by norm_num⟩)
    by_cases hz : (fun j => top j - -1 * typeB3 j i) = 0
    · have hi2 : top i = -2 := by
        have := congrFun hz i
        simp only [hdiag, Pi.zero_apply] at this
        omega
      have h2 := isWeight_sub_of_mem_uIcc R hdiag htop i (k := -2)
        (by rw [Set.uIcc_of_ge hi.le]; exact ⟨by omega, by norm_num⟩)
      have hne : (fun j => top j - -2 * typeB3 j i) ≠ 0 := fun hz2 => by
        have := congrFun hz2 i
        simp only [hdiag, Pi.zero_apply] at this
        omega
      have := hmax ⟨h2, hne⟩ (by rw [hht]; omega)
      rw [hht] at this
      omega
    · have := hmax ⟨h1, hz⟩ (by rw [hht]; omega)
      rw [hht] at this
      omega
  -- seven values of the height
  have hchain : ∀ m : ℕ, m ≤ 6 →
      (∃ n, IsWeight h n ∧ n ≠ 0 ∧ heightB3 n = heightB3 top - 2 * m) ∨
        (IsWeight h 0 ∧ heightB3 top - 2 * m = 0 ∧
          ∃ n, IsWeight h n ∧ n ≠ 0 ∧ heightB3 n = heightB3 top - 2 * (m + 1)) := by
    intro m
    induction m with
    | zero => exact fun _ => Or.inl ⟨top, htop, htop0, by simp⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨n, hn, hn0, hh⟩ | ⟨-, -, n, hn, hn0, hh⟩
      · obtain ⟨i, hi⟩ : ∃ i, 0 < n i := by
          by_contra! hneg
          refine hn0 (funext fun i => ?_)
          have h0' := hneg 0
          have h1' := hneg 1
          have h2' := hneg 2
          simp only [heightB3] at hh htop6
          fin_cases i <;> simp <;> omega
        have h1 := isWeight_sub_of_mem_uIcc R hdiag hn i (k := 1)
          (by rw [Set.uIcc_of_le hi.le]; exact ⟨by norm_num, hi⟩)
        by_cases hz : (fun j => n j - 1 * typeB3 j i) = 0
        · right
          have hi2 : n i = 2 := by
            have := congrFun hz i
            simp only [hdiag, Pi.zero_apply] at this
            omega
          have hzero : heightB3 n - 2 * 1 = 0 := by
            rw [← hht n 1 i, hz]
            rfl
          refine ⟨hz ▸ h1, by push_cast; omega, _, isWeight_sub_of_mem_uIcc R hdiag hn i (k := 2)
            (by rw [Set.uIcc_of_le hi.le]; exact ⟨by norm_num, by omega⟩), fun hz2 => ?_, ?_⟩
          · have := congrFun hz2 i
            simp only [hdiag, Pi.zero_apply] at this
            omega
          · rw [hht]
            push_cast
            omega
        · refine Or.inl ⟨_, h1, hz, ?_⟩
          rw [hht]
          push_cast
          omega
      · refine Or.inl ⟨n, hn, hn0, ?_⟩
        rw [hh]
        push_cast
        ring
  have hlevel : ∀ m : Fin 7, ∃ n, IsWeight h n ∧ heightB3 n = heightB3 top - 2 * m := by
    intro m
    rcases hchain m (by omega) with ⟨n, hn, -, hh⟩ | ⟨hzero, hh, -⟩
    · exact ⟨n, hn, hh⟩
    · exact ⟨0, hzero, by rw [hh]; rfl⟩
  choose g hg hgh using hlevel
  have hginj : Function.Injective g := fun a b hab => by
    have h1 := hgh a
    rw [hab, hgh b] at h1
    exact Fin.ext (by omega)
  have := card_le_finrank_of_isWeight (Finset.univ.image g) fun n hn => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hn
    exact hg m
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The Lie algebra of type `B₃` has no injective bracket-preserving map to the matrices of size
six or less. -/
theorem not_injective_of_serre_typeB3 {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 6)
    (φ : Matrix.ToLieAlgebra ℂ typeB3 →ₗ[ℂ] Matrix n n ℂ)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) : ¬ Function.Injective φ := by
  intro hinj
  let ψ : Matrix.ToLieAlgebra ℂ typeB3 →ₗ[ℂ] Module.End ℂ (n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toLinearMap.comp φ
  have hψ : ∀ x y, ψ ⁅x, y⁆ = ⁅ψ x, ψ y⁆ := fun x y => by
    simp [ψ, hφ, LieRing.of_associative_ring_bracket]
  have R0 := chevalleyRelations_serre typeB3
  have R : ChevalleyRelations typeB3 (ψ ∘ serreH typeB3) (ψ ∘ serreE typeB3)
      (ψ ∘ serreF typeB3) :=
    { lie_H_H := fun i j => by simp [← hψ, R0.lie_H_H]
      lie_E_F := fun i j => by simp [← hψ, R0.lie_E_F, apply_ite ψ]
      lie_H_E := fun i j => by simp [← hψ, R0.lie_H_E, map_zsmul]
      lie_H_F := fun i j => by simp [← hψ, R0.lie_H_F, map_zsmul] }
  have h0 : (ψ ∘ serreH typeB3) 0 ≠ 0 := fun h0 => serreH_typeB3_ne_zero (hinj (by
    rw [map_zero]
    exact (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).map_eq_zero_iff.mp h0))
  have := seven_le_finrank_of_typeB3 R h0
  rw [Module.finrank_fintype_fun_eq_card] at this
  omega

end Gauge
