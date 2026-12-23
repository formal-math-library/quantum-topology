import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap
import Canon.Lemmas.QuantumGroup.ClusterRealisation.MutationStep

/-!
# Elements of a quantum torus that stay in it after one mutation

Conjugation by the quantum dilogarithm of a monomial `e c` takes a quantum torus into a completion.
The elements that the inverse conjugation keeps in the quantum torus form a subalgebra
`regular φ c`; they are the elements that are Laurent polynomials also in the coordinates after the
mutation at `e c`. The subalgebra is homogeneous for every grading in which `c` has degree `0`. So
if it contains another monomial `e u`, conjugation by the dilogarithm of `e u` respects it.

## Main results

* `e_mem_regular`, `e_add_e_mem_regular`: elements of `regular φ c`.
* `mem_regular_iff_of_conj`: two elements conjugate under the dilogarithm of `e u ∈ regular φ c` lie
  in `regular φ c` together.
* `map_mem_regular_iff`: the subalgebra under maps of quantum tori.
-/

open Skein QuasiRFactorisation NoncommutativeDilog

namespace FurtherNotions.ClusterLaurent

variable {k : Type*} [Field k] {t : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

variable (t ω) in
/-- The elements `f` of the quantum torus for which `Ψ⁻¹ f Ψ` is again in the quantum torus, `Ψ`
being the quantum dilogarithm of `e c` in the completion along `φ`. -/
noncomputable def regular (φ : Λ →+ ℤ) (c : Λ) : Subalgebra k (QuantumTorus k t ω) where
  carrier := {f | ∃ g, torusToHahn t ω φ f * hahnDilog t ω φ c =
    hahnDilog t ω φ c * torusToHahn t ω φ g}
  mul_mem' := by
    rintro f f' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g * g', by rw [map_mul, mul_assoc, hg', ← mul_assoc, hg, mul_assoc, map_mul]⟩
  add_mem' := by
    rintro f f' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', by rw [map_add, add_mul, hg, hg', map_add, mul_add]⟩
  algebraMap_mem' r :=
    ⟨algebraMap k _ r, by rw [AlgHom.commutes]; exact Algebra.commutes r _⟩

/-- Membership in `regular φ c`. -/
theorem mem_regular {φ : Λ →+ ℤ} {c : Λ} {f : QuantumTorus k t ω} :
    f ∈ regular t ω φ c ↔ ∃ g, torusToHahn t ω φ f * hahnDilog t ω φ c =
      hahnDilog t ω φ c * torusToHahn t ω φ g :=
  Iff.rfl

section Homogeneous

variable {φ δ : Λ →+ ℤ} {c : Λ}

/-- The coefficients of the dilogarithm of `e c` are multiples of powers of `e c`. -/
theorem coeff_hahnDilog_mem_span (hc : 0 < φ c) (n : ℤ) :
    ∃ (r : k) (m : ℕ), (hahnDilog t ω φ c).coeff n = r • QuantumTorus.e t ω c ^ m := by
  rcases lt_or_ge n 0 with hn | hn
  · refine ⟨0, 0, ?_⟩
    rw [hahnDilog, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, zero_smul]
    rintro ⟨j, hj⟩
    simp only [Nat.castOrderEmbedding_apply] at hj
    omega
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [coeff_hahnDilog hc]
    split_ifs
    · exact ⟨_, _, rfl⟩
    · exact ⟨0, 0, by rw [zero_smul]⟩

/-- Multiples of powers of `e c` have degree `0` when `c` has. -/
theorem torusToHahn_smul_pow (hδ : δ c = 0) (r : k) (m : ℕ) :
    torusToHahn t ω δ (r • QuantumTorus.e t ω c ^ m) =
      HahnSeries.single 0 (r • QuantumTorus.e t ω c ^ m) := by
  have h : hahnMono t ω δ c ^ m = HahnSeries.single 0 (QuantumTorus.e t ω c ^ m) := by
    rw [hahnMono, hδ, HahnSeries.single_pow, smul_zero]
  rw [map_smul, map_pow, torusToHahn_e, h]
  ext n
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single, smul_ite, smul_zero]

/-- Taking the part of degree `n` commutes with multiplication by the dilogarithm on the right. -/
theorem coeff_mul_hahnDilog (hc : 0 < φ c) (hδ : δ c = 0) (f : QuantumTorus k t ω) (n N : ℤ) :
    (torusToHahn t ω φ ((torusToHahn t ω δ f).coeff n) * hahnDilog t ω φ c).coeff N =
      (torusToHahn t ω δ ((torusToHahn t ω φ f * hahnDilog t ω φ c).coeff N)).coeff n := by
  have hf : f ∈ Submodule.span k (Set.range (QuantumTorus.e t ω)) := by
    rw [QuantumTorus.span_e]
    trivial
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    obtain ⟨r, m, h⟩ := coeff_hahnDilog_mem_span (t := t) (ω := ω) hc (N - φ a)
    rw [torusToHahn_e, torusToHahn_e, hahnMono, hahnMono, HahnSeries.coeff_single_mul, h, map_mul,
      torusToHahn_smul_pow hδ, torusToHahn_e, hahnMono, HahnSeries.single_mul_single, add_zero,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs
    · rw [torusToHahn_e, hahnMono, HahnSeries.coeff_single_mul, h]
    · simp
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, add_mul, HahnSeries.coeff_add, hv, hw]
  | smul r v _ hv => simp only [map_smul, smul_mul_assoc, HahnSeries.coeff_smul, hv]

/-- Taking the part of degree `n` commutes with multiplication by the dilogarithm on the left. -/
theorem coeff_hahnDilog_mul (hc : 0 < φ c) (hδ : δ c = 0) (f : QuantumTorus k t ω) (n N : ℤ) :
    (hahnDilog t ω φ c * torusToHahn t ω φ ((torusToHahn t ω δ f).coeff n)).coeff N =
      (torusToHahn t ω δ ((hahnDilog t ω φ c * torusToHahn t ω φ f).coeff N)).coeff n := by
  have hf : f ∈ Submodule.span k (Set.range (QuantumTorus.e t ω)) := by
    rw [QuantumTorus.span_e]
    trivial
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    obtain ⟨r, m, h⟩ := coeff_hahnDilog_mem_span (t := t) (ω := ω) hc (N - φ a)
    rw [torusToHahn_e, torusToHahn_e, hahnMono, hahnMono, HahnSeries.coeff_mul_single, h, map_mul,
      torusToHahn_smul_pow hδ, torusToHahn_e, hahnMono, HahnSeries.single_mul_single, zero_add,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs
    · rw [torusToHahn_e, hahnMono, HahnSeries.coeff_mul_single, h]
    · simp
  | zero => simp
  | add v w _ _ hv hw => simp only [map_add, mul_add, HahnSeries.coeff_add, hv, hw]
  | smul r v _ hv => simp only [map_smul, mul_smul_comm, HahnSeries.coeff_smul, hv]

/-- The subalgebra `regular φ c` contains the homogeneous parts of its elements for every grading
in which `c` has degree `0`. -/
theorem coeff_mem_regular (hc : 0 < φ c) (hδ : δ c = 0) {f : QuantumTorus k t ω}
    (hf : f ∈ regular t ω φ c) (n : ℤ) : (torusToHahn t ω δ f).coeff n ∈ regular t ω φ c := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨(torusToHahn t ω δ g).coeff n, ?_⟩
  ext N
  rw [coeff_mul_hahnDilog hc hδ, hg, coeff_hahnDilog_mul hc hδ]

/-- An element is the sum of its homogeneous parts, so it lies in every subspace with them. -/
theorem mem_of_coeff_mem (δ : Λ →+ ℤ) (U : Submodule k (QuantumTorus k t ω))
    {f : QuantumTorus k t ω} (h : ∀ n, (torusToHahn t ω δ f).coeff n ∈ U) : f ∈ U := by
  classical
  set b := QuantumTorus.basis t ω
  have hf : f = ∑ a ∈ (b.repr f).support, b.repr f a • QuantumTorus.e t ω a := by
    conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun a _ => by rw [QuantumTorus.basis_apply]
  have hpart : ∀ n, (torusToHahn t ω δ f).coeff n =
      ∑ a ∈ (b.repr f).support with δ a = n, b.repr f a • QuantumTorus.e t ω a := by
    intro n
    conv_lhs => rw [hf]
    rw [map_sum, HahnSeries.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, HahnSeries.coeff_smul, torusToHahn_e, hahnMono]
    by_cases h : δ a = n
    · rw [if_pos h, h, HahnSeries.coeff_single_same]
    · rw [if_neg h, HahnSeries.coeff_single_of_ne (Ne.symm h), smul_zero]
  have hsum : f = ∑ n ∈ (b.repr f).support.image δ, (torusToHahn t ω δ f).coeff n := by
    conv_lhs => rw [hf]
    simp only [hpart]
    exact (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem δ ha) _).symm
  rw [hsum]
  exact sum_mem fun n _ => h n

end Homogeneous

section Conjugation

variable {φ δ : Λ →+ ℤ} {c u : Λ}

/-- The coefficients of a power series and those of its Hahn series lie in the same subalgebras. -/
theorem coeff_ofPowerSeries_mem {A : Type*} [Ring A] [Algebra k A] (U : Subalgebra k A)
    {x : PowerSeries A} (hx : ∀ n, PowerSeries.coeff n x ∈ U) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ A x).coeff n ∈ U := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    · exact zero_mem U
    · rintro ⟨j, hj⟩
      simp only [Nat.castOrderEmbedding_apply] at hj
      omega
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    exact hx m

/-- The inverse of a power series with constant coefficient `1` has its coefficients in every
subalgebra that contains those of the series. -/
theorem coeff_invOfUnit_mem {A : Type*} [Ring A] [Algebra k A] (U : Subalgebra k A)
    {x : PowerSeries A} (hx : ∀ n, PowerSeries.coeff n x ∈ U) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit x 1) ∈ U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs
    · exact one_mem U
    · rw [inv_one, Units.val_one, neg_one_mul]
      refine neg_mem (sum_mem fun p _ => ?_)
      split_ifs with h
      · exact mul_mem (hx _) (ih _ h)
      · exact zero_mem U

/-- The dilogarithm of a monomial of a subalgebra and its inverse have their coefficients in the
subalgebra. -/
theorem exists_unit_hahnDilog (hu : 0 < δ u) {U : Subalgebra k (QuantumTorus k t ω)}
    (h : QuantumTorus.e t ω u ∈ U) :
    ∃ W : (HahnSeries ℤ (QuantumTorus k t ω))ˣ, W.val = hahnDilog t ω δ u ∧
      (∀ n, W.val.coeff n ∈ U) ∧ ∀ n, (W⁻¹).val.coeff n ∈ U := by
  set P := dilog ((t : k) ^ 2) (gradedMonomial t ω δ u) with hP
  have h1 : PowerSeries.constantCoeff P = 1 := constantCoeff_dilog _
  have hcoeff : ∀ n, PowerSeries.coeff n P ∈ U := fun n => by
    rw [hP, gradedMonomial, coeff_dilog_monomial _ (by omega)]
    split_ifs
    · exact U.smul_mem (pow_mem h _) _
    · exact zero_mem U
  have hPinv : P * PowerSeries.invOfUnit P 1 = 1 := PowerSeries.mul_invOfUnit P 1 h1
  have hinvP : PowerSeries.invOfUnit P 1 * P = 1 := PowerSeries.invOfUnit_mul P 1 h1
  exact ⟨⟨HahnSeries.ofPowerSeries ℤ _ P, HahnSeries.ofPowerSeries ℤ _ (PowerSeries.invOfUnit P 1),
    by rw [← map_mul, hPinv, map_one], by rw [← map_mul, hinvP, map_one]⟩, rfl,
    coeff_ofPowerSeries_mem U hcoeff, coeff_ofPowerSeries_mem U (coeff_invOfUnit_mem U hcoeff)⟩

/-- Products of series with coefficients in a subalgebra. -/
theorem coeff_mul_mem {A : Type*} [Ring A] [Algebra k A] (U : Subalgebra k A)
    {x y : HahnSeries ℤ A} (hx : ∀ n, x.coeff n ∈ U) (hy : ∀ n, y.coeff n ∈ U) (n : ℤ) :
    (x * y).coeff n ∈ U := by
  rw [HahnSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hx _) (hy _)

/-- **Conjugation respects regularity.** If `e u` lies in `regular φ c`, two elements of the quantum
torus that are conjugate under the dilogarithm of `e u` lie in `regular φ c` together. The
dilogarithm is taken in the completion along a grading in which `u` has positive degree and `c` has
degree `0`. -/
theorem mem_regular_iff_of_conj (hc : 0 < φ c) (hδc : δ c = 0) (hδu : 0 < δ u)
    (hu : QuantumTorus.e t ω u ∈ regular t ω φ c) {f g : QuantumTorus k t ω}
    (h : torusToHahn t ω δ f * hahnDilog t ω δ u = hahnDilog t ω δ u * torusToHahn t ω δ g) :
    f ∈ regular t ω φ c ↔ g ∈ regular t ω φ c := by
  obtain ⟨W, hW, hcoeff, hinv⟩ := exists_unit_hahnDilog hδu hu
  rw [← hW] at h
  constructor
  · intro hf
    refine mem_of_coeff_mem δ (Subalgebra.toSubmodule (regular t ω φ c)) fun n => ?_
    rw [show torusToHahn t ω δ g = (W⁻¹).val * (torusToHahn t ω δ f * W.val) by
      rw [h, Units.inv_mul_cancel_left]]
    exact coeff_mul_mem _ hinv (coeff_mul_mem _ (coeff_mem_regular hc hδc hf) hcoeff) n
  · intro hg
    refine mem_of_coeff_mem δ (Subalgebra.toSubmodule (regular t ω φ c)) fun n => ?_
    rw [show torusToHahn t ω δ f = W.val * torusToHahn t ω δ g * (W⁻¹).val by
      rw [← h, Units.mul_inv_cancel_right]]
    exact coeff_mul_mem _ (coeff_mul_mem _ hcoeff (coeff_mem_regular hc hδc hg)) hinv n

end Conjugation

section Elements

variable {φ : Λ →+ ℤ} {c : Λ}

/-- A monomial whose form with `c` is even and nonnegative is regular. -/
theorem e_mem_regular (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) (hc : 0 < φ c) {a : Λ} {m : ℕ}
    (h : ω a c = 2 * m) : QuantumTorus.e t ω a ∈ regular t ω φ c := by
  obtain ⟨hu, he⟩ := hahnDilog_mul_hahnMono_nonpos hω hq hc (a := a) (m := m) (by rw [hω a c, h])
  have hcc : ω c c = 0 := by
    have := hω c c
    omega
  have hcomm : Commute (hahnDilog t ω φ c) (hahnMono t ω φ c) := by
    have h0 := hahnDilog_mul_hahnMono_nonneg hω hq hc (a := c) (m := 0) (by rw [hcc]; simp)
    simpa [Commute, SemiconjBy] using h0
  set P := ((List.range m).map fun r =>
    1 + (((t : k) ^ 2)⁻¹) ^ (2 * r + 1) • hahnMono t ω φ c).prod with hP
  have hPcomm : Commute (hahnDilog t ω φ c) P := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
    exact (Commute.one_right _).add_right (hcomm.smul_right _)
  obtain ⟨G, hG⟩ : ∃ G, torusToHahn t ω φ G = P := by
    refine ⟨((List.range m).map fun r =>
      1 + (((t : k) ^ 2)⁻¹) ^ (2 * r + 1) • QuantumTorus.e t ω c).prod, ?_⟩
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
    rw [Function.comp_apply, map_add, map_one, map_smul, torusToHahn_e]
  refine ⟨QuantumTorus.e t ω a * G, ?_⟩
  rw [map_mul, hG, torusToHahn_e, ← mul_assoc, he, mul_assoc, hPcomm.eq, ← mul_assoc,
    mul_assoc _ _ P, Ring.inverse_mul_cancel _ hu, mul_one]

/-- A monomial whose form with `c` is `-2` is regular together with its neighbour. -/
theorem e_add_e_mem_regular (hω : ∀ a b, ω b a = -ω a b)
    (hq : ∀ m : ℕ, 0 < m → ((t : k) ^ 2) ^ (2 * m) ≠ 1) (hc : 0 < φ c) {a : Λ}
    (h : ω a c = -2) : QuantumTorus.e t ω a + QuantumTorus.e t ω (a + c) ∈ regular t ω φ c := by
  refine ⟨QuantumTorus.e t ω a, ?_⟩
  have he := hahnDilog_mul_hahnMono_nonneg hω hq hc (a := a) (m := 1) (by rw [hω a c, h]; norm_num)
  have h1 : (t : k) ^ 2 * ((t ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    simp
  rw [map_add, torusToHahn_e, torusToHahn_e, he]
  simp only [List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_zero, zero_add, pow_one, mul_add, mul_smul_comm, hahnMono_mul, smul_smul, h, h1, one_smul]

variable {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ} {φ' : Λ' →+ ℤ}

/-- Maps of quantum tori preserve regularity. -/
theorem map_mem_regular (M : Λ →+ Λ') (hM : ∀ a b, ω' (M a) (M b) = ω a b)
    (hφ : ∀ a, φ' (M a) = φ a) (hc : 0 < φ c) {f : QuantumTorus k t ω}
    (hf : f ∈ regular t ω φ c) : QuantumTorus.map M hM f ∈ regular t ω' φ' (M c) := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨QuantumTorus.map M hM g, ?_⟩
  have h := congrArg (hahnMapRingHom (QuantumTorus.map (q := t) M hM).toRingHom) hg
  rwa [map_mul, map_mul, hahnMapRingHom_torusToHahn M hM hφ, hahnMapRingHom_torusToHahn M hM hφ,
    hahnMapRingHom_hahnDilog M hM hφ hc] at h

/-- A map of quantum tori with a left inverse preserves and reflects regularity. -/
theorem map_mem_regular_iff (M : Λ →+ Λ') (N : Λ' →+ Λ) (hM : ∀ a b, ω' (M a) (M b) = ω a b)
    (hN : ∀ a b, ω (N a) (N b) = ω' a b) (hNM : ∀ a, N (M a) = a) (hφ : ∀ a, φ' (M a) = φ a)
    (hφ' : ∀ a, φ (N a) = φ' a) (hc : 0 < φ c) {f : QuantumTorus k t ω} :
    QuantumTorus.map M hM f ∈ regular t ω' φ' (M c) ↔ f ∈ regular t ω φ c := by
  refine ⟨fun h => ?_, map_mem_regular M hM hφ hc⟩
  have hcomp : (QuantumTorus.map (q := t) N hN).comp (QuantumTorus.map M hM) = AlgHom.id k _ :=
    QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, QuantumTorus.map_e, QuantumTorus.map_e, hNM, AlgHom.id_apply]
  have h' := map_mem_regular N hN hφ' (hφ c ▸ hc) h
  have hf := AlgHom.congr_fun hcomp f
  rw [AlgHom.comp_apply, AlgHom.id_apply] at hf
  rwa [hf, hNM] at h'

end Elements

end FurtherNotions.ClusterLaurent
