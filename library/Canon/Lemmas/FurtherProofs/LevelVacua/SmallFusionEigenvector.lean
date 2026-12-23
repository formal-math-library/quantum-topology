/-
The quantum dimensions are an eigenvector of the small fusion matrices.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.FusionAlternation
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusion
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights

/-!
# The quantum dimensions and the small fusion matrices

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  The products of sines
`∏ β > 0, sin (π (β, y + ρ) / (k + h^∨))`, for the labels `y` of level `k`, are proportional to the
quantum dimensions.  They are an eigenvector of the fusion matrix of a minuscule weight
(`FurtherProofs.LevelVacua.exists_minusculeFusion_mul_sinWeylProduct`) and of that of the highest
short root (`FurtherProofs.LevelVacua.exists_shortRootFusion_mul_sinWeylProduct`).
-/

open QuantumGroup QuantumGroup.CartanDatum Verlinde Verlinde.AlcoveComplex

namespace FurtherProofs.LevelVacua

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- A matrix of integers that has the alternants of `ρ` as an eigenvector has the products of
sines as an eigenvector. -/
theorem exists_sum_mul_sinWeylProduct (hC : C.IsSimple) {A : Matrix (Label C k) (Label C k) ℤ}
    {c : ℂ} (h : ∀ x : Label C k,
      ∑ y, (A x y : ℂ) * alternant C (k + C.dualCoxeterNumber) (y + C.rho) C.rho =
        c * alternant C (k + C.dualCoxeterNumber) (x + C.rho) C.rho) :
    ∃ c : ℝ, ∀ x, ∑ y, (A x y : ℝ) *
        C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (y.1 + C.rho) =
      c * C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x.1 + C.rho) := by
  refine ⟨c.re, fun x => ?_⟩
  have hk : 0 < k + C.dualCoxeterNumber := Nat.add_pos_right k (Nat.succ_pos _)
  have hI : (2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hs (y : Label C k) : alternant C (k + C.dualCoxeterNumber) (y + C.rho) C.rho =
      (2 * Complex.I) ^ hC.1.finite_positiveRoots.toFinset.card *
        (C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (y + C.rho) : ℂ) := by
    rw [alternant_comm, alternant_rho_eq_sinWeylProduct hC hk]
  have h1 := h x
  simp only [hs, mul_left_comm _ ((2 * Complex.I) ^ _), ← Finset.mul_sum] at h1
  have h2 := congrArg Complex.re (mul_left_cancel₀ hI h1)
  simp only [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re, Complex.re_mul_ofReal] at h2
  exact h2

/-- The sum over the labels next to a label. -/
theorem sum_alternant_label (hC : C.IsSimple) {S : Finset (I → ℤ)}
    (hS : ∀ w ∈ C.weylGroup, ∀ ν ∈ S, w ν ∈ S)
    (hwall : ∀ ν ∈ S, ∀ i : Option I, ν ≠ -C.toWeight (wallRoot C i) →
      -1 ≤ C.corootPairing (wallRoot C i) ν) (x : Label C k) :
    ∑ y : Label C k, (if y.1 - x.1 ∈ S then 1 else 0 : ℂ) *
        alternant C (k + C.dualCoxeterNumber) (y + C.rho) C.rho =
      (∑ ν ∈ S, character C (k + C.dualCoxeterNumber) ν C.rho +
        (Finset.univ.filter fun i : Option I => -C.toWeight (wallRoot C i) ∈ S ∧
          wallValue C (k + C.dualCoxeterNumber : ℕ) i (x + C.rho) = 1).card) *
        alternant C (k + C.dualCoxeterNumber) (x + C.rho) C.rho := by
  rw [← sum_alternant_levelWeights hC hS hwall x.2, Finset.sum_filter,
    Finset.sum_coe_sort (levelWeights C k) fun y => (if y - x.1 ∈ S then 1 else 0 : ℂ) *
      alternant C (k + C.dualCoxeterNumber) (y + C.rho) C.rho]
  exact Finset.sum_congr rfl fun y _ => by rw [ite_mul, one_mul, zero_mul]

/-- The quantum dimensions are an eigenvector of the fusion matrix of a minuscule weight. -/
theorem exists_minusculeFusion_mul_sinWeylProduct (hC : C.IsSimple) {ω : I → ℤ}
    (hω : C.IsDominant ω) (h1 : C.corootPairing C.highestShortRoot ω = 1) :
    ∃ c : ℝ, ∀ x, ∑ y, (minusculeFusion C k ω x y : ℝ) *
        C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (y.1 + C.rho) =
      c * C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x.1 + C.rho) := by
  classical
  have := hC.1.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  let S : Finset (I → ℤ) :=
    Finset.univ.image fun w : C.weylGroup => (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ω
  have hmem (ν : I → ℤ) : ν ∈ S ↔ ∃ w ∈ C.weylGroup, ν = w ω := by
    simp [S, eq_comm]
  have hS : ∀ w ∈ C.weylGroup, ∀ ν ∈ S, w ν ∈ S := fun w hw ν hν => by
    obtain ⟨v, hv, rfl⟩ := (hmem ν).1 hν
    exact (hmem _).2 ⟨w * v, mul_mem hw hv, rfl⟩
  have hwall (ν) (hν : ν ∈ S) (i : Option I) : -1 ≤ C.corootPairing (wallRoot C i) ν := by
    obtain ⟨v, hv, rfl⟩ := (hmem ν).1 hν
    have h := hC.corootPairing_apply_le_highestShortRoot hω hv (neg_mem_roots (wallRoot_mem hC i))
    rw [C.corootPairing_neg_of_mem_roots (wallRoot_mem hC i), h1] at h
    omega
  refine exists_sum_mul_sinWeylProduct hC
    (c := ∑ ν ∈ S, character C (k + C.dualCoxeterNumber) ν C.rho) fun x => ?_
  have h := sum_alternant_label hC hS (fun ν hν i _ => hwall ν hν i) x
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => ?_), Nat.cast_zero,
    add_zero] at h
  · rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [minusculeFusion, hmem, Int.cast_ite, Int.cast_one, Int.cast_zero]
  · have h2 := hwall _ hi.1 i
    rw [corootPairing_neg_toWeight_wallRoot hC] at h2
    omega

/-- The quantum dimensions are an eigenvector of the fusion matrix of the highest short root. -/
theorem exists_shortRootFusion_mul_sinWeylProduct (hC : C.IsSimple) :
    ∃ c : ℝ, ∀ x, ∑ y, (shortRootFusion C k x y : ℝ) *
        C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (y.1 + C.rho) =
      c * C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x.1 + C.rho) := by
  classical
  have hfin : C.shortRoots.Finite := hC.1.finite_roots.subset fun β hβ => hβ.1
  let S : Finset (I → ℤ) := hfin.toFinset.image C.toWeight
  have hmem (ν : I → ℤ) : ν ∈ S ↔ ∃ β ∈ C.shortRoots, ν = C.toWeight β := by
    simp [S, eq_comm]
  have hmem' (β : I → ℤ) : C.toWeight β ∈ S ↔ β ∈ C.shortRoots :=
    (hmem _).trans ⟨fun ⟨γ, hγ, h⟩ => hC.1.toWeight_injective h ▸ hγ, fun h => ⟨β, h, rfl⟩⟩
  have hS : ∀ w ∈ C.weylGroup, ∀ ν ∈ S, w ν ∈ S := fun w hw => by
    refine C.weylGroup_induction (p := fun w => ∀ ν ∈ S, w ν ∈ S) (fun ν h => h)
      (fun i w _ ih ν hν => ?_) hw
    obtain ⟨β, hβ, h⟩ := (hmem _).1 (ih ν hν)
    rw [LinearEquiv.mul_apply, h, simpleReflectionEquiv_apply, ← toWeight_rootReflection, hmem']
    exact C.rootReflection_mem_shortRoots i hβ
  have hwall (ν) (hν : ν ∈ S) (i : Option I) (hne : ν ≠ -C.toWeight (wallRoot C i)) :
      -1 ≤ C.corootPairing (wallRoot C i) ν := by
    obtain ⟨β, hβ, rfl⟩ := (hmem ν).1 hν
    exact neg_one_le_corootPairing_toWeight hC.1 hβ (wallRoot_mem hC i) fun h =>
      hne (by rw [h, toWeight_neg])
  refine exists_sum_mul_sinWeylProduct hC
    (c := ∑ ν ∈ S, character C (k + C.dualCoxeterNumber) ν C.rho +
      (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card) fun x => ?_
  have h := sum_alternant_label hC hS hwall x
  set n := (Finset.univ.filter fun i : Option I => -C.toWeight (wallRoot C i) ∈ S ∧
    wallValue C (k + C.dualCoxeterNumber : ℕ) i (x + C.rho) = 1).card
  -- the entry on the diagonal
  have hdiag : shortRootFusion C k x x =
      (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card - n := by
    have hρ := wallValue_rho (C := C) none
    have hnone : wallValue C (k + C.dualCoxeterNumber : ℕ) none (x + C.rho) = 1 ↔
        C.corootPairing C.highestRoot x.1 = k := by
      rw [wallValue, C.corootPairing_add_of_mem_roots (highestRoot_mem hC)]
      rw [wallValue] at hρ
      push_cast
      omega
    have hsome (i : I) : wallValue C (k + C.dualCoxeterNumber : ℕ) (some i) (x + C.rho) = 1 ↔
        x.1 i = 0 :=
      add_eq_right
    have hn : (n : ℤ) = (if C.highestRoot ∈ C.shortRoots ∧
        C.corootPairing C.highestRoot x.1 = k then 1 else 0) +
        (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0).card := by
      simp only [n, Finset.card_filter, Fintype.sum_option, ← toWeight_neg, hmem', hnone, hsome,
        wallRoot, neg_mem_shortRoots]
      push_cast
      rfl
    rw [hn, shortRootFusion, if_pos rfl, ← Finset.filter_filter, ← Finset.filter_filter,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i =>
        Pi.single i 1 ∈ C.shortRoots) fun i => x.1 i = 0]
    push_cast
    ring
  have h0 : (0 : I → ℤ) ∉ S := fun h => by
    obtain ⟨β, hβ, h⟩ := (hmem 0).1 h
    exact ne_zero_of_mem_roots hβ.1 (hC.1.toWeight_injective (h.symm.trans C.toWeight_zero.symm))
  have hrow (y : Label C k) : (shortRootFusion C k x y : ℂ) =
      (if y.1 - x.1 ∈ S then 1 else 0) + if y = x then
        (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card - (n : ℂ) else 0 := by
    by_cases hy : y = x
    · rw [hy, sub_self, if_neg h0, if_pos rfl, zero_add, hdiag]
      push_cast
      rfl
    · rw [if_neg hy, add_zero, shortRootFusion, if_neg hy]
      simp only [hmem, Int.cast_ite, Int.cast_one, Int.cast_zero]
  simp only [hrow, add_mul, Finset.sum_add_distrib] at h ⊢
  rw [h]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The quantum dimensions are an eigenvector of the small fusion matrices.** -/
theorem exists_smallFusion_mul_sinWeylProduct (hC : C.IsSimple)
    {A : Matrix (Label C k) (Label C k) ℤ} (hA : A ∈ smallFusion C k) :
    ∃ c : ℝ, ∀ x, ∑ y, (A x y : ℝ) *
        C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (y.1 + C.rho) =
      c * C.sinWeylProduct (C.lacingNumber * (k + C.dualCoxeterNumber)) (x.1 + C.rho) := by
  rcases hA with ⟨i, hi, -, rfl⟩ | ⟨-, rfl⟩
  · refine exists_minusculeFusion_mul_sinWeylProduct hC (fun j => ?_) hi
    rw [Pi.single_apply]
    split_ifs <;> simp
  · exact exists_shortRootFusion_mul_sinWeylProduct hC

end FurtherProofs.LevelVacua
