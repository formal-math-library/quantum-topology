/-
The linear map of the hat mapping cone of a surgery formula, on all structures at once.
-/
import Canon.Lemmas.KnotFloer.HatCone.Truncation
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.DFinsupp.Submonoid
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The map of a hat mapping cone

For functionals `f n`, `g n` on spaces `W n` indexed by the integers, the map `coneMap p f g`
sends `a` in `W n` to `f n a` at the label `n` plus `g n a` at the label `n + p`. With
`W n = H_*(Â_⌊n / q⌋)` it is the map of the surgery formula for the coefficient `p / q`, on all
structures at once.

## Main results

* `KnotFloer.HatCone.coneMap_apply`
* `KnotFloer.HatCone.finrank_window`
* `KnotFloer.HatCone.finrank_coneMap`, `KnotFloer.HatCone.finite_coneMap`
-/

noncomputable section

open Module

namespace KnotFloer.HatCone

variable {k : Type*} [Field k] {W : ℤ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module k (W n)]

/-- The map which sends `a` at the label `n` to `f n a` at `n` plus `g n a` at `n + p`. -/
def coneMap (p : ℤ) (f g : ∀ n, W n →ₗ[k] k) : (Π₀ n, W n) →ₗ[k] (ℤ →₀ k) :=
  DFinsupp.lsum ℕ fun n => Finsupp.lsingle n ∘ₗ f n + Finsupp.lsingle (n + p) ∘ₗ g n

variable {p : ℤ} {f g : ∀ n, W n →ₗ[k] k}

/-- The map on one summand. -/
theorem coneMap_single (n : ℤ) (a : W n) :
    coneMap p f g (DFinsupp.single n a) =
      Finsupp.single n (f n a) + Finsupp.single (n + p) (g n a) := by
  simp [coneMap]

/-- The coefficient of the image at a label. -/
theorem coneMap_apply (a : Π₀ n, W n) (m : ℤ) :
    coneMap p f g a m = f m (a m) + g (m - p) (a (m - p)) := by
  induction a using DFinsupp.induction with
  | h0 => simp
  | ha n x a _ _ ih =>
    rw [map_add, Finsupp.add_apply, ih, coneMap_single, DFinsupp.add_apply, DFinsupp.add_apply,
      map_add, map_add, Finsupp.add_apply]
    have h1 : Finsupp.single n (f n x) m = f m (DFinsupp.single n x m) := by
      rcases eq_or_ne n m with rfl | h
      · simp
      · simp [Finsupp.single_eq_of_ne' h, DFinsupp.single_eq_of_ne h.symm]
    have h2 : Finsupp.single (n + p) (g n x) m = g (m - p) (DFinsupp.single n x (m - p)) := by
      rcases eq_or_ne n (m - p) with rfl | h
      · simp
      · simp [Finsupp.single_eq_of_ne' (show n + p ≠ m by omega), DFinsupp.single_eq_of_ne h.symm]
    rw [h1, h2]
    abel

variable (k W) in
/-- The elements supported on a finite set of labels. -/
def window (I : Finset ℤ) : Submodule k (Π₀ n, W n) where
  carrier := {a | ∀ n ∉ I, a n = 0}
  add_mem' := fun ha hb n hn => by simp [ha n hn, hb n hn]
  zero_mem' := fun n _ => rfl
  smul_mem' := fun c a ha n hn => by simp [ha n hn]

/-- Membership of the window. -/
theorem mem_window {I : Finset ℤ} {a : Π₀ n, W n} : a ∈ window k W I ↔ ∀ n ∉ I, a n = 0 :=
  Iff.rfl

variable (k W) in
/-- The window is the product of the spaces at its labels. -/
def windowEquiv (I : Finset ℤ) : window k W I ≃ₗ[k] ((n : I) → W n) where
  toFun a n := a.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨DFinsupp.mk (β := W) I x, fun n hn => DFinsupp.mk_of_notMem hn⟩
  left_inv a := Subtype.ext <| DFinsupp.ext fun n => by
    by_cases hn : n ∈ I
    · show DFinsupp.mk (β := W) I (fun n => a.1 n) n = a.1 n
      exact DFinsupp.mk_of_mem hn
    · show DFinsupp.mk (β := W) I (fun n => a.1 n) n = a.1 n
      exact (DFinsupp.mk_of_notMem hn).trans (a.2 n hn).symm
  right_inv x := funext fun n => DFinsupp.mk_of_mem n.2

instance [∀ n, FiniteDimensional k (W n)] (I : Finset ℤ) : FiniteDimensional k (window k W I) :=
  (windowEquiv k W I).symm.finiteDimensional

/-- The dimension of the window. -/
theorem finrank_window [∀ n, FiniteDimensional k (W n)] (I : Finset ℤ) :
    finrank k (window k W I) = ∑ n ∈ I, finrank k (W n) := by
  rw [(windowEquiv k W I).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_coe_sort I fun n => finrank k (W n)]

/-- The dimension of the finitely supported functions on a finite set of labels. -/
theorem finrank_supported (J : Finset ℤ) :
    finrank k (Finsupp.supported k k (J : Set ℤ)) = J.card := by
  rw [(Finsupp.supportedEquivFinsupp (R := k) (M := k) (J : Set ℤ)).finrank_eq,
    Module.finrank_finsupp_self]
  simp

section Window

variable [∀ n, FiniteDimensional k (W n)] {N : ℤ} (hN : |p| ≤ N)
  (hf : ∀ n, N ≤ n → Function.Bijective (f n)) (hg : ∀ n, n < -N → Function.Bijective (g n))
  (hf0 : ∀ n, n < -N + |p| → f n = 0) (hg0 : ∀ n, N - |p| ≤ n → g n = 0)

omit [∀ n, FiniteDimensional k (W n)] in
include hN hf hg hf0 hg0 in
/-- Suppose that outside the labels `[-N, N)` the map `f` alone is bijective above and `g` alone
below, and that in a margin of width `|p|` inside, `g` vanishes at the top and `f` at the bottom.
Then the map of the cone carries the window into the labels `[-N + p, N)`, reflects them, and is
onto modulo them. -/
theorem coneMap_window :
    window k W (Finset.Ico (-N) N) ≤
        (Finsupp.supported k k (Finset.Ico (-N + p) N : Set ℤ)).comap (coneMap p f g) ∧
      (Finsupp.supported k k (Finset.Ico (-N + p) N : Set ℤ)).comap (coneMap p f g) ≤
        window k W (Finset.Ico (-N) N) ∧
      LinearMap.range (coneMap p f g) ⊔
        Finsupp.supported k k (Finset.Ico (-N + p) N : Set ℤ) = ⊤ := by
  have hp := abs_le.1 hN
  have hp₁ := le_abs_self p
  have hp₂ := neg_abs_le p
  set J := Finset.Ico (-N + p) N with hJ
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [Submodule.mem_comap, Finsupp.mem_supported', SetLike.mem_coe, hJ, Finset.mem_Ico]
    intro m hm
    rw [coneMap_apply]
    rcases not_and_or.1 hm with h | h
    · rw [hf0 m (by omega), ha (m - p) (by simp only [Finset.mem_Ico]; omega)]
      simp
    · rw [hg0 (m - p) (by omega), ha m (by simp only [Finset.mem_Ico]; omega)]
      simp
  · intro a ha n hn
    simp only [Submodule.mem_comap, Finsupp.mem_supported', SetLike.mem_coe, hJ,
      Finset.mem_Ico] at ha
    rcases not_and_or.1 (mt Finset.mem_Ico.2 hn) with h | h
    · have h0 := ha (n + p) (by omega)
      rw [coneMap_apply, hf0 (n + p) (by omega), add_sub_cancel_right] at h0
      exact (hg n (by omega)).1 (by simpa using h0)
    · have h0 := ha n (by omega)
      rw [coneMap_apply, hg0 (n - p) (by omega)] at h0
      exact (hf n (by omega)).1 (by simpa using h0)
  · rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := k) (ι := ℤ)).span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, Finsupp.coe_basisSingleOne]
    by_cases hm : m ∈ J
    · exact Submodule.mem_sup_right (Finsupp.single_mem_supported k 1 hm)
    refine Submodule.mem_sup_left ?_
    simp only [hJ, Finset.mem_Ico] at hm
    rcases not_and_or.1 hm with h | h
    · obtain ⟨x, hx⟩ := (hg (m - p) (by omega)).2 1
      exact ⟨DFinsupp.single (m - p) x, by
        rw [coneMap_single, hf0 (m - p) (by omega), hx, sub_add_cancel]; simp⟩
    · obtain ⟨x, hx⟩ := (hf m (by omega)).2 1
      exact ⟨DFinsupp.single m x, by rw [coneMap_single, hg0 m (by omega), hx]; simp⟩

include hN hf hg hf0 hg0 in
/-- The kernel and the cokernel of such a cone are finite-dimensional. -/
theorem finite_coneMap :
    FiniteDimensional k (LinearMap.ker (coneMap p f g)) ∧
      FiniteDimensional k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap p f g)) := by
  obtain ⟨-, hinj, hsurj⟩ := coneMap_window hN hf hg hf0 hg0
  set J := Finset.Ico (-N + p) N
  have : FiniteDimensional k (Finsupp.supported k k (J : Set ℤ)) :=
    (Finsupp.supportedEquivFinsupp (R := k) (M := k) (J : Set ℤ)).symm.finiteDimensional
  refine ⟨Submodule.finiteDimensional_of_le (S₂ := window k W (Finset.Ico (-N) N)) fun a ha =>
    hinj (by simp [LinearMap.mem_ker.1 ha]), ?_⟩
  refine Module.Finite.of_surjective ((LinearMap.range (coneMap p f g)).mkQ ∘ₗ
    (Finsupp.supported k k (J : Set ℤ)).subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_mkQ_eq_top]
  exact hsurj

include hN hf hg hf0 hg0 in
/-- **The cone away from a window.**  The kernel of the map of such a cone exceeds its cokernel by
the dimension of the window minus `2 N - p`. -/
theorem finrank_coneMap :
    (finrank k (LinearMap.ker (coneMap p f g)) : ℤ) + (2 * N - p) =
      (∑ n ∈ Finset.Ico (-N) N, finrank k (W n) : ℕ) +
        finrank k ((ℤ →₀ k) ⧸ LinearMap.range (coneMap p f g)) := by
  have hp := abs_le.1 hN
  obtain ⟨hmap, hinj, hsurj⟩ := coneMap_window hN hf hg hf0 hg0
  set J := Finset.Ico (-N + p) N with hJ
  have : FiniteDimensional k (Finsupp.supported k k (J : Set ℤ)) :=
    (Finsupp.supportedEquivFinsupp (R := k) (M := k) (J : Set ℤ)).symm.finiteDimensional
  have key := (coneMap p f g).finrank_ker_add_finrank_eq_of_bijective_quotient
    (window k W (Finset.Ico (-N) N)) (Finsupp.supported k k (J : Set ℤ)) hmap hinj hsurj
  rw [finrank_window, finrank_supported] at key
  have hJc : (J.card : ℤ) = 2 * N - p := by
    rw [hJ, Int.card_Ico]; omega
  rw [← hJc]
  exact_mod_cast key

end Window

end KnotFloer.HatCone
