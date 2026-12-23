/-
Cones of two families of maps into cyclically labelled copies of one complex.
-/
import Canon.KnotFloer.MappingCone
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cyclic cones

The cone of the second map of a surgery triangle has `N` complexes with labels in an interval
`[a, a + N)` and `m` copies of one complex with labels modulo `m`, each of the first mapping to
the copy of its label by `v` and to that of the label moved by `step` by `h`.  Where `v` or `h`
vanishes and the other is bijective on homology the labels can be dropped: that part is closed
and acyclic.

## Main definitions

* `KnotFloer.SurgeryFormula.CyclicCone`: the data; `CyclicCone.IsLawful`: the laws.

## Main results

* `CyclicCone.IsLawful.sum_read`: a chain is the sum of its components.
* `CyclicCone.IsLawful.exists_far_boundary`: the far part is acyclic.
-/

noncomputable section

open Finsupp

namespace KnotFloer.SurgeryFormula

/-- The data of a cyclic cone on the basis `X`: the complexes on `α k`, the copies of the complex
on `β`, their places, the two families of maps and the total differential, variable and grading. -/
structure CyclicCone (X β : Type*) (α : ℤ → Type*) where
  /-- The total differential. -/
  δ : Module.End (ZMod 2) (X →₀ ZMod 2)
  /-- The total variable. -/
  U : Module.End (ZMod 2) (X →₀ ZMod 2)
  /-- The total grading. -/
  gr : X → ℤ
  /-- The first label. -/
  a : ℤ
  /-- The number of labels of the source. -/
  N : ℤ
  /-- The number of copies of the target. -/
  m : ℤ
  /-- The distance of the labels of the two targets. -/
  step : ℤ
  /-- The place of the complex with label `k`. -/
  placeA : ∀ k, α k → X
  /-- The place of the copy with label `t`. -/
  placeB : ℤ → β → X
  /-- The differentials of the sources. -/
  dA : ∀ k, Module.End (ZMod 2) (α k →₀ ZMod 2)
  /-- The variables of the sources. -/
  UA : ∀ k, Module.End (ZMod 2) (α k →₀ ZMod 2)
  /-- The differential of the target. -/
  dB : Module.End (ZMod 2) (β →₀ ZMod 2)
  /-- The variable of the target. -/
  UB : Module.End (ZMod 2) (β →₀ ZMod 2)
  /-- The maps to the copy of the same label. -/
  v : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)
  /-- The maps to the copy of the label moved by the step. -/
  h : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)

namespace CyclicCone

variable {X β : Type*} {α : ℤ → Type*} (P : CyclicCone X β α)

/-- The inclusion of a source. -/
abbrev inclA (k : ℤ) : (α k →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (P.placeA k)

/-- The inclusion of a copy of the target. -/
abbrev inclB (t : ℤ) : (β →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) (P.placeB t)

/-- *The laws of a cyclic cone*: the places are a partition of the basis with the labels of the
target modulo `m`, and the total maps are those of the parts plus `v` and `h`. -/
structure IsLawful : Prop where
  /-- There is a copy of the target. -/
  pos : 0 < P.m
  /-- The labels of the sources exceed those of the target by the step. -/
  N_eq : P.N = P.m + P.step
  /-- The labels of the target count modulo `m`. -/
  periodic : ∀ t, P.placeB (t + P.m) = P.placeB t
  /-- The places of the sources are distinct. -/
  placeA_inj : ∀ k ∈ Set.Ico P.a (P.a + P.N), ∀ k' ∈ Set.Ico P.a (P.a + P.N), ∀ p p',
    P.placeA k p = P.placeA k' p' → k = k' ∧ HEq p p'
  /-- The places of the target are distinct modulo `m`. -/
  placeB_inj : ∀ t t' q q', P.placeB t q = P.placeB t' q' → P.m ∣ t - t' ∧ q = q'
  /-- Sources and targets have distinct places. -/
  placeA_ne_placeB : ∀ k ∈ Set.Ico P.a (P.a + P.N), ∀ t p q, P.placeA k p ≠ P.placeB t q
  /-- Every basis element has a place. -/
  exhaust : ∀ x, (∃ k ∈ Set.Ico P.a (P.a + P.N), ∃ p, P.placeA k p = x) ∨
    ∃ t q, P.placeB t q = x
  /-- The differential on a source. -/
  δ_inclA : ∀ k ∈ Set.Ico P.a (P.a + P.N), ∀ u, P.δ (P.inclA k u) =
    P.inclA k (P.dA k u) + P.inclB k (P.v k u) + P.inclB (k + P.step) (P.h k u)
  /-- The differential on a copy of the target. -/
  δ_inclB : ∀ t u, P.δ (P.inclB t u) = P.inclB t (P.dB u)
  /-- The variable on a source. -/
  U_inclA : ∀ k ∈ Set.Ico P.a (P.a + P.N), ∀ u, P.U (P.inclA k u) = P.inclA k (P.UA k u)
  /-- The variable on a copy of the target. -/
  U_inclB : ∀ t u, P.U (P.inclB t u) = P.inclB t (P.UB u)

open Classical in
/-- The component in a source. -/
def readA (k : ℤ) : (X →₀ ZMod 2) →ₗ[ZMod 2] (α k →₀ ZMod 2) :=
  if h : Function.Injective (P.placeA k) then lcomapDomain (P.placeA k) h else 0

open Classical in
/-- The component in a copy of the target. -/
def readB (t : ℤ) : (X →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2) :=
  if h : Function.Injective (P.placeB t) then lcomapDomain (P.placeB t) h else 0

variable {P} (L : P.IsLawful)
include L

/-- The places of one source are distinct. -/
theorem IsLawful.placeA_injective {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) :
    Function.Injective (P.placeA k) := fun p p' h =>
  eq_of_heq (L.placeA_inj k hk k hk p p' h).2

/-- The places of one copy are distinct. -/
theorem IsLawful.placeB_injective (t : ℤ) : Function.Injective (P.placeB t) := fun q q' h =>
  (L.placeB_inj t t q q' h).2

/-- The value of a component in a source. -/
theorem IsLawful.readA_apply {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) (z : X →₀ ZMod 2)
    (p : α k) : P.readA k z p = z (P.placeA k p) := by
  rw [readA, dif_pos (L.placeA_injective hk)]
  rfl

/-- The value of a component in a copy. -/
theorem IsLawful.readB_apply (t : ℤ) (z : X →₀ ZMod 2) (q : β) :
    P.readB t z q = z (P.placeB t q) := by
  rw [readB, dif_pos (L.placeB_injective t)]
  rfl

/-- Copies with labels congruent modulo `m` are the same. -/
theorem IsLawful.placeB_congr {t t' : ℤ} (h : P.m ∣ t - t') : P.placeB t = P.placeB t' := by
  obtain ⟨j, hj⟩ := h
  obtain rfl : t = t' + P.m * j := by omega
  clear hj
  induction j using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ j ih =>
    rw [show t' + P.m * ((j : ℤ) + 1) = t' + P.m * j + P.m by ring, L.periodic, ih]
  | pred j ih =>
    rw [← L.periodic, show t' + P.m * (-(j : ℤ) - 1) + P.m = t' + P.m * -(j : ℤ) by ring, ih]

/-- So are their inclusions. -/
theorem IsLawful.inclB_congr {t t' : ℤ} (h : P.m ∣ t - t') (u : β →₀ ZMod 2) :
    P.inclB t u = P.inclB t' u := by
  simp only [CyclicCone.inclB, L.placeB_congr h]

/-- The component of an included source. -/
theorem IsLawful.readA_inclA {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) (u : α k →₀ ZMod 2) :
    P.readA k (P.inclA k u) = u :=
  Finsupp.ext fun p =>
    (L.readA_apply hk _ p).trans (mapDomain_apply (L.placeA_injective hk) u p)

/-- Other sources have no component there. -/
theorem IsLawful.readA_inclA_of_ne {j k : ℤ} (hj : j ∈ Set.Ico P.a (P.a + P.N))
    (hk : k ∈ Set.Ico P.a (P.a + P.N)) (hne : j ≠ k) (u : α k →₀ ZMod 2) :
    P.readA j (P.inclA k u) = 0 :=
  Finsupp.ext fun p => (L.readA_apply hj _ p).trans <| mapDomain_of_notMem_range u _ <| by
    rintro ⟨p', hp'⟩
    exact hne (L.placeA_inj k hk j hj p' p hp').1.symm

/-- Copies of the target have no component in a source. -/
theorem IsLawful.readA_inclB {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) (t : ℤ)
    (u : β →₀ ZMod 2) : P.readA k (P.inclB t u) = 0 :=
  Finsupp.ext fun p => (L.readA_apply hk _ p).trans <| mapDomain_of_notMem_range u _ <| by
    rintro ⟨q, hq⟩
    exact L.placeA_ne_placeB k hk t p q hq.symm

/-- Sources have no component in a copy of the target. -/
theorem IsLawful.readB_inclA {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) (t : ℤ)
    (u : α k →₀ ZMod 2) : P.readB t (P.inclA k u) = 0 :=
  Finsupp.ext fun q => (L.readB_apply t _ q).trans <| mapDomain_of_notMem_range u _ <| by
    rintro ⟨p, hp⟩
    exact L.placeA_ne_placeB k hk t p q hp

open Classical in
/-- The component of an included copy. -/
theorem IsLawful.readB_inclB (t t' : ℤ) (u : β →₀ ZMod 2) :
    P.readB t (P.inclB t' u) = if P.m ∣ t - t' then u else 0 := by
  refine Finsupp.ext fun q => (L.readB_apply t _ q).trans ?_
  split_ifs with h
  · rw [L.placeB_congr h]
    exact mapDomain_apply (L.placeB_injective t') u q
  · refine mapDomain_of_notMem_range u _ ?_
    rintro ⟨q', hq'⟩
    exact h (L.placeB_inj t t' q q' hq'.symm).1

omit L in
/-- Two labels in one interval of length `m` are congruent only if equal. -/
theorem eq_of_dvd {t t' b : ℤ} (ht : b ≤ t) (ht' : t < b + P.m) (hs : b ≤ t')
    (hs' : t' < b + P.m) (h : P.m ∣ t - t') : t = t' := by
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

/-- **A chain is the sum of its components**, in any interval of `m` labels of the target. -/
theorem IsLawful.sum_read (b : ℤ) (z : X →₀ ZMod 2) :
    ∑ k ∈ Finset.Ico P.a (P.a + P.N), P.inclA k (P.readA k z) +
      ∑ t ∈ Finset.Ico b (b + P.m), P.inclB t (P.readB t z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y w hy hw =>
    simp only [map_add, Finset.sum_add_distrib]
    conv_rhs => rw [← hy, ← hw]
    abel
  | single x c =>
    rcases L.exhaust x with ⟨k, hk, p, rfl⟩ | ⟨t, q, rfl⟩
    · rw [show single (P.placeA k p) c = P.inclA k (single p c) by simp,
        Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨hk.1, hk.2⟩) fun j hj hne => by
          rw [L.readA_inclA_of_ne ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩ hk hne,
            map_zero],
        Finset.sum_eq_zero fun t _ => by rw [L.readB_inclA hk, map_zero],
        L.readA_inclA hk, add_zero]
    · classical
      have hm := L.pos
      set t' := b + (t - b) % P.m with ht'
      have h0 := Int.emod_nonneg (t - b) hm.ne'
      have h1 := Int.emod_lt_of_pos (t - b) hm
      have hdvd : P.m ∣ t' - t := ⟨-((t - b) / P.m), by
        have := Int.emod_add_mul_ediv (t - b) P.m
        rw [mul_neg]
        omega⟩
      rw [show single (P.placeB t q) c = P.inclB t (single q c) by simp,
        Finset.sum_eq_zero fun j hj => by
          rw [L.readA_inclB ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩, map_zero],
        Finset.sum_eq_single_of_mem t' (Finset.mem_Ico.2 ⟨by omega, by omega⟩) fun j hj hne => by
          rw [L.readB_inclB, if_neg, map_zero]
          intro h
          have hj' := Finset.mem_Ico.1 hj
          refine hne (eq_of_dvd (P := P) hj'.1 hj'.2 (by omega) (by omega) ?_)
          simpa using dvd_sub h hdvd,
        L.readB_inclB, if_pos hdvd, zero_add, L.inclB_congr hdvd]

/-- The differential commutes with reading a source. -/
theorem IsLawful.readA_δ {k : ℤ} (hk : k ∈ Set.Ico P.a (P.a + P.N)) (z : X →₀ ZMod 2) :
    P.readA k (P.δ z) = P.dA k (P.readA k z) := by
  conv_lhs => rw [← L.sum_read 0 z]
  simp only [map_add, map_sum, L.δ_inclB, L.readA_inclB hk, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨hk.1, hk.2⟩) fun j hj hne => ?_]
  · rw [L.δ_inclA k hk, map_add, map_add, L.readA_inclA hk, L.readA_inclB hk, L.readA_inclB hk,
      add_zero, add_zero]
  · have hj' : j ∈ Set.Ico P.a (P.a + P.N) := ⟨(Finset.mem_Ico.1 hj).1, (Finset.mem_Ico.1 hj).2⟩
    rw [L.δ_inclA j hj', map_add, map_add, L.readA_inclA_of_ne hk hj' (Ne.symm hne),
      L.readA_inclB hk, L.readA_inclB hk, add_zero, add_zero]

omit L in
/-- The labels of the far sources: below `M` or from `N'` on. -/
def far (P : CyclicCone X β α) (M N' : ℤ) : Finset ℤ :=
  (Finset.Ico P.a (P.a + P.N)).filter fun k => k < M ∨ N' ≤ k

omit L in
/-- The copy that the matched map of a far source reaches, in `[N', M + step + m)`. -/
def mateB (P : CyclicCone X β α) (M k : ℤ) : ℤ :=
  if k < M then k + P.step + P.m else k

omit L in
/-- The matched map of a far source: `h` below the window and `v` above. -/
def matchedMap (P : CyclicCone X β α) (M k : ℤ) : (α k →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2) :=
  if k < M then P.h k else P.v k

omit L in
/-- A far source is a source. -/
theorem mem_of_mem_far {M N' k : ℤ} (hk : k ∈ P.far M N') :
    k ∈ Set.Ico P.a (P.a + P.N) ∧ (k < M ∨ N' ≤ k) := by
  simp only [far, Finset.mem_filter, Finset.mem_Ico] at hk
  exact ⟨hk.1, hk.2⟩

/-- A far source keeps to itself and its mate when its other map is zero. -/
theorem IsLawful.δ_far {M N' : ℤ} (hMN : M ≤ N')
    (hv : ∀ k ∈ Set.Ico P.a M, P.v k = 0) (hh : ∀ k ∈ Set.Ico N' (P.a + P.N), P.h k = 0) {k : ℤ}
    (hk : k ∈ P.far M N') (u : α k →₀ ZMod 2) :
    P.δ (P.inclA k u) = P.inclA k (P.dA k u) + P.inclB (P.mateB M k) (P.matchedMap M k u) := by
  obtain ⟨hk, hk'⟩ := mem_of_mem_far hk
  rw [L.δ_inclA k hk, mateB, matchedMap]
  rcases hk' with h | h
  · rw [if_pos h, if_pos h, hv k ⟨hk.1, h⟩, LinearMap.zero_apply, map_zero, add_zero,
      L.inclB_congr (t' := k + P.step + P.m) ⟨-1, by ring⟩]
  · rw [if_neg (by omega), if_neg (by omega), hh k ⟨h, hk.2⟩, LinearMap.zero_apply, map_zero,
      add_zero]

/-- **The far part is acyclic.**  A cycle without components in the window is the boundary of
such a chain. -/
theorem IsLawful.exists_far_boundary {M N' : ℤ} (hMN : M ≤ N') (hMa : P.a ≤ M)
    (hNa : N' ≤ P.a + P.N) (h₁ : M + P.step ≤ N') (h₂ : N' ≤ M + P.step + P.m)
    (hv : ∀ k ∈ Set.Ico P.a M, P.v k = 0) (hh : ∀ k ∈ Set.Ico N' (P.a + P.N), P.h k = 0)
    (hcomm : ∀ k ∈ P.far M N', ∀ u,
      P.matchedMap M k (P.dA k u) = P.dB (P.matchedMap M k u))
    (hinj : ∀ k ∈ P.far M N', ∀ u, P.dA k u = 0 →
      P.matchedMap M k u ∈ LinearMap.range P.dB → u ∈ LinearMap.range (P.dA k))
    (hsurj : ∀ k ∈ P.far M N', ∀ w, P.dB w = 0 →
      ∃ u, P.dA k u = 0 ∧ P.matchedMap M k u - w ∈ LinearMap.range P.dB)
    {z : X →₀ ZMod 2} (hz : P.δ z = 0)
    (hzA : ∀ k ∈ Set.Ico M N', P.readA k z = 0)
    (hzB : ∀ t ∈ Set.Ico (M + P.step) N', P.readB t z = 0) :
    ∃ w, P.δ w = z ∧ (∀ k ∈ Set.Ico M N', P.readA k w = 0) ∧
      ∀ t ∈ Set.Ico (M + P.step) N', P.readB t w = 0 := by
  classical
  have hmate : ∀ k ∈ P.far M N', N' ≤ P.mateB M k ∧ P.mateB M k < M + P.step + P.m := by
    intro k hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := mem_of_mem_far hk
    have := L.N_eq
    rw [mateB]
    split_ifs with h <;> omega
  have hmate_inj : ∀ j ∈ P.far M N', ∀ k ∈ P.far M N',
      P.m ∣ P.mateB M j - P.mateB M k → j = k := by
    intro j hj k hk hdvd
    have e := eq_of_dvd (P := P) (b := M + P.step) (t := P.mateB M j) (t' := P.mateB M k)
      (by have := hmate j hj; omega) (by have := hmate j hj; omega)
      (by have := hmate k hk; omega) (by have := hmate k hk; omega) hdvd
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := mem_of_mem_far hj
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := mem_of_mem_far hk
    have := L.N_eq
    simp only [mateB] at e
    split_ifs at e <;> omega
  have hother : ∀ k ∈ Finset.Ico P.a (P.a + P.N), k ∉ P.far M N' → P.readA k z = 0 := by
    intro k hk hk'
    refine hzA k ?_
    simp only [far, Finset.mem_filter, not_and, not_or, not_lt, not_le] at hk'
    exact hk' hk
  have hparts : ∀ j ∈ P.far M N', P.readB (P.mateB M j) (P.δ z) =
      P.matchedMap M j (P.readA j z) + P.dB (P.readB (P.mateB M j) z) := by
    intro j hj
    have hbounds := hmate j hj
    conv_lhs => rw [← L.sum_read (M + P.step) z]
    simp only [map_add, map_sum]
    congr 1
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_of_mem_filter j hj) fun k hk hne => ?_]
      · rw [L.δ_far hMN hv hh hj, map_add, L.readB_inclA (mem_of_mem_far hj).1, zero_add,
          L.readB_inclB, if_pos (by simp)]
      · by_cases hk' : k ∈ P.far M N'
        · rw [L.δ_far hMN hv hh hk', map_add, L.readB_inclA (mem_of_mem_far hk').1, zero_add,
            L.readB_inclB, if_neg fun h => hne (hmate_inj j hj k hk' h).symm]
        · rw [hother k hk hk', map_zero, map_zero, map_zero]
    · rw [Finset.sum_eq_single_of_mem (P.mateB M j) (Finset.mem_Ico.2 ⟨by omega, hbounds.2⟩)
        fun t ht hne => ?_]
      · rw [L.δ_inclB, L.readB_inclB, if_pos (by simp)]
      · rw [L.δ_inclB, L.readB_inclB, if_neg fun h => hne ?_]
        have ht' := Finset.mem_Ico.1 ht
        exact (eq_of_dvd (P := P) (b := M + P.step) (by omega) hbounds.2 ht'.1 ht'.2 h).symm
  have hsol : ∀ k, ∃ (u : α k →₀ ZMod 2) (y : β →₀ ZMod 2), k ∈ P.far M N' →
      P.dA k u = P.readA k z ∧ P.matchedMap M k u + P.dB y = P.readB (P.mateB M k) z := by
    intro k
    by_cases hk : k ∈ P.far M N'
    · have h0 : P.dA k (P.readA k z) = 0 := by
        rw [← L.readA_δ (mem_of_mem_far hk).1, hz, map_zero]
      have h1 : P.matchedMap M k (P.readA k z) + P.dB (P.readB (P.mateB M k) z) = 0 := by
        rw [← hparts k hk, hz, map_zero]
      obtain ⟨e, he⟩ := hinj k hk _ h0 ⟨P.readB (P.mateB M k) z, by
        rw [← ZModModule.sub_eq_add, sub_eq_zero] at h1
        exact h1.symm⟩
      obtain ⟨u, hu, y, hy⟩ := hsurj k hk
        (P.readB (P.mateB M k) z + P.matchedMap M k e) (by
          rw [map_add, ← hcomm k hk, he, add_comm, h1])
      refine ⟨e + u, y, fun _ => ⟨by rw [map_add, he, hu, add_zero], ?_⟩⟩
      rw [map_add, hy]
      linear_combination (norm := module) ZModModule.add_self (P.matchedMap M k u) -
        ZModModule.add_self (P.readB (P.mateB M k) z)
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose u y huy using hsol
  refine ⟨∑ k ∈ P.far M N', (P.inclA k (u k) + P.inclB (P.mateB M k) (y k)), ?_, fun k hk => ?_,
    fun t ht => ?_⟩
  · have hfar : ∀ k ∈ P.far M N', P.δ (P.inclA k (u k) + P.inclB (P.mateB M k) (y k)) =
        P.inclA k (P.readA k z) + P.inclB (P.mateB M k) (P.readB (P.mateB M k) z) := fun k hk => by
      obtain ⟨h1, h2⟩ := huy k hk
      rw [map_add, L.δ_far hMN hv hh hk, L.δ_inclB, h1, add_assoc, ← map_add, h2]
    rw [map_sum, Finset.sum_congr rfl hfar, Finset.sum_add_distrib]
    conv_rhs => rw [← L.sum_read (M + P.step) z]
    congr 1
    · exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' => by
        rw [hother k hk hk', map_zero]
    · rw [← Finset.sum_image (g := P.mateB M) (f := fun t => P.inclB t (P.readB t z))
        fun j hj k hk e => hmate_inj j hj k hk (by rw [e, sub_self]; exact dvd_zero _)]
      refine Finset.sum_subset (fun t ht => ?_) fun t ht hti => ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
        have := hmate k hk
        exact Finset.mem_Ico.2 ⟨by omega, this.2⟩
      · have ht' := Finset.mem_Ico.1 ht
        rw [hzB t ⟨ht'.1, not_le.1 fun hN' => hti ?_⟩, map_zero]
        have := L.N_eq
        rw [Finset.mem_image]
        rcases lt_or_ge t (P.a + P.N) with hlt | hge
        · exact ⟨t, by
            simp only [far, Finset.mem_filter, Finset.mem_Ico]
            omega, if_neg (by omega)⟩
        · refine ⟨t - P.step - P.m, by
            simp only [far, Finset.mem_filter, Finset.mem_Ico]
            omega, ?_⟩
          rw [mateB, if_pos (by omega)]
          ring
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_of_mem_far hj
    have hk' : k ∈ Set.Ico P.a (P.a + P.N) :=
      ⟨le_trans hMa hk.1, lt_of_lt_of_le hk.2 hNa⟩
    have hne : k ≠ j := fun e => by
      subst e
      obtain ⟨h3, h4⟩ := hk
      omega
    rw [map_add, L.readA_inclA_of_ne hk' hj1 hne, L.readA_inclB hk', add_zero]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨ht1, ht2⟩ := ht
    have hb := hmate j hj
    rw [map_add, L.readB_inclA (mem_of_mem_far hj).1, zero_add, L.readB_inclB, if_neg fun h => ?_]
    have := eq_of_dvd (P := P) (b := M + P.step) ht1 (by omega) (by omega) hb.2 h
    omega

end CyclicCone

end KnotFloer.SurgeryFormula
