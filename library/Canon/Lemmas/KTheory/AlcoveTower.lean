/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SkeletalExact
import Canon.Lemmas.Verlinde.AlcoveComplex.Signs
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Filtrations whose complex of strata is a complex of invariants

When the groups of the strata of a filtration are the families of elements of triangular
subgroups `M P` of the functions on weights, one for each cell `P` of the dimension of the
stratum, and the differential is the coboundary, the complex is exact below the top and the group
of the whole space in the top parity is the quotient of the functions on the weights by the
relations of the single walls.

## Main results

* `KTheory.SkeletalTower.IsCellComplex.isExactBelow`: exactness below the top.
* `KTheory.SkeletalTower.IsCellComplex.exists_addEquiv_quotient`: the group of the whole space.
* `Verlinde.AlcoveComplex.invariants_eq_bot`: no invariants for a set of walls that is no cell.
-/

open Verlinde.AlcoveComplex

namespace Verlinde.AlcoveComplex

variable {ι Λ : Type*}

/-- A set of walls outer for no weight has no triangular elements. -/
theorem eq_bot_of_isTriangular {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ}
    {D : Λ → Finset ι} (hT : IsTriangular M rk D) {P : Finset ι} (hP : ∀ y, ¬P ⊆ D y) :
    M P = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  by_contra hne
  obtain ⟨y, hy, hmax⟩ := f.support.exists_max_image rk (Finsupp.support_nonempty_iff.2 hne)
  exact hP y (hT.top_subset hf (Finsupp.mem_support_iff.1 hy) fun z hz =>
    hmax z (Finsupp.mem_support_iff.2 hz))

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, QuantumGroup.CartanDatum (I j)} {ℓ : J → ℤ}

/-- A set of walls that is no cell has no invariants. -/
theorem invariants_eq_bot (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j)
    {P : Finset (Σ j, Option (I j))} (hP : ¬IsCell P) : invariants C ℓ P = ⊥ := by
  refine eq_bot_of_isTriangular (isTriangular_invariants hC hℓ) fun y hy => hP fun j h => ?_
  obtain ⟨i, hi⟩ := exists_wallValue_pos (C := C j) (hℓ j) (y j)
  have hmem : (⟨j, i⟩ : Σ j, Option (I j)) ∈ P :=
    (Finset.mem_filter.1 (h ▸ Finset.mem_univ i : i ∈ factorWalls P j)).2
  exact absurd (Finset.mem_filter.1 (hy hmem)).2 (not_le.2 hi)

end Verlinde.AlcoveComplex

namespace KTheory.SkeletalTower

universe u v

variable {A : ℕ → ℕ → Type u} {S : ℕ → ℕ → Type v} [∀ p j, AddCommGroup (A p j)]
  [∀ p j, AddCommGroup (S p j)] {ι Λ : Type*} [DecidableEq ι] [Fintype ι]

/-- The strata of dimension `p` carry the families of elements of `M P`, one for each set `P` of
`N - p` walls, in the parity of `p`, and the differential is the coboundary with the signs `s`. -/
structure IsCellComplex (T : SkeletalTower A S) (N : ℕ)
    (M : Finset ι → Submodule ℤ (Λ →₀ ℤ)) (s : Finset ι → ι → ℤ)
    (proj : ∀ p j, S p j →+ (Finset ι → Λ →₀ ℤ)) : Prop where
  /-- The strata vanish in the other parity. -/
  eq_zero : ∀ {p j : ℕ}, p ≤ N → Odd (p + j) → ∀ x : S p j, x = 0
  /-- The families determine the classes. -/
  injective : ∀ {p j : ℕ}, p ≤ N → Even (p + j) → Function.Injective (proj p j)
  /-- The members of a family lie in their subgroups. -/
  mem : ∀ {p j : ℕ}, p ≤ N → ∀ x P, proj p j x P ∈ M P
  /-- The members belong to the cells of the dimension of the stratum. -/
  card_eq : ∀ {p j : ℕ}, p ≤ N → ∀ x P, proj p j x P ≠ 0 → P.card + p = N
  /-- Every family occurs. -/
  surjective : ∀ {p j : ℕ}, p ≤ N → Even (p + j) → ∀ c : Finset ι → Λ →₀ ℤ, (∀ P, c P ∈ M P) →
    (∀ P, c P ≠ 0 → P.card + p = N) → ∃ x, proj p j x = c
  /-- The differential is the coboundary. -/
  differential : ∀ {p j : ℕ}, p + 1 ≤ N → ∀ x,
    proj (p + 1) j (T.differential p j x) = coboundary s (proj p (j + 1) x)

variable {T : SkeletalTower A S} {N : ℕ} {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)}
  {s : Finset ι → ι → ℤ} {proj : ∀ p j, S p j →+ (Finset ι → Λ →₀ ℤ)}
  {rk : Λ → ℕ} {D : Λ → Finset ι}

/-- **The complex of the strata is exact below the top.** -/
theorem IsCellComplex.isExactBelow (h : T.IsCellComplex N M s proj) (hs : IsSign s)
    (hT : IsTriangular M rk D) (hbot : ∀ P, N < P.card → M P = ⊥) : T.IsExactBelow N := by
  have step : ∀ (p j : ℕ), p < N → Even (p + (j + 1)) → ∀ x : S p (j + 1),
      T.differential p j x = 0 →
      ∃ b, (∀ R, b R ∈ M R) ∧ (∀ R, b R ≠ 0 → R.card = N - p + 1) ∧
        coboundary s b = proj p (j + 1) x := by
    intro p j hp _ x hx
    have hd : coboundary s (proj p (j + 1) x) = 0 := by
      rw [← h.differential hp x, hx, map_zero]
    exact exists_coboundary_eq hT hs (by omega) _ (h.mem hp.le x)
      (fun P hP => by have := h.card_eq hp.le x P hP; omega)
      fun Q y _ => by rw [hd]; rfl
  refine ⟨fun p j hp hodd => h.eq_zero hp hodd, fun j hN => ?_, fun p j hp x hx => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rcases Nat.even_or_odd (0 + (j + 1)) with he | ho
    · obtain ⟨b, hb, hbdeg, hbx⟩ := step 0 j hN he x hx
      refine h.injective (Nat.zero_le _) he ?_
      rw [map_zero, ← hbx]
      have hb0 : b = 0 := funext fun R => by
        by_contra hR
        have hmem := hb R
        rw [hbot R (by have := hbdeg R hR; omega), Submodule.mem_bot] at hmem
        exact hR hmem
      funext Q
      simp [coboundary, hb0]
    · exact h.eq_zero (Nat.zero_le _) ho x
  · rcases Nat.even_or_odd (p + 1 + (j + 1)) with he | ho
    · obtain ⟨b, hb, hbdeg, hbx⟩ := step (p + 1) j hp he x hx
      have he' : Even (p + (j + 2)) := by rwa [show p + (j + 2) = p + 1 + (j + 1) by omega]
      obtain ⟨y, hy⟩ := h.surjective (j := j + 2) (by omega) he' b hb fun R hR => by
        have := hbdeg R hR
        omega
      exact ⟨y, h.injective hp.le he (by rw [h.differential (by omega) y, hy, hbx])⟩
    · exact ⟨0, by rw [map_zero, h.eq_zero hp.le ho x]⟩

/-- **The group of the whole space** is the quotient by the relations of the single walls. -/
theorem IsCellComplex.exists_addEquiv_quotient (h : T.IsCellComplex N M s proj) (hs : IsSign s)
    (hT : IsTriangular M rk D) (hbot : ∀ P, N < P.card → M P = ⊥) {j : ℕ} (hj : 0 < j)
    (heven : Even (N + j)) :
    ∃ e : ((Λ →₀ ℤ) ⧸ relations M) ≃+ A N j,
      ∀ x : S N j, e (Submodule.Quotient.mk (proj N j x ∅)) = T.inclusion N j x := by
  classical
  have hE := h.isExactBelow hs hT hbot
  have hsingle : ∀ f : Λ →₀ ℤ, ∃ x : S N j, proj N j x = Pi.single ∅ f := fun f =>
    h.surjective le_rfl heven _
      (fun P => by
        rcases eq_or_ne P ∅ with rfl | hP
        · rw [Pi.single_eq_same]
          exact hT.mem_empty f
        · rw [Pi.single_eq_of_ne hP]
          exact zero_mem _)
      (fun P hP => by
        rcases eq_or_ne P ∅ with rfl | hne
        · simp
        · exact absurd (Pi.single_eq_of_ne hne _) hP)
  choose σ hσ using hsingle
  have hadd : ∀ f g, σ (f + g) = σ f + σ g := fun f g => h.injective le_rfl heven (by
    rw [map_add, hσ, hσ, hσ, Pi.single_add])
  let φ : (Λ →₀ ℤ) →+ A N j := (T.inclusion N j).comp (AddMonoidHom.mk' σ hadd)
  have hφ : ∀ x : S N j, φ (proj N j x ∅) = T.inclusion N j x := fun x => by
    show T.inclusion N j (σ (proj N j x ∅)) = T.inclusion N j x
    congr 1
    refine h.injective le_rfl heven ((hσ _).trans (funext fun P => ?_))
    rcases eq_or_ne P ∅ with rfl | hP
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hP]
      by_contra hne
      have := h.card_eq le_rfl x P (Ne.symm hne)
      exact hP (Finset.card_eq_zero.1 (by omega))
  have hsurj : Function.Surjective φ := fun a => by
    obtain ⟨x, rfl⟩ := surjective_inclusion hE hj heven a
    exact ⟨_, hφ x⟩
  have hker : ∀ f, φ f = 0 ↔ f ∈ relations M := fun f => by
    rcases N with _ | p
    · have hr : relations M = ⊥ := by
        refine iSup_eq_bot.2 fun i => hbot {i} ?_
        simp
      show T.inclusion 0 j (σ f) = 0 ↔ _
      rw [map_eq_zero_iff _ (T.bijective_zero j).1, hr, Submodule.mem_bot]
      exact ⟨fun hf => by simpa [hf] using (congrFun (hσ f) ∅).symm, fun hf => by
        refine h.injective le_rfl heven ?_
        rw [hσ, map_zero, hf, Pi.single_zero]⟩
    show T.inclusion (p + 1) j (σ f) = 0 ↔ _
    rw [inclusion_eq_zero_iff hE heven]
    constructor
    · rintro ⟨y, hy⟩
      have hf : f = coboundary s (proj p (j + 1) y) ∅ := by
        rw [← h.differential le_rfl y, hy, hσ, Pi.single_eq_same]
      rw [hf]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [Finset.insert_empty]
      exact Submodule.mem_iSup_of_mem i (h.mem p.le_succ _ _)
    · intro hf
      obtain ⟨m, hm, rfl⟩ : ∃ m : ι → Λ →₀ ℤ, (∀ i, m i ∈ M {i}) ∧ ∑ i, m i = f := by
        rw [show relations M = ⨆ i ∈ (Finset.univ : Finset ι), M {i} by simp [relations],
          Submodule.mem_iSup_finset_iff_exists_sum] at hf
        obtain ⟨μ, hμ⟩ := hf
        exact ⟨fun i => μ i, fun i => (μ i).2, hμ⟩
      let c : Finset ι → Λ →₀ ℤ := fun P =>
        if P.card = 1 then ∑ i ∈ P, s ∅ i • m i else 0
      have hcs : ∀ i, c {i} = s ∅ i • m i := fun i => by simp [c]
      have hc1 : ∀ P, c P ≠ 0 → P.card = 1 := fun P hP => by_contra fun hne => hP (if_neg hne)
      have hcmem : ∀ P, c P ∈ M P := fun P => by
        rcases eq_or_ne (c P) 0 with h0 | h0
        · rw [h0]
          exact zero_mem _
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hc1 P h0)
          rw [hcs]
          exact Submodule.smul_mem _ _ (hm i)
      have he' : Even (p + (j + 1)) := by rwa [show p + (j + 1) = p + 1 + j by omega]
      obtain ⟨y, hy⟩ := h.surjective (j := j + 1) p.le_succ he' c hcmem fun P hP => by
        have := hc1 P hP
        omega
      refine ⟨y, h.injective le_rfl heven ((h.differential le_rfl y).trans ?_)⟩
      rw [hy, hσ]
      funext Q
      rcases eq_or_ne Q ∅ with rfl | hQ
      · rw [Pi.single_eq_same, coboundary, Finset.compl_empty]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.insert_empty, hcs, smul_smul, hs.mul_self, one_smul]
      · rw [Pi.single_eq_of_ne hQ, coboundary]
        refine Finset.sum_eq_zero fun i hi => ?_
        have : c (insert i Q) = 0 := if_neg (by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]
          have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hQ)
          omega)
        rw [this, smul_zero]
  let L : (Λ →₀ ℤ) →ₗ[ℤ] A N j := φ.toIntLinearMap
  have hLker : LinearMap.ker L = relations M := by
    ext f
    exact hker f
  refine ⟨((Submodule.quotEquivOfEq _ _ hLker.symm).trans
    (L.quotKerEquivOfSurjective hsurj)).toAddEquiv, fun x => ?_⟩
  exact hφ x

end KTheory.SkeletalTower
