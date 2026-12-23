/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.LargeComark
import Canon.Lemmas.FurtherNotions.FusionRing.Leading
import Canon.Lemmas.FurtherNotions.FusionRing.Neighbours
import Canon.Lemmas.FurtherProofs.LevelVacua.TwistSum

/-!
# Functions of the labels with the relations of the fusion ring

Let `D` be the integrable modules of level `k` of a simple Lie algebra, and let `N a x w` be the
number of the fusion forms of the weights `x` and `w` on the representation of highest weight `a`.
Let `g` be a function of the labels that vanishes on those of level at most two, and such that
`∑ w, N a x w • g w = 0` when `g a = g x = 0` and the levels of `a` and `x` add up to at most
`k + 2`, and `∑ w, (N a x w * (θ w)⁻¹) • g w = 0` for the twists `θ` when `a` has at most the level
two and `g x = 0`.  Then `g = 0` (`FurtherNotions.FusionRing.eq_zero_of_relations`).

The proof is an induction on the height.  A label that is not a fundamental weight is the highest
one in the product of two smaller labels.  The fundamental weight `ϖ_m` of a level above two is a
neighbour of another fundamental weight `ϖ_j`.  All other neighbours of `ϖ_j` are lower, but for the
highest one.  The two relations for the highest short root and `ϖ_j` settle both, as their twists
are different.

The function `g` will be the difference of the characters of two rings, and so the fusion rules are
determined by those of small weights.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup QuantumGroup.CartanDatum LevelVacua
open FarTopology.ConformalBlocks Verlinde
open FurtherProofs.LevelVacua (twist corootPairing_highestRoot_toWeight_nonneg)

namespace FurtherNotions.FusionRing

section Twist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The twists of the highest neighbour of a weight and of a lower positive one are different. -/
theorem twist_add_highestShortRoot_ne (hC : C.IsSimple) {k : ℕ} {x : I → ℤ} (hx : C.IsDominant x)
    (hk : C.corootPairing C.highestRoot x ≤ k) {β : I → ℤ} (hβ : β ∈ C.shortRoots) (h0 : 0 ≤ β)
    (hne : β ≠ C.highestShortRoot) :
    twist C k (x + C.toWeight C.highestShortRoot) ≠ twist C k (x + C.toWeight β) := by
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have hθ := hC.1.isGreatest_highestRoot hC.2.1
  have hy (i : I) : 0 < (x + C.rho) i := Int.lt_add_one_of_le (hx i)
  have hpos := C.form_pos (sub_nonneg.2 (hφ.2 hβ)) (sub_ne_zero.2 hne.symm) hy
  have hlt : C.form (C.highestShortRoot - β) (x + C.rho) <
      C.lacingNumber * (k + C.dualCoxeterNumber) := by
    have h1 := C.form_nonneg h0 fun i => (hy i).le
    have h2 := C.form_le_form_of_le (hθ.2 hφ.1.1) fun i => (hy i).le
    have h3 := C.corootPairing_mul_rootNorm hθ.1 (x + C.rho)
    have h4 : C.corootPairing C.highestRoot (x + C.rho) < k + C.dualCoxeterNumber := by
      rw [C.corootPairing_highestRoot_eq_sum_comark] at hk
      simp only [C.corootPairing_highestRoot_add_rho, mul_comm (x _)]
      omega
    have h5 : (0 : ℤ) < C.lacingNumber := Int.natCast_pos.2 hC.2.1.lacingNumber_pos
    rw [hC.rootNorm_highestRoot] at h3
    rw [form_sub_left]
    nlinarith
  have hm : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hℓ : ((k + C.dualCoxeterNumber : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.add_pos_right k (Nat.succ_pos _)).ne'
  have hidx : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  intro h
  rw [twist, twist, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hA (γ : I → ℤ) : C.scaledWeightForm (x + C.toWeight γ) (x + C.toWeight γ + 2 • C.rho) =
      C.scaledWeightForm x (x + 2 • C.rho) +
        C.index * (2 * C.form γ (x + C.rho) + C.rootNorm γ) := by
    simp only [scaledWeightForm_add_left, scaledWeightForm_add_right,
      C.scaledWeightForm_comm x (C.toWeight γ), scaledWeightForm_toWeight_left, rootNorm,
      form_add_right, ← natCast_zsmul, form_smul_right]
    push_cast
    ring
  have hnorm : C.rootNorm β = C.rootNorm C.highestShortRoot :=
    (hβ.2 _ hφ.1.1).antisymm (hφ.1.2 _ hβ.1)
  have h1 : (C.form (C.highestShortRoot - β) (x + C.rho) : ℂ) =
      (n * (C.lacingNumber * (k + C.dualCoxeterNumber)) : ℤ) := by
    rw [hA, hA, hnorm] at hn
    rw [form_sub_left]
    push_cast at hn hℓ ⊢
    field_simp at hn
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hidx) ?_
    linear_combination hn
  rw [Int.cast_inj] at h1
  rw [h1] at hpos hlt
  have h2 := pos_of_mul_pos_left hpos (by positivity)
  nlinarith

end Twist

/-- A fundamental weight of a level above two is the second neighbour of another one. -/
theorem exists_isSecondNeighbour {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsSimple) {m : I} (hm : 3 ≤ C.comark m) : ∃ j, IsSecondNeighbour C j m := by
  rcases exists_equiv_of_three_le_comark hC hm with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  exacts [exists_isSecondNeighbour_E₆ hC he hm, exists_isSecondNeighbour_E₇ hC he hm,
    exists_isSecondNeighbour_E₈ hC he hm, exists_isSecondNeighbour_F₄ hC he hm]

section Height

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)

include hC

/-- A dominant weight different from zero has a positive height. -/
theorem form_twoRho_pos {x : I → ℤ} (hx : C.IsDominant x) (h0 : x ≠ 0) :
    0 < C.form C.twoRho x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have h1 (i : I) : 0 ≤ C.twoRho i * (C.d i * x i) :=
    mul_nonneg (zero_le_one.trans (hC.one_le_twoRho i)) (mul_nonneg (Int.natCast_nonneg _) (hx i))
  refine Finset.sum_pos' (fun i _ => h1 i) ⟨i, Finset.mem_univ i, (h1 i).lt_of_ne' ?_⟩
  have h2 := hC.one_le_twoRho i
  have h3 := C.d_pos i
  exact mul_ne_zero (by omega) (mul_ne_zero (by omega) hi)

/-- The heights decrease in the direction of the simple roots. -/
theorem form_twoRho_toWeight_pos {b : I → ℤ} (hb : 0 ≤ b) (h0 : b ≠ 0) :
    0 < C.form C.twoRho (C.toWeight b) := by
  rw [form_toWeight_comm]
  refine C.form_pos hb h0 fun i => ?_
  rw [hC.toWeight_twoRho_apply]
  exact two_pos

end Height

/-- The highest short root has at most the level two. -/
theorem corootPairing_highestShortRoot_le_two {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsSimple) : C.corootPairing C.highestRoot (C.toWeight C.highestShortRoot) ≤ 2 := by
  have hφ := (hC.1.isGreatest_highestShortRoot hC.2.1).1
  have hθ := (hC.1.isGreatest_highestRoot hC.2.1).1
  by_cases h : C.highestShortRoot = C.highestRoot
  · rw [h, corootPairing_toWeight_self hθ]
  · have h1 := neg_one_le_corootPairing_toWeight hC.1 hφ (neg_mem_roots hθ) (by rwa [neg_neg])
    rw [C.corootPairing_neg_of_mem_roots hθ] at h1
    omega

variable {D : LevelData} {C : CartanDatum D.index} (hC : C.IsSimple)

/-- The label of a dominant weight. -/
theorem exists_label (hcm : D.datum.comark = C.comark) {x : D.index → ℤ} (hx : C.IsDominant x)
    {n : ℕ} (h : C.corootPairing C.highestRoot x ≤ n) (hn : n ≤ D.level) :
    ∃ a : D.Label, (fun i => (a.1 i : ℤ)) = x ∧ ∑ i, D.datum.comark i * a.1 i ≤ n := by
  lift x to D.index → ℕ using hx
  have h1 : ∑ i, D.datum.comark i * x i ≤ n := by
    rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm] at h
    exact_mod_cast h
  exact ⟨⟨x, h1.trans hn⟩, rfl, h1⟩

variable (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)

include hC hA hcm

/-- The fusion rules of the highest short root: the neighbours. -/
theorem finrank_fusionForms_label {s : D.Label}
    (hs : (fun i => (s.1 i : ℤ)) = C.toWeight C.highestShortRoot) {x y : D.Label} (hxy : y ≠ x) :
    (finrank ℂ (fusionForms (topAction (D.rep s)) x y) ≠ 0) ↔
      ∃ β ∈ C.shortRoots, (fun j => (y.1 j : ℤ)) = (fun j => (x.1 j : ℤ)) + C.toWeight β := by
  have := LevelData.finite_topSpace s
  have h := finrank_fusionForms_highestShortRoot hC hA hcm (topSpace_eq_bot_or_top s)
    (topVector_ne_zero s) (LevelData.topAction_e_topVector s)
    (hs ▸ LevelData.topVector_mem_weightVectors s) (K := D.level) ?_ x y
  · have h1 (β : D.index → ℤ) : (fun j => (y.1 j : ℤ) - x.1 j) = C.toWeight β ↔
        (fun j => (y.1 j : ℤ)) = (fun j => (x.1 j : ℤ)) + C.toWeight β := by
      simp only [funext_iff, Pi.add_apply, sub_eq_iff_eq_add']
    simp only [← h1]
    rw [← Int.natCast_ne_zero, h, if_neg hxy]
    split_ifs with h2
    · exact iff_of_true one_ne_zero h2
    · exact iff_of_false (fun h => h rfl) h2
  · rw [← Verlinde.LevelWeights.coe_eq, Finset.mem_coe,
      FurtherProofs.LevelVacua.mem_levelWeights_iff hC, ← hs,
      C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
    exact ⟨fun i => Int.natCast_nonneg _, by exact_mod_cast s.2⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Fintype D.Label] {g : D.Label → M}

/-- **Functions of the labels with the relations of the fusion ring** vanish when they do on the
labels of level at most two. -/
theorem eq_zero_of_relations
    (h1 : ∀ a : D.Label, ∑ i, D.datum.comark i * a.1 i ≤ 2 → g a = 0)
    (h2 : ∀ a x : D.Label,
      ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ D.level + 2 →
        g a = 0 → g x = 0 →
          ∑ w, (finrank ℂ (fusionForms (topAction (D.rep a)) x w) : ℂ) • g w = 0)
    (h3 : ∀ a x : D.Label, ∑ i, D.datum.comark i * a.1 i ≤ 2 → g x = 0 →
      ∑ w, ((finrank ℂ (fusionForms (topAction (D.rep a)) x w) : ℂ) *
        (twist C D.level fun i => (w.1 i : ℤ))⁻¹) • g w = 0) (x : D.Label) : g x = 0 := by
  classical
  suffices H : ∀ (n : ℕ) (x : D.Label), C.form C.twoRho (fun i => (x.1 i : ℤ)) < n → g x = 0 from
    H ((C.form C.twoRho fun i => (x.1 i : ℤ)).toNat + 1) x (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx
    have h := C.form_nonneg (fun i => zero_le_one.trans (hC.1.one_le_twoRho i))
      fun i => Int.natCast_nonneg (x.1 i)
    omega
  | succ n ih =>
    intro x hx
    have hlow (w : D.Label) {b : D.index → ℤ} (hb : 0 ≤ b) (hw : w ≠ x)
        (h : (fun i => (w.1 i : ℤ)) = (fun i => (x.1 i : ℤ)) - C.toWeight b) : g w = 0 := by
      refine ih w ?_
      have h0 := form_twoRho_toWeight_pos hC.1 hb fun h0 => hw <| Subtype.ext <| funext fun i => by
        rw [h0, C.toWeight_zero, sub_zero] at h
        exact_mod_cast congrFun h i
      rw [h, form_sub_right]
      omega
    by_cases hlev : ∑ i, D.datum.comark i * x.1 i ≤ 2
    · exact h1 x hlev
    obtain ⟨m, hm⟩ : ∃ m, x.1 m ≠ 0 := by
      by_contra! h
      simp [h] at hlev
    by_cases hxm : x.1 = Pi.single m 1
    · -- the second neighbour of another fundamental weight
      have hx' : (fun i => (x.1 i : ℤ)) = Pi.single m 1 := by
        rw [hxm]
        ext i
        simp [Pi.single_apply]
      have hm3 : 3 ≤ ∑ i, D.datum.comark i * x.1 i := by omega
      obtain ⟨j, β, hβ, hβ0, hβφ, hjm, hbelow⟩ := exists_isSecondNeighbour hC (m := m) (by
        simpa [hxm, Pi.single_apply, ← hcm] using hm3)
      have hj : C.corootPairing C.highestRoot (Pi.single j 1) ≤ D.level := by
        have h1 := corootPairing_highestRoot_toWeight_nonneg hC hβ0
        have h2 : C.corootPairing C.highestRoot (fun i => (x.1 i : ℤ)) ≤ D.level := by
          rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm]
          exact_mod_cast x.2
        rw [hx', ← hjm, C.corootPairing_highestRoot_add] at h2
        omega
      obtain ⟨l, hl, -⟩ := exists_label hcm (C.isDominant_single j) hj le_rfl
      obtain ⟨s, hs, hs2⟩ := exists_label hcm (n := 2)
        (hC.1.toWeight_highestShortRoot_nonneg C hC.2.1)
        (corootPairing_highestShortRoot_le_two hC) (by have := x.2; omega)
      have hβ1 : β ≠ 0 := ne_zero_of_mem_roots hβ.1
      have hlx : l ≠ x := fun h => hβ1 <| by
        rw [h, hx', ← hjm, add_eq_left] at hl
        exact hC.1.toWeight_injective (hl.trans C.toWeight_zero.symm)
      have hl0 : g l = 0 := hlow l hβ0 hlx (by rw [hl, hx', ← hjm, add_sub_cancel_right])
      have e2 := h2 s l ((add_le_add hs2 l.2).trans_eq (add_comm _ _)) (h1 s hs2) hl0
      have e3 := h3 s l hs2 hl0
      set τ := twist C D.level (Pi.single j 1 + C.toWeight C.highestShortRoot)
      have e : ∑ w, ((finrank ℂ (fusionForms (topAction (D.rep s)) l w) : ℂ) *
          ((twist C D.level fun i => (w.1 i : ℤ))⁻¹ - τ⁻¹)) • g w = 0 := by
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, e3, zero_sub, neg_eq_zero]
        simp only [mul_comm _ τ⁻¹, mul_smul, ← Finset.smul_sum, e2, smul_zero]
      rw [Finset.sum_eq_single x] at e
      · refine (smul_eq_zero.1 e).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 ?_) ?_)
        · exact (finrank_fusionForms_label hC hA hcm hs hlx.symm).2 ⟨β, hβ, by rw [hl, hx', hjm]⟩
        · rw [sub_ne_zero, hx', ← hjm]
          exact inv_injective.ne (twist_add_highestShortRoot_ne hC (C.isDominant_single j) hj hβ hβ0
            hβφ).symm
      · intro w _ hw
        by_cases hN : finrank ℂ (fusionForms (topAction (D.rep s)) l w) = 0
        · rw [hN, Nat.cast_zero, zero_mul, zero_smul]
        by_cases hwl : w = l
        · rw [hwl, hl0, smul_zero]
        obtain ⟨γ, hγ, hw'⟩ := (finrank_fusionForms_label hC hA hcm hs hwl).1 hN
        rw [hl] at hw'
        by_cases hγφ : γ = C.highestShortRoot
        · rw [hw', hγφ, sub_self, mul_zero, zero_smul]
        · have hle := hbelow γ hγ (hw' ▸ fun i => Int.natCast_nonneg _) hγφ
          rw [hlow w (sub_nonneg.2 hle) hw (by rw [hw', hx', ← hjm, toWeight_sub]; abel), smul_zero]
      · exact fun h => absurd (Finset.mem_univ x) h
    · -- a product of smaller weights
      obtain ⟨y, hy⟩ : ∃ y : D.index → ℕ, x.1 = Pi.single m 1 + y := by
        refine ⟨x.1 - Pi.single m 1, funext fun i => ?_⟩
        rcases eq_or_ne i m with rfl | hi
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne hi]
      have hsum : ∑ i, D.datum.comark i * (Pi.single m 1 : D.index → ℕ) i +
          ∑ i, D.datum.comark i * y i ≤ D.level := by
        have h := x.2
        simpa only [hy, Pi.add_apply, mul_add, Finset.sum_add_distrib] using h
      let a : D.Label := ⟨Pi.single m 1, by omega⟩
      let b : D.Label := ⟨y, by omega⟩
      have hform : C.form C.twoRho (fun i => (x.1 i : ℤ)) =
          C.form C.twoRho (fun i => (a.1 i : ℤ)) + C.form C.twoRho (fun i => (b.1 i : ℤ)) := by
        rw [← form_add_right]
        refine congrArg _ (funext fun i => ?_)
        rw [hy]
        rfl
      have ha := form_twoRho_pos hC.1 (x := fun i => (a.1 i : ℤ)) (fun i => Int.natCast_nonneg _)
        fun h => one_ne_zero (α := ℤ) (by simpa [a] using congrFun h m)
      have hb := form_twoRho_pos hC.1 (x := fun i => (b.1 i : ℤ)) (fun i => Int.natCast_nonneg _)
        fun h => hxm <| hy.trans <| add_eq_left.2 <| funext fun i =>
          Int.natCast_eq_zero.1 (congrFun h i)
      have h := h2 a b (hsum.trans (Nat.le_add_right _ _)) (ih a (by omega)) (ih b (by omega))
      rw [Finset.sum_eq_single x] at h
      · exact (smul_eq_zero.1 h).resolve_left
          (Nat.cast_ne_zero.2 (finrank_fusionForms_add_ne_zero hC hA hcm hy))
      · intro w _ hw
        by_cases hN : finrank ℂ (fusionForms (topAction (D.rep a)) b w) = 0
        · rw [hN, Nat.cast_zero, zero_smul]
        · obtain ⟨c, hc, hcw⟩ := exists_eq_sub_toWeight hC hA hN
          rw [hlow w hc hw (hcw.trans ?_), smul_zero]
          rw [hy]
          rfl
      · exact fun h => absurd (Finset.mem_univ x) h

end FurtherNotions.FusionRing
