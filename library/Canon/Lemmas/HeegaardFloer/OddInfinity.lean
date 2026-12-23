/-
A free class of the infinity homology when one closed set of generators is odd in number.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# An odd set of generators gives a free class

Let graded counts square to zero on `CF^∞`, and let an odd number of generators form a set with
no count into it or out of it.  Then the folded complex of that set has odd rank, so it has a
cycle no non-zero multiple of which is a boundary, and `HF^∞` has a class that no non-zero
polynomial kills.  So the tower has one bottom.

## Main results

* `FloerAnalysis.GradedTower.exists_forall_smul_ne_zero_of_odd`.
* `FloerAnalysis.GradedTower.existsUnique_isTowerBottom_of_odd`.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- A differential of a free module of odd rank over a domain has a cycle no non-zero multiple of
which is a boundary. -/
theorem exists_cycle_of_odd [_root_.IsDomain R] {N : Type*} [AddCommGroup N] [Module R N]
    (f : Module.End R N) (hf : ∀ v, f (f v) = 0) {n : ℕ} (hn : Odd n)
    (hrank : Module.rank R N = n) :
    ∃ v, f v = 0 ∧ ∀ r : R, r • v ∈ LinearMap.range f → r = 0 := by
  by_contra h
  push Not at h
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    exact hf v
  have hq : Module.rank R
      (LinearMap.ker f ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker f)) = 0 := by
    refine rank_eq_zero_iff.2 fun q => ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, hr, hr0⟩ := h v hv
    exact ⟨r, hr0, by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hr⟩
  have hker : Module.rank R (LinearMap.ker f) = Module.rank R (LinearMap.range f) := by
    rw [← Submodule.rank_quotient_add_rank ((LinearMap.range f).submoduleOf (LinearMap.ker f)),
      hq, zero_add, (Submodule.submoduleOfEquivOfLe hle).rank_eq]
  have hsum := LinearMap.rank_range_add_rank_ker f
  rw [hker, hrank] at hsum
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((le_self_add.trans hsum.le).trans_lt (Cardinal.natCast_lt_aleph0 (n := n)))
  rw [hm] at hsum
  have : m + m = n := by exact_mod_cast hsum
  exact (Nat.not_even_iff_odd.2 hn) ⟨m, this.symm⟩

/-- The folded differential of a set with no count into it or out of it is the restriction. -/
theorem foldedDifferential_mapDomain {S : Set G}
    (hS : ∀ x y n, c x y n ≠ 0 → (x ∈ S ↔ y ∈ S)) (v : S →₀ R) :
    foldedDifferential c (v.mapDomain Subtype.val) =
      (foldedDifferential (fun x y : S => c x y) v).mapDomain Subtype.val := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single x r =>
    ext y
    rw [Finsupp.mapDomain_single, foldedDifferential_single_apply]
    by_cases hy : y ∈ S
    · rw [show y = (⟨y, hy⟩ : S).1 from rfl, Finsupp.mapDomain_apply Subtype.val_injective,
        foldedDifferential_single_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hy), finsum_eq_zero_of_forall_eq_zero
        fun n => by_contra fun h => hy ((hS _ _ n h).1 x.2), mul_zero]

/-- The part in a set with no count into it or out of it of a folded boundary is a boundary. -/
theorem subtypeDomain_foldedDifferential {S : Set G}
    (hS : ∀ x y n, c x y n ≠ 0 → (x ∈ S ↔ y ∈ S)) (w : G →₀ R) :
    (foldedDifferential c w).subtypeDomain (· ∈ S) =
      foldedDifferential (fun x y : S => c x y) (w.subtypeDomain (· ∈ S)) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.subtypeDomain_add, map_add, ha, hb]
  | single x r =>
    refine Finsupp.ext fun ⟨y, hy⟩ => ?_
    rw [Finsupp.subtypeDomain_apply, foldedDifferential_single_apply]
    by_cases hx : x ∈ S
    · rw [show Finsupp.subtypeDomain (· ∈ S) (Finsupp.single x r) = Finsupp.single ⟨x, hx⟩ r by
        ext ⟨z, hz⟩; simp [Finsupp.single_apply], foldedDifferential_single_apply]
    · rw [show Finsupp.subtypeDomain (· ∈ S) (Finsupp.single x r) = 0 by
        ext ⟨z, hz⟩; simp [show x ≠ z from fun e => hx (e ▸ hz)],
        map_zero, Finsupp.zero_apply, finsum_eq_zero_of_forall_eq_zero
          fun n => by_contra fun h => hx ((hS _ _ n h).2 hy), mul_zero]

variable (H : IsGradedBy c M)
include H

/-- **An odd closed set of generators gives a class of `HF^∞` that no polynomial kills.** -/
theorem exists_forall_smul_ne_zero_of_odd [_root_.IsDomain R]
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (S : Set G) (hS : ∀ x y n, c x y n ≠ 0 → (x ∈ S ↔ y ∈ S)) (hodd : Odd S.ncard) :
    ∃ h : (levelHomology c Flavour.infinity.levels), ∀ P : R[X], P ≠ 0 → P • h ≠ 0 := by
  classical
  have hsq₁ : ∀ v, foldedDifferential c (foldedDifferential c v) = 0 := fun v => by
    rw [← fold_lift (M := M) 0 v, ← mapDomain_fst_levelDifferential H,
      ← mapDomain_fst_levelDifferential H, hsq, map_zero]
  have hinj := Finsupp.mapDomain_injective (M := R) (Subtype.val_injective (p := (· ∈ S)))
  obtain ⟨v, hv, hne⟩ := exists_cycle_of_odd (foldedDifferential fun x y : S => c x y)
    (fun v => hinj (by
      rw [← foldedDifferential_mapDomain hS, ← foldedDifferential_mapDomain hS, hsq₁,
        Finsupp.mapDomain_zero])) hodd (by
      have := Fintype.ofFinite S
      rw [← Module.finrank_eq_rank, Module.finrank_finsupp_self, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card])
  have hv' : foldedDifferential c (v.mapDomain Subtype.val) = 0 := by
    rw [foldedDifferential_mapDomain hS, hv, Finsupp.mapDomain_zero]
  have hne' : ∀ r : R, r • v.mapDomain Subtype.val ∈ LinearMap.range (foldedDifferential c) →
      r = 0 := fun r ⟨w, hw⟩ => hne r ⟨w.subtypeDomain (· ∈ S), by
    rw [← subtypeDomain_foldedDifferential hS, hw]
    ext y
    simp [Finsupp.mapDomain_apply Subtype.val_injective]⟩
  set u := v.mapDomain Subtype.val
  have hpart : ∀ k : ℤ, foldedDifferential c (u.filter fun x => 2 ∣ k - M x) = 0 := fun k => by
    rw [folded_filter H, hv', Finsupp.filter_zero]
  have hsupp : ∀ k : ℤ, (u.filter fun x => 2 ∣ k - M x) ∈
      Finsupp.supported R R {x | 2 ∣ k - M x} := fun k =>
    (Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
  -- one of the two parts of `u` by parity is still free
  obtain ⟨p, hp⟩ : ∃ p : ℤ, ∀ r : R,
      r • u.filter (fun x => 2 ∣ p - M x) ∈ LinearMap.range (foldedDifferential c) → r = 0 := by
    by_contra h
    push Not at h
    obtain ⟨r₀, h₀, hr₀⟩ := h 0
    obtain ⟨r₁, h₁, hr₁⟩ := h 1
    refine mul_ne_zero hr₀ hr₁ (hne' _ ?_)
    have hu : u.filter (fun x => 2 ∣ 0 - M x) + u.filter (fun x => 2 ∣ 1 - M x) = u := by
      conv_rhs => rw [← Finsupp.filter_add_filter_not u fun x => 2 ∣ 0 - M x]
      congr 1
      ext x
      simp only [Finsupp.filter_apply]
      exact if_congr (by omega) rfl rfl
    rw [← hu, smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ h₀
    · rw [mul_smul]
      exact Submodule.smul_mem _ _ h₁
  exact ⟨_, fun P hP h0 => hP (eq_zero_of_smul_lift H (hsupp p) (hpart p) hp h0)⟩

/-- **The tower has one bottom when an odd number of generators form a closed set.** -/
theorem existsUnique_isTowerBottom_of_odd [_root_.IsDomain R]
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (S : Set G) (hS : ∀ x y n, c x y n ≠ 0 → (x ∈ S ↔ y ∈ S)) (hodd : Odd S.ncard) (a : ℚ) :
    ∃! d, IsLevelTowerBottom c M a d :=
  have ⟨h, hh⟩ := exists_forall_smul_ne_zero_of_odd H hsq S hS hodd
  existsUnique_isTowerBottom H a ⟨h, fun r hr => hh (C r) (by simpa using hr)⟩

end FloerAnalysis.GradedTower

end
