/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Independence
import Canon.Lemmas.Homfly.FramedSkein.Cables.Reversal
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The curves `A_m` satisfy no polynomial relation

For generic parameters the products of the power sums and their flips are independent, and by
Newton's identities and the flip the curves `A_m`, `|m| ≤ N`, generate the same algebra as those
of the same degrees.  A surjective endomorphism of a Noetherian ring is injective, so the curves
are algebraically independent.

## Main results

* `Homfly.FramedAnnulus.injective_of_apply_X_windingClosure`: freeness.
-/

open Finset MvPolynomial Homfly.Cables
open EllipticHall (qDiff qDiff_ne_zero)
open EllipticHall.Difference (Coeff)

noncomputable section

namespace Homfly.FramedAnnulus

/-- A surjective endomorphism of a Noetherian ring is injective. -/
theorem injective_of_surjective_endomorphism {R : Type*} [CommRing R] [IsNoetherianRing R]
    (g : R →+* R) (hg : Function.Surjective g) : Function.Injective g := by
  let F : ℕ →o Submodule R R := ⟨fun n => RingHom.ker (g ^ n), monotone_nat_of_le_succ
    fun n x hx => by
    rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply] at *
    rw [hx, map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R) F
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (show Function.Surjective (g ^ n : R →+* R) from by
    rw [RingHom.coe_pow]; exact hg.iterate n) x
  have hy : y ∈ F (n + 1) := by
    rw [show (F (n + 1) : Submodule R R) = RingHom.ker (g ^ (n + 1)) from rfl]
    rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hx
  rw [← hn (n + 1) (Nat.le_succ n)] at hy
  exact RingHom.mem_ker.1 hy

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The flip as a homomorphism of algebras. -/
def flipAlgHom : AnnulusAlgebra v s →ₐ[K] AnnulusAlgebra v s :=
  AlgHom.ofLinearMap (Cables.flip _ _ _) (map_flipAcross_one _ _ _) (map_flipAcross_mul _ _ _)

/-- The homomorphism is the flip. -/
theorem flipAlgHom_apply (x : AnnulusAlgebra v s) : flipAlgHom x = Cables.flip _ _ _ x :=
  rfl

/-- The curves with positive crossings are the curves `A_m`. -/
theorem curve_pred_eq_windingClosure (k : ℕ) :
    curve v s k (k - 1) = windingClosure v s (k : ℤ) := by
  rw [windingClosure, if_pos (Int.natCast_nonneg k)]
  have e : crossingWord k (k - 1) = List.ofFn fun l : Fin (k - 1) => (l, true) :=
    congrArg List.ofFn (funext fun l => Prod.ext rfl (decide_eq_true l.isLt))
  rw [curve, e]
  rfl

variable [CharZero K] (hq : ∀ n : ℤ, n ≠ 0 → qDiff s n ≠ 0)

include hq in
/-- A subalgebra holds the power sums up to a degree exactly when it holds the curves `A_m`. -/
theorem curve_mem_iff_powerSum_mem (S : Subalgebra K (AnnulusAlgebra v s)) (N : ℕ) :
    (∀ k, 0 < k → k ≤ N → curve v s k (k - 1) ∈ S) ↔
      ∀ k, 0 < k → k ≤ N → powerSum v s k ∈ S := by
  constructor <;> intro h k
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkN
      have hrest : ∑ j ∈ Ico 1 k, (qDiff s 1 * qDiff s j) •
          (powerSum v s j * curve v s (k - j) (k - j - 1)) ∈ S :=
        sum_mem fun j hj => by
          obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
          exact S.smul_mem (mul_mem (ih j hj2 hj1 (by omega)) (h _ (by omega) (by omega))) _
      have h1 := sub_mem (S.smul_mem (h k hk hkN) ((k : K) * qDiff s 1)) hrest
      rw [newton_last v s hq hk, add_sub_cancel_right] at h1
      simpa [smul_smul, inv_mul_cancel₀ (hq k (by omega))] using S.smul_mem h1 (qDiff s k)⁻¹
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkN
      have hrest : ∑ j ∈ Ico 1 k, (qDiff s 1 * qDiff s j) •
          (powerSum v s j * curve v s (k - j) (k - j - 1)) ∈ S :=
        sum_mem fun j hj => by
          obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
          exact S.smul_mem (mul_mem (h j hj1 (by omega))
            (ih _ (by omega) (by omega) (by omega))) _
      have h1 := add_mem (S.smul_mem (h k hk hkN) (qDiff s k)) hrest
      rw [← newton_last v s hq hk] at h1
      have hm : (k : K) * qDiff s 1 ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (hq 1 one_ne_zero)
      have h2 := S.smul_mem h1 ((k : K) * qDiff s 1)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at h2

omit [CharZero K] in
/-- A subalgebra holds elements of both signs as soon as it and its preimage under the flip hold
those of positive degree. -/
theorem forall_signed_iff (S : Subalgebra K (AnnulusAlgebra v s)) (N : ℕ)
    (y : ℤ → AnnulusAlgebra v s) (hy : ∀ k : ℕ, 0 < k → y (-(k : ℤ)) = Cables.flip _ _ _ (y k)) :
    (∀ m : ℤ, m ≠ 0 → m.natAbs ≤ N → y m ∈ S) ↔
      (∀ k : ℕ, 0 < k → k ≤ N → y k ∈ S) ∧ ∀ k : ℕ, 0 < k → k ≤ N → y k ∈ S.comap flipAlgHom := by
  refine ⟨fun h => ⟨fun k hk hkN => h k (by omega) (by simpa using hkN), fun k hk hkN => ?_⟩,
    fun h m hm hmN => ?_⟩
  · rw [Subalgebra.mem_comap, flipAlgHom_apply, ← hy k hk]
    exact h _ (by omega) (by simpa using hkN)
  · rcases Int.natAbs_eq m with e | e <;> rw [e]
    · exact h.1 _ (Int.natAbs_pos.2 hm) hmN
    · rw [hy _ (Int.natAbs_pos.2 hm), ← flipAlgHom_apply, ← Subalgebra.mem_comap]
      exact h.2 _ (Int.natAbs_pos.2 hm) hmN

include hq in
/-- A subalgebra holds the signed power sums up to a degree exactly when it holds the curves. -/
theorem windingClosure_mem_iff_signedPowerSum_mem (S : Subalgebra K (AnnulusAlgebra v s)) (N : ℕ) :
    (∀ m : ℤ, m ≠ 0 → m.natAbs ≤ N → windingClosure v s m ∈ S) ↔
      ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ N → signedPowerSum v s m ∈ S := by
  rw [forall_signed_iff S N (windingClosure v s) fun k hk => (flip_windingClosure v s
      (by omega : (k : ℤ) ≠ 0)).symm,
    forall_signed_iff S N (signedPowerSum v s) fun k hk => by simp [signedPowerSum, hk]]
  have e : ∀ (T : Subalgebra K (AnnulusAlgebra v s)),
      (∀ k : ℕ, 0 < k → k ≤ N → signedPowerSum v s k ∈ T) ↔
        ∀ k : ℕ, 0 < k → k ≤ N → powerSum v s k ∈ T := fun T =>
    forall₃_congr fun k hk _ => by simp [signedPowerSum, hk]
  simp only [e, ← curve_mem_iff_powerSum_mem hq, curve_pred_eq_windingClosure]

variable [Algebra Coeff K] [IsFractionRing Coeff K]
  (hs : (s : K) = algebraMap Coeff K (X 0)) (hv : (v : K) = algebraMap Coeff K (X 1))

include hs hv in
/-- **The curves `A_m`, `m ≠ 0`, satisfy no polynomial relation.** -/
theorem injective_of_apply_X_windingClosure
    {Θ : MvPolynomial {m : ℤ // m ≠ 0} K →ₐ[K] AnnulusAlgebra v s}
    (hΘ : ∀ m, Θ (X m) = windingClosure v s m) : Function.Injective Θ := by
  let _ : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  have hgen := fun n (hn : n ≠ 0) => TorusAlgebra.zpow_ne_one_of_isFractionRing hs hn
  have hq : ∀ n : ℤ, n ≠ 0 → qDiff s n ≠ 0 := fun n hn => qDiff_ne_zero s hgen hn
  obtain ⟨P, h0, hP⟩ := TorusAlgebra.exists_slopeFamily (v := v) hgen
  have hli := linearIndependent_prod_signedPowerSum hs hv hP
    (TorusAlgebra.satisfiesBracket_slopeFamily hgen h0 hP)
  -- the signed power sums satisfy no relation
  let L : ({m : ℤ // m ≠ 0} →₀ ℕ) → {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} := fun d =>
    ⟨((Finsupp.toMultiset d).map Subtype.val).sort (· ≤ ·), Multiset.pairwise_sort _ _, fun h => by
      obtain ⟨m, -, e⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 h)
      exact m.2 e⟩
  have hL : Function.Injective L := fun d d' h => by
    have h' := congrArg (fun l : {l : List ℤ // _} => ((l.1 : List ℤ) : Multiset ℤ)) h
    simp only [L, Multiset.sort_eq] at h'
    exact Multiset.toFinsupp.symm.injective (Multiset.map_injective Subtype.val_injective h')
  have hY : Function.Injective
      (aeval fun m : {m : ℤ // m ≠ 0} => signedPowerSum v s m : _ →ₐ[K] AnnulusAlgebra v s) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [aeval_def, eval₂_eq] at hp
    have hprod : ∀ d : {m : ℤ // m ≠ 0} →₀ ℕ, ((L d).1.map (signedPowerSum v s)).prod =
        ∏ m ∈ d.support, signedPowerSum v s m ^ d m := fun d => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map,
        Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
      exact Finset.prod_congr rfl fun m _ => by simp [Finsupp.count_toMultiset]
    have h := linearIndependent_iff'.1 (hli.comp L hL) p.support (fun d => p.coeff d) (by
      simp only [Function.comp_apply, hprod, Algebra.smul_def]
      exact hp)
    ext d
    by_cases hd : d ∈ p.support
    · simpa using h d hd
    · simpa using notMem_support_iff.1 hd
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨S, p, rfl⟩ := exists_finset_rename p
  set N := S.sup fun m => m.1.natAbs
  let T := {m : {m : ℤ // m ≠ 0} // m.1.natAbs ≤ N}
  have : Finite T := by
    refine Finite.of_injective (β := Set.Icc (-(N : ℤ)) N) (fun m => ⟨m.1.1, ?_⟩) fun a b h => ?_
    · have := m.2
      simp only [Set.mem_Icc]
      omega
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  let Yt : MvPolynomial T K →ₐ[K] AnnulusAlgebra v s := aeval fun m => signedPowerSum v s m.1
  have hYt : Function.Injective Yt := by
    have e : Yt = (aeval fun m : {m : ℤ // m ≠ 0} => signedPowerSum v s m).comp
        (rename Subtype.val) := algHom_ext fun m => by simp [Yt]
    rw [e]
    exact hY.comp (rename_injective _ Subtype.val_injective)
  have hw : ∀ m : T, windingClosure v s m.1 ∈ Yt.range := fun m =>
    (windingClosure_mem_iff_signedPowerSum_mem hq _ N).2
      (fun k hk hkN => (AlgHom.mem_range _).2 ⟨X ⟨⟨k, hk⟩, hkN⟩, by simp [Yt]⟩) _ m.1.2 m.2
  choose g hg using hw
  have eA : Yt.comp (aeval g) = Θ.comp (rename Subtype.val) := algHom_ext fun m => by
    simpa [hΘ, rename_X] using hg m
  have hsurj : Function.Surjective (aeval g : MvPolynomial T K →ₐ[K] MvPolynomial T K) := by
    refine AlgHom.range_eq_top _ |>.1 (top_le_iff.1 ?_)
    rw [← adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨m, rfl⟩
    obtain ⟨r, hr⟩ := (windingClosure_mem_iff_signedPowerSum_mem hq
      (Yt.comp (aeval g)).range N).1
      (fun k hk hkN => (AlgHom.mem_range _).2 ⟨X ⟨⟨k, hk⟩, hkN⟩, by simpa using hg ⟨⟨k, hk⟩, hkN⟩⟩)
      _ m.1.2 m.2
    exact ⟨r, hYt (by simpa [Yt] using hr)⟩
  have hinj : Function.Injective (Θ.comp (rename (Subtype.val : T → {m : ℤ // m ≠ 0}))) := by
    rw [← eA]
    exact hYt.comp (injective_of_surjective_endomorphism (aeval g).toRingHom hsurj)
  let ι : {m // m ∈ S} → T := fun m => ⟨m.1, Finset.le_sup (f := fun m => m.1.natAbs) m.2⟩
  have h := hinj (a₁ := rename ι p) (a₂ := 0) (by
    rw [map_zero, AlgHom.comp_apply, rename_rename]
    exact hp)
  rw [show (Subtype.val : {m // m ∈ S} → {m : ℤ // m ≠ 0}) = Subtype.val ∘ ι from rfl,
    ← rename_rename, h, map_zero]

end Homfly.FramedAnnulus
