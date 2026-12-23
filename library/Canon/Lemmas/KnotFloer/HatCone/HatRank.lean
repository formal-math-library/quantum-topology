/-
The ranks of the hat groups of the classes of a surgery, from its plus cones.
-/
import Canon.Lemmas.KnotFloer.HatCone.ConeKilled
import Canon.Lemmas.KnotFloer.HatCone.Consequences
import Canon.Lemmas.KnotFloer.HatCone.Rank
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeLabels
import Mathlib.FieldTheory.Finiteness

/-!
# Equal plus homology for two denominators

The hat group of all classes of `p / q` is the kernel and cokernel of the map of the hat cone, and
is read from the plus cones as modules.  So cones with one numerator and isomorphic homology have
hat groups of one rank.  For two positive slopes this makes every hook a line; for opposite
slopes, when `V₀ = 0` and `v̂₀ = ĥ₀`, it makes them opposite or every hook a line.

## Main results

* `KnotFloer.HatCone.prod_killedCard_eq`: the rank of all classes.
* `KnotFloer.HatCone.finrank_hatSpace_eq_one_of_same_numerator`
* `KnotFloer.HatCone.eq_or_finrank_hatSpace_eq_one_of_opposite`
-/

noncomputable section

open Finsupp HeegaardFloer Module

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)

/-- The hat groups of all classes of `p / q` together: the kernel and the cokernel of the map
of the hat cone. -/
theorem prod_killedCard_eq {p q ν μ M : ℤ} (hq : 0 < q) (hp : p ≠ 0)
    (hv : ∀ s, vHat hcol s = 0 ↔ s < ν) (hh : ∀ s, hHat hcol hC s = 0 ↔ -μ < s)
    (hM : ∀ s, M ≤ |s| → finrank (ZMod 2) (hatSpace C s) = 1) :
    ∏ i : Fin p.natAbs, killedCard (ZMod 2)
        (coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1) =
      2 ^ (finrank (ZMod 2) (LinearMap.ker (hatConeMap hcol hC (fun n => n / q) p)) +
        finrank (ZMod 2)
          ((ℤ →₀ ZMod 2) ⧸ LinearMap.range (hatConeMap hcol hC (fun n => n / q) p))) := by
  obtain ⟨h₁, h₂, -⟩ := coneIndex_eq (V := fun s => hatSpace C s) (p := p) hq hv hh hM
  obtain ⟨e⟩ := nonempty_coneHomology_classes C hC (fun n => n / q) hp
  rw [← killedCard_directSum, ← killedCard_congr e, killedCard_coneHomology hcol hC, pow_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (Module.natCard_eq_pow_finrank (K := ZMod 2)).trans (by rw [Nat.card_zmod])
  · exact (Module.natCard_eq_pow_finrank (K := ZMod 2)).trans (by rw [Nat.card_zmod])

/-- The hat groups of all classes for two denominators with isomorphic plus homology along a
bijection have one rank. -/
theorem finrank_eq_of_equiv {p p' q q' ν μ M : ℤ} (hq : 0 < q) (hq' : 0 < q') (hp : p ≠ 0)
    (hp' : p' ≠ 0) (hv : ∀ s, vHat hcol s = 0 ↔ s < ν) (hh : ∀ s, hHat hcol hC s = 0 ↔ -μ < s)
    (hM : ∀ s, M ≤ |s| → finrank (ZMod 2) (hatSpace C s) = 1)
    (π : Fin p.natAbs ≃ Fin p'.natAbs)
    (hequiv : ∀ i : Fin _, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1)
      (coneHomologyDegree C hC (fun k => ((π i : ℤ) + p' * k) / q') 1)) :
    finrank (ZMod 2) (LinearMap.ker (hatConeMap hcol hC (fun n => n / q) p)) +
        finrank (ZMod 2)
          ((ℤ →₀ ZMod 2) ⧸ LinearMap.range (hatConeMap hcol hC (fun n => n / q) p)) =
      finrank (ZMod 2) (LinearMap.ker (hatConeMap hcol hC (fun n => n / q') p')) +
        finrank (ZMod 2)
          ((ℤ →₀ ZMod 2) ⧸ LinearMap.range (hatConeMap hcol hC (fun n => n / q') p')) := by
  refine Nat.pow_right_injective le_rfl ?_
  simp only
  rw [← prod_killedCard_eq hcol hC hq hp hv hh hM,
    ← prod_killedCard_eq hcol hC hq' hp' hv hh hM]
  refine Fintype.prod_equiv π _ _ fun i => ?_
  obtain ⟨φ, -, -⟩ := hequiv i
  exact killedCard_congr φ

include hcol in
/-- If the sum of the excess dimensions of the hooks vanishes, each is a line. -/
theorem finrank_hatSpace_eq_one_of_sum {M : ℤ}
    (hM : ∀ s, M ≤ |s| → finrank (ZMod 2) (hatSpace C s) = 1)
    (h : ∑ s ∈ Finset.Ico (-M) M, ((finrank (ZMod 2) (hatSpace C s) : ℤ) - 1) = 0) (s : ℤ) :
    finrank (ZMod 2) (hatSpace C s) = 1 := by
  by_cases hs : s ∈ Finset.Ico (-M) M
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
      have := one_le_finrank hcol t; omega).1 h s hs
    omega
  · refine hM s ?_
    rw [Finset.mem_Ico] at hs
    rcases abs_cases s with h1 | h1 <;> omega

include hcol in
/-- **Two positive slopes with one numerator.**  If `P / q` and `P / q'`, `q ≠ q'`, have classes
with isomorphic plus homology along a bijection, every hook has the homology of a point. -/
theorem finrank_hatSpace_eq_one_of_same_numerator {P q q' : ℤ} (hP : 0 < P) (hq : 0 < q)
    (hq' : 0 < q') (hne : q ≠ q') (π : Fin P.natAbs ≃ Fin P.natAbs)
    (hequiv : ∀ i : Fin _, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
      (coneHomologyDegree C hC (fun k => ((π i : ℤ) + P * k) / q') 1)) (s : ℤ) :
    finrank (ZMod 2) (hatSpace C s) = 1 := by
  obtain ⟨ν, μ, hv, hh⟩ := exists_thresholds hcol hC
  obtain ⟨M, hM⟩ := exists_finrank_eq_one hcol hC
  have h := congrArg (Nat.cast (R := ℤ))
    (finrank_eq_of_equiv hcol hC hq hq' hP.ne' hP.ne' hv hh hM π hequiv)
  push_cast at h
  rw [coneRank_of_pos (V := fun s => hatSpace C s) hq hP hv hh hM,
    coneRank_of_pos (V := fun s => hatSpace C s) hq' hP hv hh hM] at h
  refine finrank_hatSpace_eq_one_of_sum hcol hM ?_ s
  set R := ∑ s ∈ Finset.Ico (-M) M, ((finrank (ZMod 2) (hatSpace C s) : ℤ) - 1)
  have hR : 0 ≤ R := Finset.sum_nonneg fun t _ => by
    have := one_le_finrank hcol t; omega
  rcases le_or_gt 0 (ν + μ - 1) with he | he
  · exact (rank_eq_natAbs_of_same_numerator hq hq' hne he hR h).1
  · rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)] at h
    exact (mul_eq_zero.1 (show (q - q') * R = 0 by linarith)).resolve_left (sub_ne_zero.2 hne)

/-- With `V₀ = 0` and `v̂₀ = ĥ₀` the functional `v̂ₛ` vanishes exactly for `s < 0`. -/
theorem vHat_eq_zero_iff (hV : vee C 0 = 0) (h0 : vHat hcol 0 = hHat hcol hC 0) (s : ℤ) :
    vHat hcol s = 0 ↔ s < 0 := by
  refine ⟨fun h => ?_, fun hs => LinearMap.ext fun a => ?_⟩
  · by_contra hs
    refine vHat_ne_zero_of_vee hcol (s := s) ?_ h
    rw [vee_eq_of_vee_zero hcol hC hV]
    omega
  · obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
    have hv := vHat_translate hU hd le_rfl (by omega : s ≤ 0 + 0) hcol
    have hh := hHat_translate hU hd le_rfl (by omega : s ≤ 0 + 0) hcol hC
    rw [h0, hh, projection_eq_zero_of_killed (0 + 0) (fun g hg => ?_) hU,
      ← verticalMap_eq_shift, ← vHat_hatClass hcol x hU hd] at hv
    · rw [LinearMap.zero_apply, ← hv]
      simp
    · have h1 : (0 : ℤ) ≤ -max 0 (C.alexander g - s) - (0 + 0) + C.alexander g := hg
      omega

/-- With `V₀ = 0` and `v̂₀ = ĥ₀` the functional `ĥₛ` vanishes exactly for `0 < s`. -/
theorem hHat_eq_zero_iff (hV : vee C 0 = 0) (h0 : vHat hcol 0 = hHat hcol hC 0) (s : ℤ) :
    hHat hcol hC s = 0 ↔ 0 < s := by
  refine ⟨fun h => ?_, fun hs => LinearMap.ext fun a => ?_⟩
  · by_contra hs
    refine hHat_ne_zero_of_vee hcol hC (s := s) ?_ h
    rw [vee_eq_of_vee_zero hcol hC hV]
    omega
  · obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
    have hv := vHat_translate hU hd hs.le (by omega : s ≤ 0 + s) hcol
    have hh := hHat_translate hU hd hs.le (by omega : s ≤ 0 + s) hcol hC
    rw [h0, hh, projection_eq_zero_of_killed (Q := (bComplex C).basis) s (fun g hg => ?_) hU,
      map_zero, zero_add] at hv
    · rw [LinearMap.zero_apply, ← hv, hHat_hatClass, horizontalMap_apply]
    · have h1 : (0 : ℤ) ≤ -max 0 (C.alexander g - s) - s := hg
      omega

include hcol in
/-- **Two slopes of opposite signs with one numerator.**  Let `V₀ = 0` and `v̂₀ = ĥ₀`.  If `P / q`
and `-P / q'` have classes with isomorphic plus homology along a bijection, then `q = q'` or
every hook has the homology of a point. -/
theorem eq_or_finrank_hatSpace_eq_one_of_opposite (hV : vee C 0 = 0)
    (h0 : vHat hcol 0 = hHat hcol hC 0) {P q q' : ℤ} (hP : P ≠ 0) (hq : 0 < q) (hq' : 0 < q')
    (π : Fin P.natAbs ≃ Fin (-P).natAbs)
    (hequiv : ∀ i : Fin _, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun k => ((i : ℤ) + P * k) / q) 1)
      (coneHomologyDegree C hC (fun k => ((π i : ℤ) + -P * k) / q') 1)) :
    q = q' ∨ ∀ s, finrank (ZMod 2) (hatSpace C s) = 1 := by
  obtain ⟨M, hM⟩ := exists_finrank_eq_one hcol hC
  have hv := vHat_eq_zero_iff hcol hC hV h0
  have hh : ∀ s, hHat hcol hC s = 0 ↔ -(0 : ℤ) < s := by
    simpa using hHat_eq_zero_iff hcol hC hV h0
  have h := congrArg (Nat.cast (R := ℤ))
    (finrank_eq_of_equiv hcol hC hq hq' hP (neg_ne_zero.2 hP) hv hh hM π hequiv)
  push_cast at h
  rw [coneRank_eq (V := fun s => hatSpace C s) hq hP le_rfl hv hh (fun _ => h0) hM,
    coneRank_eq (V := fun s => hatSpace C s) hq' (neg_ne_zero.2 hP) le_rfl hv hh (fun _ => h0) hM,
    show max (2 * (0 : ℤ) - 1) 0 = 0 by norm_num] at h
  by_cases hR : ∑ s ∈ Finset.Ico (-M) M, ((finrank (ZMod 2) (hatSpace C s) : ℤ) - 1) = 0
  · exact Or.inr (finrank_hatSpace_eq_one_of_sum hcol hM hR)
  · exact Or.inl (eq_of_rank_eq_of_nu_zero (abs_neg P).symm hR h)

end KnotFloer.HatCone

end
