/-
The tower of the surgery cone with a positive step.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ConeParts

/-!
# The tower of a cone with a positive step

Let the shifts of the copies with consecutive labels grow without bound in both directions.  Then
for every label `n₀` the class of `A⁺_{s n₀}` at the bottom of its tower extends to a cycle of the
cone in every higher degree of the same parity, so that the degree
`coneShift n₀ - 2 V_{s n₀}` is one of the tower.

## Main results

* `KnotFloer.PlusCone.coneShift_sub_vee_mem_towerDegrees`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) {s : ℤ → ℤ}

/-- The shifts of consecutive labels are even. -/
theorem exists_halfShift (s : ℤ → ℤ) :
    ∃ σ : ℤ → ℤ, (∀ n, coneShift s 1 n = 2 * σ n) ∧ (∀ n, σ (n + 1) = σ n + s n) ∧ σ 0 = 0 := by
  refine ⟨fun n => coneShift s 1 n / 2, fun n => ?_, fun n => ?_, by simp [coneShift]⟩
  · simp only [coneShift]
    omega
  · simp only [coneShift_succ]
    omega

/-- In characteristic two the sum of `g n + g (n + 1)` over an interval of labels is the sum of
the two ends. -/
theorem sum_Ico_add_succ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (g : ℤ → V) {a b : ℤ}
    (h : a ≤ b) : ∑ n ∈ Finset.Ico a b, (g n + g (n + 1)) = g a + g b := by
  induction b, h using Int.leInduction with
  | base => simp [ZModModule.add_self]
  | succ b hab ih =>
    rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), ih]
    calc g b + g (b + 1) + (g a + g b) = g a + g (b + 1) + (g b + g b) := by abel
      _ = _ := by rw [ZModModule.add_self, add_zero]

/-- **The bottom of the tower of each `A⁺` of a cone with a positive step.**  When the shifts are
unbounded on both sides of the label `n₀`, the degree `coneShift n₀ - 2 V_{s n₀}` is one of the
tower of the cone. -/
theorem coneShift_sub_vee_mem_towerDegrees (hcol : HasSphereColumn C) (n₀ : ℤ)
    (hleft : ∀ L, ∃ a ≤ n₀, L < coneShift s 1 a) (hright : ∀ L, ∃ b, n₀ < b ∧ L < coneShift s 1 b) :
    coneShift s 1 n₀ - 2 * vee C (s n₀) ∈ towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1) := by
  classical
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  obtain ⟨σ, hσ, hσs, -⟩ := exists_halfShift s
  refine (mem_towerDegrees_cone hC).2 fun N => ?_
  set m := -vee C (s n₀) with hm
  set R := σ n₀ + m + N with hR
  obtain ⟨lo, hlo, hlo'⟩ := hleft (2 * R)
  obtain ⟨hi, hhi, hhi'⟩ := hright (2 * R)
  choose t ht using fun n => exists_towerLift hb (s n)
  have hw : ∀ n, ∃ w ∈ (columnTower C).deg (2 * (R - σ (n + 1)) + 1), (columnTower C).d w =
      (horizontalMap C (s n) hC).1 (t n (R - σ n)) - b (R - σ (n + 1)) := fun n => by
    have h := (ht n).horizontal hb hC (R - σ n)
    rw [show R - σ n - s n = R - σ (n + 1) by rw [hσs]; ring] at h
    refine (columnTower C).exists_preimage_deg (sub_mem ?_ (hb.mem_deg _)) h
    convert apply_mem_supported (isChainMap_horizontal hC).hom ((ht n).mem_deg (R - σ n)) using 4
    rw [hσs]
    ring
  choose w hwdeg hwd using hw
  set g : ℤ → (ConeBasis C s →₀ ZMod 2) := fun n =>
    coneInclA C s n (t n (R - σ n)) + coneInclB C s (n + 1) (w n) with hg
  have hgd : ∀ n, coneDifferential C hC s 1 (g n) =
      coneInclB C s n (b (R - σ n)) + coneInclB C s (n + 1) (b (R - σ (n + 1))) := fun n => by
    rw [hg]
    simp only [map_add, coneDifferential_inclA, coneDifferential_inclB]
    rw [show (aComplex C (s n)).differential (t n (R - σ n)) = 0 from (ht n).d_eq _, map_zero,
      zero_add, (ht n).map_v, add_assoc, ← map_add]
    refine congrArg (fun u => coneInclB C s n (b (R - σ n)) + coneInclB C s (n + 1) u) ?_
    have key : ∀ x y : (bComplex C).Chain, x + (x - y) = y := fun x y => by
      rw [ZModModule.sub_eq_add, ← add_assoc, ZModModule.add_self, zero_add]
    rw [show (bComplex C).differential (w n) = _ from hwd n, key]
  refine ⟨∑ n ∈ Finset.Ico lo hi, g n, sum_mem fun n _ => add_mem
    (inclA_mem_deg n ((ht n).mem_deg _) ?_) (inclB_mem_deg (n + 1) (hwdeg n) ?_), ?_, ?_⟩
  · rw [hσ, hσ]
    omega
  · rw [hσ, hσ]
    omega
  · rw [hσ] at hlo' hhi'
    rw [map_sum, Finset.sum_congr rfl fun n _ => hgd n,
      sum_Ico_add_succ (fun n => coneInclB C s n (b (R - σ n))) (by omega),
      hb.eq_zero _ (by omega), hb.eq_zero _ (by omega), map_zero, map_zero, add_zero]
  · rintro ⟨u, hu⟩
    refine ((ht n₀).isLeast_vee hb).1 ⟨readA C s n₀ u, ?_⟩
    rw [← readA_differential hC, hu, readA_pow_U, map_sum,
      Finset.sum_eq_single_of_mem n₀ (Finset.mem_Ico.2 ⟨hlo, hhi⟩) fun n _ hn => by
        rw [hg]
        simp only [map_add, readA_inclA_ne hn, readA_inclB, add_zero]]
    rw [hg]
    simp only [map_add, readA_inclA, readA_inclB, add_zero]
    rw [show R - σ n₀ = -vee C (s n₀) + N by omega]
    exact Tower.pow_U_seq (ht n₀).U_eq N _

end KnotFloer.PlusCone
