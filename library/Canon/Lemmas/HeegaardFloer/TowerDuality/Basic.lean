/-
The part of one parity of a folded cycle is a cycle.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The part of one parity of a folded cycle is a cycle

## Main results

* `FloerAnalysis.GradedTower.folded_filter_cycle`: the part of one parity of a folded cycle is a
  cycle.
* `FloerAnalysis.GradedTower.exists_filter_eq_add`: a decomposition into a part on a set and a
  boundary may be taken in one parity.
* `FloerAnalysis.GradedTower.projection_mem_range_iff`: the image in the plus complex of a
  combination of degree `k` is a boundary exactly if its folding is one up to generators of degree
  above `k`.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

variable {G : Type*} [Finite G]

section Ring

variable {R : Type*} [CommRing R] {c : G → G → ℤ → R} {M : G → ℤ}

variable (H : IsGradedBy c M)
include H

/-- The part of one parity of a folded cycle is a cycle. -/
theorem folded_filter_cycle [DecidableRel ((· ∣ ·) : ℤ → ℤ → Prop)] (k : ℤ) {w : G →₀ R}
    (hw : foldedDifferential c w = 0) :
    foldedDifferential c (w.filter fun x => (2 : ℤ) ∣ k - M x) = 0 := by
  convert folded_filter H k w using 1
  · congr 2
  · rw [hw, Finsupp.filter_zero]

open Classical in
/-- A decomposition into a part on a set and a boundary may be taken in one parity. -/
theorem exists_filter_eq_add {S : Set G} {k : ℤ} {w : G →₀ R}
    (hw : w ∈ Finsupp.supported R R {x | 2 ∣ k - M x})
    (h : w ∈ Finsupp.supported R R S ⊔ LinearMap.range (foldedDifferential c)) :
    ∃ t z, t ∈ Finsupp.supported R R (S ∩ {x | 2 ∣ k - M x}) ∧
      z ∈ Finsupp.supported R R {x | 2 ∣ k + 1 - M x} ∧ t + foldedDifferential c z = w := by
  obtain ⟨t, ht, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨t.filter fun x => (2 : ℤ) ∣ k - M x, z.filter fun x => (2 : ℤ) ∣ k + 1 - M x,
    (Finsupp.mem_supported' R _).2 fun x hx => ?_,
    (Finsupp.mem_supported' R _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx, ?_⟩
  · rw [Finsupp.filter_apply]
    split_ifs with hp
    · exact (Finsupp.mem_supported' R _).1 ht x fun hS => hx ⟨hS, hp⟩
    · rfl
  · rw [folded_filter H, add_sub_cancel_right, ← Finsupp.filter_add]
    exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx => hw (Finsupp.mem_support_iff.2 hx)

/-- The image in the plus complex of a combination of degree `k` is a boundary exactly if its
folding is one up to generators of degree above `k`. -/
theorem projection_mem_range_iff {k : ℤ} {v : G × Flavour.infinity.levels →₀ R}
    (hv : v ∈ Finsupp.supported R R {p | levelDegree M p = k}) :
    plusProjection R G v ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) ↔
      (Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G)) v ∈ Finsupp.supported R
        R {x | 2 ∣ k - M x ∧ M x ≤ k}ᶜ ⊔
        LinearMap.range (foldedDifferential c) := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    let ι : G × Flavour.plus.levels → G × Flavour.infinity.levels :=
      fun p => (p.1, ⟨(p.2 : ℤ), trivial⟩)
    have hι : Function.Injective ι := fun p q h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (Subtype.ext (congrArg (fun i : Flavour.infinity.levels => (i : ℤ)) h₂))
    set u₁ := u.filter fun p => levelDegree M p = k + 1
    set u' := Finsupp.mapDomain ι u₁
    have hproj : plusProjection R G u' = u₁ := Finsupp.ext fun ⟨x, i⟩ => by
      rw [projection_apply]
      exact Finsupp.mapDomain_apply hι u₁ (x, i)
    have hu' : u' ∈ Finsupp.supported R R {p | levelDegree M p = k + 1} := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
      by_contra hne
      exact Finsupp.mem_support_iff.1 hq (Finsupp.filter_apply_neg _ _ hne)
    have hd : (levelDifferential c Flavour.infinity.levels) u' ∈ Finsupp.supported R R
      {p | levelDegree M p = k} := by
      have := differential_mem H hu'
      rwa [add_sub_cancel_right] at this
    have h0 : plusProjection R G (v - (levelDifferential c Flavour.infinity.levels) u') = 0 := by
      rw [map_sub, projection_differential H, hproj, (H.lowersByOne _).map_filter, hu,
        add_sub_cancel_right, ← projection_filter H,
        (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) v).2
          fun p hp => hv (Finsupp.mem_support_iff.2 hp), sub_self]
    refine Submodule.mem_sup.2 ⟨(Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels →
      G)) (v - (levelDifferential c Flavour.infinity.levels) u'), fun x hx => ?_,
        foldedDifferential c ((Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G))
          u'),
      ⟨_, rfl⟩, ?_⟩
    · obtain ⟨⟨y, i⟩, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      have hdeg : levelDegree M (y, i) = k := sub_mem hv hd hp
      rintro ⟨-, hle : M y ≤ k⟩
      have hi : (0 : ℤ) ≤ i := by
        simp only [levelDegree] at hdeg
        omega
      have := DFunLike.congr_fun h0 (y, ⟨(i : ℤ), hi⟩)
      rw [projection_apply] at this
      exact Finsupp.mem_support_iff.1 hp this
    · rw [← mapDomain_fst_levelDifferential H, ← map_add, sub_add_cancel]
  · intro h
    obtain ⟨t, z, ht, hz, htz⟩ := exists_filter_eq_add H (fold_mem hv) h
    refine ⟨plusProjection R G (liftDegree M (k + 1) z), ?_⟩
    have ht' : t ∈ Finsupp.supported R R {x | 2 ∣ k - M x} :=
      Finsupp.supported_mono Set.inter_subset_right ht
    have hd : (levelDifferential c Flavour.infinity.levels) (liftDegree M (k + 1) z) ∈
      Finsupp.supported R R {p | levelDegree M p = k} := by
      have := differential_mem H (lift_mem (M := M) hz)
      rwa [add_sub_cancel_right] at this
    have hv' : v = liftDegree M k t + (levelDifferential c Flavour.infinity.levels) (liftDegree M
      (k + 1) z) := by
      refine eq_of_fold_eq hv (add_mem (lift_mem ht') hd) ?_
      rw [map_add, fold_lift, mapDomain_fst_levelDifferential H, fold_lift, htz]
    rw [← projection_differential H, hv', map_add, eq_comm, add_eq_right]
    refine Finsupp.ext fun ⟨x, i⟩ => ?_
    rw [projection_apply, Finsupp.zero_apply]
    by_contra hne
    have hp := Finsupp.mem_support_iff.2 hne
    have hdeg : M x + 2 * (i : ℤ) = k := lift_mem ht' hp
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    obtain rfl : y = x := congrArg Prod.fst hxy
    have hi : (0 : ℤ) ≤ i := i.2
    exact (ht hy).1 ⟨(ht hy).2, by omega⟩

end Ring

end FloerAnalysis.GradedTower

end
