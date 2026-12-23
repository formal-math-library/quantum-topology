/-
The plus homology of complexes with one generator, and diagrams without circles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# One generator

A square zero differential with coefficients in a domain on one generator is zero: the first
non-zero multiplicity would square to a non-zero coefficient.  So the plus homology of a diagram
of genus one with one generator is that of a diagram without circles, and the invariance of the
total plus group holds in every genus.

## Main results

* `FloerAnalysis.FlavourLevels.eq_zero_of_unique`: the differential vanishes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- **A square zero differential on one generator is zero.** -/
theorem eq_zero_of_unique [Subsingleton G] [_root_.IsDomain R] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0) (x y : G)
    (n : ℤ) : c x y n = 0 := by
  classical
  obtain rfl := Subsingleton.elim x y
  rcases lt_or_ge n 0 with hn | hn
  · exact hneg x x n hn
  lift n to ℕ using hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have : Finite G := Finite.of_subsingleton
    have hP : IsSummable c Flavour.plus.levels := (isSummable_hat_plus hneg).2
    have hb : BddBelow Flavour.plus.levels := bddBelow_Ici
    have hcc : ∀ a b k, k < 0 → convolve c c a b k = (0 : R) := fun a b k hk => by
      rw [convolve, Finset.Icc_eq_empty_of_lt hk]
      simp
    have : Flavour.plus.levels.OrdConnected := ordConnected_levels _
    have key := congrArg (fun T => T (Finsupp.single (x, (⟨2 * n, show (0 : ℤ) ≤ 2 * n by omega⟩ :
        Flavour.plus.levels)) (1 : R)) (x, ⟨0, le_refl (0 : ℤ)⟩))
      (levelMap_comp (L := Flavour.plus.levels) hneg hneg hP hP
        (isSummable_of_bddBelow hcc hb))
    simp only [LinearMap.comp_apply, hsq, Finsupp.coe_zero, Pi.zero_apply,
      levelMap_single_apply (isSummable_of_bddBelow hcc hb), one_mul,
      sub_zero] at key
    rw [convolve, finsum_eq_single _ x fun a ha => absurd (Subsingleton.elim a x) ha,
      Finset.sum_eq_single_of_mem (n : ℤ) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) fun k hk hkn =>
        ?_, show (2 * n : ℤ) - n = n by ring] at key
    · exact mul_self_eq_zero.1 key.symm
    · rw [Finset.mem_Icc] at hk
      rcases lt_or_gt_of_ne hkn with h | h
      · lift k to ℕ using hk.1
        rw [ih k (by omega), zero_mul]
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, (2 * n : ℤ) - k = j := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
        rw [hj, ih j (by omega), mul_zero]

/-- The differentials of `+` of admissible diagrams with one basepoint square to zero at a
generic path. -/
def HasPlusSquareZero : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsAdmissible → ∀ (A : AnalyticData D) (m : Fin D.k),
    A.HoldsForGenericPath fun J => ∀ v,
      levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) (D.w m) J (x.1 : SymmetricProductSpace D.Surface D.d)
          y.1) Flavour.plus.levels
        (levelMap (fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) (D.w m) J (x.1 : SymmetricProductSpace D.Surface D.d)
          y.1) Flavour.plus.levels v) = 0

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
