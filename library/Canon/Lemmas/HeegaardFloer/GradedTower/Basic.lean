/-
Definitions and first lemmas: the tower of a graded complex with levels.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact.Basic
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The tower of a graded complex with levels: definitions and first lemmas

## Main results

* `FloerAnalysis.GradedTower.isInternal_piece`, `FloerAnalysis.GradedTower.X_smul_mem_piece`.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- The counts lower the degree `M x + 2 i` of `[x, i]` by one and vanish at negative levels. -/
structure IsGradedBy (c : G → G → ℤ → R) (M : G → ℤ) : Prop where
  /-- No count at a negative multiplicity. -/
  eq_zero_of_neg : ∀ x y n, n < 0 → c x y n = 0
  /-- A count from `[x, i]` to `[y, i - n]` lowers the degree by one. -/
  degree_eq : ∀ x y n, c x y n ≠ 0 → M x - M y + 2 * n = 1

variable (H : IsGradedBy c M)

include H

omit [Finite G] in
/-- Between two generators at most one multiplicity counts. -/
theorem IsGradedBy.finite (x y : G) : {n | c x y n ≠ 0}.Finite :=
  Set.Subsingleton.finite fun n hn m hm => by
    have := H.degree_eq x y n hn
    have := H.degree_eq x y m hm
    omega

/-- `U` commutes with the differential of every flavour. -/
theorem IsGradedBy.commute (f : Flavour) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) :=
  commute_lowerLevel f (fun x y i _ => finite_of_finite H.finite _ x y i) H.eq_zero_of_neg

/-- The differential has degree `-1`. -/
theorem IsGradedBy.lowersByOne (L : Set ℤ) :
    LowersByOne (levelDifferential c L) (levelDegree M) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hne
  rw [levelDifferential_single_apply (fun x y i _ => finite_of_finite H.finite _ x y i),
    one_mul] at hne
  have := H.degree_eq x y _ hne
  simp only [levelDegree]
  omega

/-- **The homology of a flavour is the direct sum of its homogeneous pieces.** -/
theorem isInternal_piece (f : Flavour) :
    DirectSum.IsInternal
      (homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels) (levelDegree M)) :=
  isInternal_homologyPiece (H.commute f) (H.lowersByOne _)

/-- **`U` lowers the degree by two.** -/
theorem X_smul_mem_piece (f : Flavour) {k : ℤ}
    {g : polynomialHomology (lowerLevel R G f.levels) (levelDifferential c f.levels)}
    (hg : g ∈ homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels)
      (levelDegree M) k) :
    (X : R[X]) • g ∈ homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels)
      (levelDegree M) (k - 2) := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute f) hg
  rw [X_smul_cycleClass (H.commute f) v hv]
  refine cycleClass_mem_piece (H.commute f) ((Finsupp.mem_supported' R _).2 fun ⟨y, j⟩ hp => ?_)
  rw [lowerLevel_eq, levelShift_apply]
  split_ifs with hj
  · refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = k) => hp ?_
    simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
    omega
  · rfl

/-- **`HF⁺` vanishes in low degrees.** -/
theorem exists_piece_eq_bot : ∃ k₀, ∀ k < k₀, levelPlusPiece c M k = ⊥ := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddBelow
  refine ⟨m, fun k hk => AddSubgroup.eq_bot_iff_forall _ |>.2 fun g hg =>
    eq_zero_of_mem_piece (H.commute Flavour.plus) (fun ⟨x, i, hi⟩ e => ?_) hg⟩
  have := hm ⟨x, rfl⟩
  have : (0 : ℤ) ≤ i := hi
  simp only [levelDegree] at e
  omega

omit H [Finite G] in
/-- The quotient map is the shift by zero. -/
theorem plusProjection_eq : plusProjection R G =
    levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels := by
  classical
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [plusProjection, levelShift, Finsupp.linearCombination_single, add_zero]

/-- The quotient map is a chain map. -/
theorem projection_differential (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (levelDifferential c _ v) =
      levelDifferential c _ (plusProjection R G v) := by
  rw [plusProjection_eq]
  refine levelShift_levelDifferential (fun x y i _ => finite_of_finite H.finite _ x y i)
    (fun x y i _ => finite_of_finite H.finite _ x y i) H.eq_zero_of_neg 0 (fun i _ k hk => ?_) v
  have h0 : (0 : ℤ) ≤ k := hk
  change ((k : ℤ) - 0 ∈ Set.univ ↔ (0 : ℤ) ≤ i + 0) ∨ i + 0 < k
  simp only [Set.mem_univ, true_iff]
  omega

omit H [Finite G] in
/-- A coordinate of the quotient map. -/
theorem projection_apply (v : G × Flavour.infinity.levels →₀ R) (x : G)
    (i : Flavour.plus.levels) :
    plusProjection R G v (x, i) = v (x, ⟨(i : ℤ), trivial⟩) := by
  rw [plusProjection_eq, levelShift_apply,
    dif_pos (show (i : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)]
  simp only [sub_zero]

open Classical in
/-- The quotient map keeps the parts of a degree. -/
theorem projection_filter (v : G × Flavour.infinity.levels →₀ R) (k : ℤ) :
    plusProjection R G (v.filter fun p => levelDegree M p = k) =
      (plusProjection R G v).filter fun p => levelDegree M p = k := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  rw [projection_apply, Finsupp.filter_apply, Finsupp.filter_apply, projection_apply]
  rfl

/-- A homogeneous class that no scalar kills has one of every degree with the same parity above
it. -/
theorem exists_mem_infinityPiece_add {k : ℤ} {h : (levelHomology c Flavour.infinity.levels)}
    (hh : h ∈ levelInfinityPiece c M k) (hne : ∀ r : R, r ≠ 0 → C r • h ≠ 0) (j : ℕ) :
    ∃ h' ∈ levelInfinityPiece c M (k + 2 * j), ∀ r : R, r ≠ 0 → C r • h' ≠ 0 := by
  induction j with
  | zero => exact ⟨h, by simpa using hh, hne⟩
  | succ j ih =>
    obtain ⟨g, hg, hgne⟩ := ih
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hg
    let T := levelShift R G 1 Flavour.infinity.levels Flavour.infinity.levels
    have hfI := fun x y i (_ : i ∈ Flavour.infinity.levels) =>
      finite_of_finite (c := c) H.finite Flavour.infinity.levels x y i
    have hT : levelDifferential c _ (T v) = 0 := by
      rw [← levelShift_levelDifferential hfI hfI H.eq_zero_of_neg 1
        (fun i _ k _ => Or.inl ⟨fun _ => trivial, fun _ => trivial⟩) v, hv, map_zero]
    have hsupp : T v ∈ Finsupp.supported R R
        {p | levelDegree M p = k + 2 * ((j + 1 : ℕ) : ℤ)} := by
      refine (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_
      rw [levelShift_apply, dif_pos (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial)]
      refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = _) => hp ?_
      simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
      push_cast
      omega
    refine ⟨_, cycleClass_mem_piece (H.commute Flavour.infinity) (hv := hT) hsupp,
      fun r hr h0 => hgne r hr ?_⟩
    have hUT : lowerLevel R G Flavour.infinity.levels (T v) = v := by
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      rw [lowerLevel_eq, levelShift_apply,
        dif_pos (show (i : ℤ) - -1 ∈ Flavour.infinity.levels from trivial), levelShift_apply,
        dif_pos (show (i : ℤ) - -1 - 1 ∈ Flavour.infinity.levels from trivial)]
      simp
    have hX : (X : R[X]) • cycleClass (H.commute Flavour.infinity) (T v) hT =
        cycleClass (H.commute Flavour.infinity) v hv := by
      rw [X_smul_cycleClass (H.commute Flavour.infinity)]
      exact cycleClass_eq _ (by rw [hUT, sub_self]; exact zero_mem _)
    refine (congrArg (fun z => C r • z) hX.symm).trans ?_
    refine ((smul_smul _ _ _).trans ((congrArg (fun q : R[X] => q • _) (mul_comm _ _)).trans
      (smul_smul _ _ _).symm)).trans ?_
    exact ((congrArg (fun z => (X : R[X]) • z) h0).trans (smul_zero _))

end GradedTower

end FloerAnalysis

end
