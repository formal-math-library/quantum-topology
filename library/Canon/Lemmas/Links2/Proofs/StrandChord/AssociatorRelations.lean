import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Lemmas.StrandChord.TwistAssociator
import Canon.Published2.ChordAssociator.Relations

/-!
# The relations of an associator, one by one

The proofs state the relations of an associator for series of chord diagrams on strands. Under the
isomorphism with the official completed algebra of chord diagrams the two sides of the pentagon and
hexagon relations, strong invertibility, skew symmetry and rationality are the official ones.

## Main statements

* `Published2.Links.StrandWords.chordSeriesEquiv_pentagonLeft`, `chordSeriesEquiv_pentagonRight`,
  `chordSeriesEquiv_hexagonLeft`, `chordSeriesEquiv_hexagonRight`,
  `chordSeriesEquiv_inverseHexagonLeft`, `chordSeriesEquiv_inverseHexagonRight`: the sides of the
  relations.
* `Published2.Links.StrandWords.isStronglyInvertible_iff`, `isSkewSymmetric_iff`,
  `satisfiesPentagon_iff_official`, `satisfiesHexagon_iff_official`, `satisfiesInverseHexagon_iff`:
  the relations.
* `Published2.Links.StrandWords.isRational_iff`: rational series.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.CompletedChordAlgebra
open Canon.FiniteType (Skeleton FramedChordSpace ChordSeries)

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- **`D ⊗ id`.** Adding a strand without chords behind all others is the same operation. -/
theorem chordSeriesEquiv_tensorId_official (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.tensorId x) =
      ChordAssociator.tensorId R (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_tensorId x

/-- **`id ⊗ D`.** Adding a strand without chords in front of all others is the same operation. -/
theorem chordSeriesEquiv_idTensor_official (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.idTensor x) =
      ChordAssociator.idTensor R (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_idTensor x

/-- The left-hand sides of the pentagon relation agree. -/
theorem chordSeriesEquiv_pentagonLeft (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 4 (ChordSeries.pentagonLeft Φ) =
      ChordAssociator.pentagonLeft R (chordSeriesEquiv R 3 Φ) := by
  rw [ChordSeries.pentagonLeft, map_mul, map_mul, chordSeriesEquiv_idTensor_official,
    chordSeriesEquiv_tensorId_official, chordSeriesEquiv_doubleStrand]
  rfl

/-- The right-hand sides of the pentagon relation agree. -/
theorem chordSeriesEquiv_pentagonRight (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 4 (ChordSeries.pentagonRight Φ) =
      ChordAssociator.pentagonRight R (chordSeriesEquiv R 3 Φ) := by
  rw [ChordSeries.pentagonRight, map_mul, chordSeriesEquiv_doubleStrand,
    chordSeriesEquiv_doubleStrand]
  rfl

/-- **Strong invertibility** in the sense of the proofs is the official one. -/
theorem isStronglyInvertible_iff (Φ : ChordSeries R 3) :
    ChordSeries.IsStronglyInvertible Φ ↔
      ChordAssociator.IsStronglyInvertible R (chordSeriesEquiv R 3 Φ) :=
  forall_congr' fun i => by
    rw [← chordSeriesEquiv_deleteStrand, map_eq_one_iff _ (chordSeriesEquiv R 2).injective]

/-- **Skew symmetry** in the sense of the proofs is the official one. -/
theorem isSkewSymmetric_iff (Φ : ChordSeries R 3) :
    ChordSeries.IsSkewSymmetric Φ ↔
      ChordAssociator.IsSkewSymmetric R (chordSeriesEquiv R 3 Φ) := by
  simp only [ChordSeries.IsSkewSymmetric, ChordAssociator.IsSkewSymmetric,
    ← chordSeriesEquiv_permuteStrands, ← map_mul,
    map_eq_one_iff _ (chordSeriesEquiv R 3).injective]

/-- **The pentagon relation** of the proofs is the official one. -/
theorem satisfiesPentagon_iff_official (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesPentagon Φ ↔
      ChordAssociator.SatisfiesPentagon R (chordSeriesEquiv R 3 Φ) := by
  rw [ChordAssociator.SatisfiesPentagon, ← chordSeriesEquiv_pentagonLeft,
    ← chordSeriesEquiv_pentagonRight, (chordSeriesEquiv R 4).injective.eq_iff]
  rfl

section Hexagon

variable [Algebra ℚ R]

/-- The left-hand sides of the hexagon relation agree. -/
theorem chordSeriesEquiv_hexagonLeft (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 3 (ChordSeries.hexagonLeft Φ) =
      ChordAssociator.hexagonLeft R (rMatrix R 0 1).val (chordSeriesEquiv R 3 Φ) := by
  rw [ChordSeries.hexagonLeft, map_mul, map_mul, chordSeriesEquiv_permuteStrands,
    chordSeriesEquiv_doubleStrand, chordSeriesEquiv_expHalfChord]
  rfl

/-- The right-hand sides of the hexagon relation agree. -/
theorem chordSeriesEquiv_hexagonRight (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 3 (ChordSeries.hexagonRight Φ) =
      ChordAssociator.hexagonRight R (rMatrix R 0 1).val (chordSeriesEquiv R 3 Φ) := by
  have h1 : addStrand R 1 (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (0 : Fin 3) 2).val :=
    pull_rMatrix_of_lifts R (by decide)
  have h2 : ChordAssociator.tensorId R (rMatrix R (0 : Fin 2) 1).val =
      (rMatrix R (0 : Fin 3) 1).val := pull_rMatrix_of_lifts R (by decide)
  rw [ChordAssociator.hexagonRight, h1, h2, ChordSeries.hexagonRight, map_mul, map_mul,
    chordSeriesEquiv_permuteStrands, chordSeriesEquiv_expHalfChord, chordSeriesEquiv_expHalfChord]

/-- The left-hand sides of the hexagon relation of the inverse crossing agree. -/
theorem chordSeriesEquiv_inverseHexagonLeft (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 3 (ChordSeries.inverseHexagonLeft Φ) =
      ChordAssociator.hexagonLeft R (rMatrix R 0 1)⁻¹.val (chordSeriesEquiv R 3 Φ) := by
  rw [ChordSeries.inverseHexagonLeft, map_mul, map_mul, chordSeriesEquiv_permuteStrands,
    chordSeriesEquiv_doubleStrand, chordSeriesEquiv_expNegHalfChord]
  rfl

/-- The right-hand sides of the hexagon relation of the inverse crossing agree. -/
theorem chordSeriesEquiv_inverseHexagonRight (Φ : ChordSeries R 3) :
    chordSeriesEquiv R 3 (ChordSeries.inverseHexagonRight Φ) =
      ChordAssociator.hexagonRight R (rMatrix R 0 1)⁻¹.val (chordSeriesEquiv R 3 Φ) := by
  have key : ∀ {f : CompletedChordAlgebra R (Fin 2) →ₐ[R] CompletedChordAlgebra R (Fin 3)}
      {u : (CompletedChordAlgebra R (Fin 2))ˣ} {v : (CompletedChordAlgebra R (Fin 3))ˣ},
      f u.val = v.val → f u⁻¹.val = v⁻¹.val := fun {f u v} h =>
    Units.eq_inv_of_mul_eq_one_right (by rw [← h, ← map_mul, u.inv_mul, map_one])
  have h1 : addStrand R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val = (rMatrix R (0 : Fin 3) 2)⁻¹.val :=
    key (pull_rMatrix_of_lifts R (by decide))
  have h2 : ChordAssociator.tensorId R (rMatrix R (0 : Fin 2) 1)⁻¹.val =
      (rMatrix R (0 : Fin 3) 1)⁻¹.val := key (pull_rMatrix_of_lifts R (by decide))
  rw [ChordAssociator.hexagonRight, h1, h2, ChordSeries.inverseHexagonRight, map_mul, map_mul,
    chordSeriesEquiv_permuteStrands, chordSeriesEquiv_expNegHalfChord,
    chordSeriesEquiv_expNegHalfChord]

/-- **The hexagon relation** of the proofs is the official one. -/
theorem satisfiesHexagon_iff_official (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesHexagon Φ ↔
      ChordAssociator.SatisfiesHexagon R (chordSeriesEquiv R 3 Φ) := by
  rw [ChordAssociator.SatisfiesHexagon, ← chordSeriesEquiv_hexagonLeft,
    ← chordSeriesEquiv_hexagonRight, (chordSeriesEquiv R 3).injective.eq_iff]
  rfl

/-- **The second hexagon relation**, the one for the inverse crossing, of the proofs is the official
one. -/
theorem satisfiesInverseHexagon_iff (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesInverseHexagon Φ ↔
      ChordAssociator.SatisfiesInverseHexagon R (chordSeriesEquiv R 3 Φ) := by
  rw [ChordAssociator.SatisfiesInverseHexagon, ← chordSeriesEquiv_inverseHexagonLeft,
    ← chordSeriesEquiv_inverseHexagonRight, (chordSeriesEquiv R 3).injective.eq_iff]
  rfl

end Hexagon

theorem ofFramed_injective (n : ℕ) : Function.Injective (ofFramed R m n) := fun x y h => by
  refine DirectSum.of_injective (β := FramedChordSpace R (Skeleton.strands m)) n
    ((chordSumEquiv R m).injective ?_)
  exact (chordSumHom_lof R x).trans (h.trans (chordSumHom_lof R y).symm)

/-- **Rational series** of chord diagrams in the sense of the proofs are the officially rational
elements of the completed algebra. -/
theorem isRational_iff [Algebra ℚ R] (x : ChordSeries R m) :
    ChordSeries.IsRational x ↔ StrandChord.IsRational R (chordSeriesEquiv R m x) := by
  classical
  refine forall_congr' fun n => ?_
  rw [component_chordSeriesEquiv]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Finset.univ.image (ofOther (m := m) (n := n)), Function.extend ofOther c 0,
      fun D hD => ?_, ?_⟩
    · obtain ⟨D', -, rfl⟩ := Finset.mem_image.1 hD
      exact degree_ofOther D'
    · rw [hc, map_sum, Finset.sum_image ofOther_injective.injOn]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [map_smul, ofFramed_ofDiagram, ofOther_injective.extend_apply]
  · rintro ⟨s, c, hs, hc⟩
    refine ⟨fun D => if ofOther D ∈ s then c (ofOther D) else 0, ofFramed_injective n ?_⟩
    rw [hc, map_sum]
    have h : s = (Finset.univ.filter fun D => ofOther (m := m) (n := n) D ∈ s).image ofOther := by
      ext D
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hD
        obtain ⟨D', rfl⟩ := exists_ofOther_eq D (hs D hD)
        exact ⟨D', hD, rfl⟩
      · rintro ⟨D', hD, rfl⟩
        exact hD
    conv_lhs => rw [h]
    rw [Finset.sum_image ofOther_injective.injOn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_smul, ofFramed_ofDiagram]
    split_ifs with hD <;> simp [hD]

end Published2.Links.StrandWords
