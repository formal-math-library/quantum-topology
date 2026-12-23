/-
The cohomology of a hypercovering is that of the variety.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentationMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Strictness

/-!
# Cohomological descent for hypercoverings

For a hypercovering of a projective variety `Z` with `m` levels, the pull-back from the cohomology
of `Z` to that of the realisation is bijective in the degrees `i` with `i + 1 < m`.  So maps of
hypercoverings are bijective on the cohomology of these degrees.

Regular maps of projective varieties are proper in the classical topology, and proper surjections
are of cohomological descent. Degeneracies play no role.

## Main results

* `FurtherNotions.WeightFiltration.IsHypercovering.map_realisationMap_bijective`
* `FurtherNotions.WeightFiltration.IsHypercovering.map_realisation_bijective`
-/

open AlgebraicTopology Module Module.Grassmannian TopologicalSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ}

/-- The map of the lowest level of a truncated semi-simplicial variety to `Z`. -/
def levelAugmentation (X : SmoothTruncation Z m) : (levelSpace X).Augmentation Z where
  toFun h := ⟨X.toBase ⟨0, h⟩, X.continuous_toBase _⟩
  toFun_face h x := (X.toBase_face 0 h 0 x).trans (X.toBase_face 0 h 1 x).symm

/-- In a hypercovering matching points are the faces of a point. -/
theorem IsHypercovering.exists_face_levelAugmentation_eq {X : SmoothTruncation Z m}
    (hX : IsHypercovering X) : ∀ p < m, ∀ y,
      Filling.IsMatching (fun p i => (levelAugmentation X).face p i) p y →
        ∃ t, ∀ i, (levelAugmentation X).face p i t = y i := by
  intro p hp y hy
  rcases p with _ | p
  · obtain ⟨x, hx⟩ := hX.surjective_toBase hp (y 0)
    refine ⟨⟨⟨hp⟩, x⟩, fun i => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hx
  · obtain ⟨x, hx⟩ := hX.exists_face_eq p hp
      (fun i => (levelAugmentation X).proj p (Nat.lt_of_succ_lt hp) (y i)) (by
        rcases p with _ | p
        · exact (hy 0 0 le_rfl).symm
        · exact fun i j hij => congrArg ((levelAugmentation X).proj p _) (hy i j hij))
    exact ⟨⟨⟨hp⟩, x⟩, fun i => congrArg ((levelAugmentation X).incl p _) (hx i)⟩

/-- The levels of the augmented space are homeomorphic to compact real algebraic sets. -/
theorem exists_homeomorph_level [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)
    (X : SmoothTruncation Z m) (p : ℕ) :
    ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} ∧
        Nonempty ((levelAugmentation X).level p ≃ₜ
          {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}) := by
  rcases p with _ | p
  · exact hZ.exists_homeomorph_zeroSet (finBasis ℂ V)
  by_cases h : p < m
  · obtain ⟨n, P, hP, ⟨e⟩⟩ :=
      (X.obj ⟨p, h⟩).isZariskiClosed.exists_homeomorph_zeroSet (finBasis ℂ _)
    exact ⟨n, P, hP, ⟨((levelAugmentation X).levelHomeo p h).trans e⟩⟩
  · have : IsEmpty ((levelAugmentation X).level (p + 1)) := ⟨fun x => h x.1.down⟩
    have : IsEmpty {x : Fin 0 → ℝ | ∀ p ∈ ({1} : Finset (MvPolynomial (Fin 0) ℝ)),
      MvPolynomial.eval x p = 0} := ⟨fun x => by simpa using x.2⟩
    exact ⟨0, {1}, isCompact_iff_compactSpace.2 inferInstance, ⟨Homeomorph.empty⟩⟩

variable {k : Type} [CommRing k] {A : Type} [AddCommGroup A] [Module k A]

/-- The cochains of a hypercovering with its augmentation are exact. -/
theorem IsHypercovering.isExactBelow [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)
    {X : SmoothTruncation Z m} (hX : IsHypercovering X) :
    (augmentedCochains (levelAugmentation X).face_face k A).IsExactBelow m := by
  choose n P hP e using exists_homeomorph_level hZ X
  have h1 p := isCompact_iff_compactSpace.1 (hP p)
  have h2 p : CompactSpace ((levelAugmentation X).level p) := (e p).some.symm.compactSpace
  have h3 p : MetrizableSpace ((levelAugmentation X).level p) :=
    (e p).some.isEmbedding.metrizableSpace
  exact fun l hl x hx => exists_totalD_augmentedCochains_eq (levelAugmentation X).face_face
    (fun p i => ((levelAugmentation X).face p i).continuous.isProperMap)
    (fun p => (nonempty_smallCones_of_isOpenEmbedding (e p).some.isOpenEmbedding).some)
    hX.exists_face_levelAugmentation_eq hl hx

/-- The map from the realisation is that of the augmentation of the levels. -/
theorem realisationMap_levelAugmentation (X : SmoothTruncation Z m) :
    (levelAugmentation X).realisationMap = X.realisationMap := by
  have h : ∀ p (hp : p < m) x, (levelAugmentation X).toBase p hp x = X.toBase ⟨p, hp⟩ x := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih => exact fun hp x => (ih _ _).trans (X.toBase_face p hp 0 x)
  ext u : 1
  exact Quot.inductionOn u fun u => h u.1.1 u.1.2 u.2.1

/-- **Cohomological descent.**  The pull-back from the cohomology of `Z` to that of the realisation
of a hypercovering is bijective in the degrees `i` with `i + 1 < m`. -/
theorem IsHypercovering.map_realisationMap_bijective [FiniteDimensional ℂ V]
    (hZ : IsZariskiClosedPair Z) {X : SmoothTruncation Z m} (hX : IsHypercovering X) {i : ℕ}
    (hi : i + 1 < m) : Function.Bijective (singularCohomologyB.map k A i X.realisationMap) := by
  rw [← realisationMap_levelAugmentation]
  exact (levelAugmentation X).map_realisationMap_bijective (hX.isExactBelow hZ) hi

/-- Maps of hypercoverings are bijective on the cohomology of the realisations in the degrees `i`
with `i + 1 < m`. -/
theorem IsHypercovering.map_realisation_bijective [FiniteDimensional ℂ V]
    (hZ : IsZariskiClosedPair Z) {Y X : SmoothTruncation Z m} (hY : IsHypercovering Y)
    (hX : IsHypercovering X) (f : TruncationHom le_rfl Y X) {i : ℕ} (hi : i + 1 < m) :
    Function.Bijective (singularCohomologyB.map k A i f.realisation) := by
  have h := hY.map_realisationMap_bijective hZ hi (k := k) (A := A)
  rw [← f.realisationMap_comp_realisation, singularCohomologyB.map_comp, LinearMap.coe_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hX.map_realisationMap_bijective hZ hi)).1 h

end FurtherNotions.WeightFiltration
