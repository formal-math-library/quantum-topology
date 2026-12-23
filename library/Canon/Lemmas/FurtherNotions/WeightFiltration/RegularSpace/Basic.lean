/-
Spaces with regular maps from smooth projective varieties.
-/
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentationMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Locus
import Canon.Lemmas.FurtherNotions.WeightFiltration.Strictness

/-!
# Spaces with regular maps

The weight filtration needs little of a space `T`: it must be known which maps from smooth
projective varieties to `T` are regular.  Examples are projective varieties and the one-point
compactifications of complex varieties.

## Main definitions

* `FurtherNotions.WeightFiltration.RegularSpace T`: the regular maps to `T`.
* `FurtherNotions.WeightFiltration.RegularSpace.weightFiltration`: the filtration on the cohomology.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.IsHypercovering`

## Main results

* `FurtherNotions.WeightFiltration.RegularSpace.isExactBelow`: descent for hypercoverings.
-/

open AlgebraicTopology FurtherTheory Module Module.Grassmannian Topology TopologicalSpace

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The **regular maps** from smooth projective varieties to a space `T`, which is a compact real
algebraic set up to a homeomorphism and the image of a smooth projective variety. -/
structure RegularSpace (T : Type) [TopologicalSpace T] where
  /-- The regular maps. -/
  IsRegular : ∀ {S : SmoothProjectiveVariety}, (S.points → T) → Prop
  continuous : ∀ {S : SmoothProjectiveVariety} {ε : S.points → T}, IsRegular ε → Continuous ε
  comp : ∀ {S S' : SmoothProjectiveVariety} {ε : S.points → T} {f : S'.points → S.points},
    IsRegular ε → IsRegularPairMap _ _ f → IsRegular fun x => ε (f x)
  isRegular_sumElim : ∀ {S S' : SmoothProjectiveVariety} {ε : S.points → T} {ε' : S'.points → T},
    IsRegular ε → IsRegular ε' → IsRegular (sumElim ε ε')
  isClosedLocus_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → SmoothProjectiveVariety}
    (i j : ι) {ε : (Y i).points → T} {ε' : (Y j).points → T},
      IsRegular ε → IsRegular ε' → IsClosedLocus Y {y | ε (y i) = ε' (y j)}
  exists_surjective : ∃ (S : SmoothProjectiveVariety) (ε : S.points → T),
    IsRegular ε ∧ Function.Surjective ε
  exists_homeomorph : ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
    IsCompact {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} ∧
      Nonempty (T ≃ₜ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0})

/-- An augmentation of a truncated semi-simplicial space is a **hypercovering** when matching points
are the faces of a point. -/
def TruncatedSpace.Augmentation.IsHypercovering {m : ℕ} {D : TruncatedSpace m} {T : Type}
    [TopologicalSpace T] (ε : D.Augmentation T) : Prop :=
  ∀ p < m, ∀ y, Filling.IsMatching (fun p i => ε.face p i) p y → ∃ t, ∀ i, ε.face p i t = y i

namespace RegularSpace

variable {T : Type} [TopologicalSpace T] (𝓡 : RegularSpace T) {m : ℕ}

/-- The **weight filtration** on the cohomology of `T`: a class has weight at most `k` when its
pull-back to the realisation of every semi-simplicial smooth projective variety over `T` with at
most `i - k` levels vanishes. -/
def weightFiltration (i : ℕ) : IncreasingFiltration ℚ (singularCohomologyB ℚ T ℚ i) where
  toFun k := ⨅ (r : ℕ) (_ : r ≤ i - k) (D : SmoothTruncation pointPair r)
    (ε : (levelSpace D).Augmentation T) (_ : ∀ h, 𝓡.IsRegular (ε.toFun h)),
      LinearMap.ker (singularCohomologyB.map ℚ ℚ i ε.realisationMap)
  monotone k l hkl := iInf_mono fun r => iInf_mono' fun hr => ⟨le_trans hr (by omega), le_rfl⟩

/-- A class has weight at most `k` if its pull-backs to the semi-simplicial varieties over `T` with
at most `i - k` levels vanish. -/
theorem mem_weightFiltration {i k : ℕ} {c : singularCohomologyB ℚ T ℚ i} :
    c ∈ 𝓡.weightFiltration i k ↔ ∀ r ≤ i - k, ∀ (D : SmoothTruncation pointPair r)
      (ε : (levelSpace D).Augmentation T), (∀ h, 𝓡.IsRegular (ε.toFun h)) →
        singularCohomologyB.map ℚ ℚ i ε.realisationMap c = 0 := by
  change c ∈ ⨅ _, _ ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

variable {𝓡} in
/-- **The weight filtration is functorial** for maps that keep the regular maps. -/
theorem map_mem_weightFiltration {T' : Type} [TopologicalSpace T'] {𝓡' : RegularSpace T'}
    {g : C(T', T)} (hg : ∀ {S : SmoothProjectiveVariety} {ε : S.points → T'}, 𝓡'.IsRegular ε →
      𝓡.IsRegular fun x => g (ε x)) {i k : ℕ} {c : singularCohomologyB ℚ T ℚ i}
    (hc : c ∈ 𝓡.weightFiltration i k) :
    singularCohomologyB.map ℚ ℚ i g c ∈ 𝓡'.weightFiltration i k := by
  rw [mem_weightFiltration] at hc ⊢
  intro r hr D ε hε
  rw [← hc r hr D (ε.push g) fun h => hg (hε h), ε.realisationMap_push,
    singularCohomologyB.map_comp]
  rfl

include 𝓡 in
/-- The levels of the augmented space are homeomorphic to compact real algebraic sets. -/
theorem exists_homeomorph_level {X : SmoothTruncation pointPair m}
    (ε : (levelSpace X).Augmentation T) (p : ℕ) : ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)),
      IsCompact {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} ∧
        Nonempty (ε.level p ≃ₜ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}) := by
  rcases p with _ | p
  · exact 𝓡.exists_homeomorph
  by_cases h : p < m
  · obtain ⟨n, P, hP, ⟨e⟩⟩ :=
      (X.obj ⟨p, h⟩).isZariskiClosed.exists_homeomorph_zeroSet (finBasis ℂ _)
    exact ⟨n, P, hP, ⟨(ε.levelHomeo p h).trans e⟩⟩
  · have : IsEmpty (ε.level (p + 1)) := ⟨fun x => h x.1.down⟩
    have : IsEmpty {x : Fin 0 → ℝ | ∀ p ∈ ({1} : Finset (MvPolynomial (Fin 0) ℝ)),
      MvPolynomial.eval x p = 0} := ⟨fun x => by simpa using x.2⟩
    exact ⟨0, {1}, isCompact_iff_compactSpace.2 inferInstance, ⟨Homeomorph.empty⟩⟩

include 𝓡 in
/-- The cochains of the levels of a hypercovering are exact. -/
theorem isExactBelow {X : SmoothTruncation pointPair m} {ε : (levelSpace X).Augmentation T}
    (hε : ε.IsHypercovering) (k : Type) [CommRing k] (A : Type) [AddCommGroup A] [Module k A] :
    (augmentedCochains ε.face_face k A).IsExactBelow m := by
  choose n P hP e using 𝓡.exists_homeomorph_level ε
  have h1 p := isCompact_iff_compactSpace.1 (hP p)
  have h2 p : CompactSpace (ε.level p) := (e p).some.symm.compactSpace
  have h3 p : MetrizableSpace (ε.level p) := (e p).some.isEmbedding.metrizableSpace
  exact fun l hl x hx => exists_totalD_augmentedCochains_eq ε.face_face
    (fun p i => (ε.face p i).continuous.isProperMap)
    (fun p => (nonempty_smallCones_of_isOpenEmbedding (e p).some.isOpenEmbedding).some) hε hl hx

end RegularSpace

end FurtherNotions.WeightFiltration
