/-
Homology orientations: the two versions of the library agree.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerCopy
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Graded

/-!
# Homology orientations: two versions

`Canon.HomologyOrientation X` is an orientation of the total real homology of `X`, with
alternating forms indexed by an initial segment of the natural numbers;
`AlgebraicTopology.HomologyOrientation X` indexes them by pairs of a degree and a place in that
degree.  When the total real homology is finite dimensional, listing the pairs by increasing
degree identifies the two, and a graded basis determines an orientation of one kind exactly when
the basis that lists it by increasing degree determines the other.

## Main definitions

* `Published3.Links.HomologyOrientation.listing`: the pairs listed by increasing degree.
* `Published3.Links.HomologyOrientation.orientationEquiv`: the bijection of the orientations.

## Main results

* `Published3.Links.HomologyOrientation.isPositive_orientationEquiv_iff`: the bases that
  determine an orientation correspond.
-/

open CategoryTheory AlgebraicTopology Module DirectSum

noncomputable section

namespace Published3.Links.HomologyOrientation

variable (X : Type) [TopologicalSpace X]

/-- The real singular homology of `X` and its homology relative to the empty set. -/
def relativeEquiv (i : ℕ) : ((Canon.singularChainsOver ℝ X).homology i : Type) ≃ₗ[ℝ]
    relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i :=
  (homologyCopy ℝ (Homeomorph.refl X) i).trans (HomologyOrientation.absoluteEquiv X i)

/-- The total real homology of `X` and its homology relative to the empty set. -/
def totalEquiv : Canon.TotalRealHomology X ≃ₗ[ℝ]
    ⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i :=
  DFinsupp.mapRange.linearEquiv (relativeEquiv X)

/-- The isomorphism of the total homology is the sum of those of the degrees. -/
theorem totalEquiv_of (i : ℕ) (x : ((Canon.singularChainsOver ℝ X).homology i : Type)) :
    totalEquiv X (DirectSum.of (fun n => ((Canon.singularChainsOver ℝ X).homology n : Type)) i x) =
      DirectSum.of (fun n =>
        (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) n : Type)) i
          (relativeEquiv X i x) :=
  DFinsupp.mapRange_single (hf := fun i => map_zero (relativeEquiv X i))

variable [Module.Finite ℝ (Canon.TotalRealHomology X)]

/-- When the total real homology is finite dimensional, it has a bounded number of non-zero
degrees, whose dimensions add up to its dimension. -/
theorem exists_bound : ∃ m : ℕ,
    (∀ i, m < i → finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i) = 0) ∧
    ∑ i : Fin (m + 1), finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i) =
        finrank ℝ (Canon.TotalRealHomology X) := by
  classical
  let V : ℕ → Type := fun i => relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i
  have hfin : Module.Finite ℝ (⨁ i, V i) := Module.Finite.equiv (totalEquiv X)
  have (i : ℕ) : Module.Finite ℝ (V i) :=
    Module.Finite.of_surjective (DirectSum.component ℝ ℕ V i) fun x =>
      ⟨DirectSum.lof ℝ ℕ V i x, DirectSum.component.lof_self ℝ i x⟩
  let B : Basis (Σ i, Fin (finrank ℝ (V i))) ℝ (⨁ i, V i) :=
    DFinsupp.basis fun i => finBasis ℝ (V i)
  have hB : Finite (Σ i, Fin (finrank ℝ (V i))) := Module.Finite.finite_basis B
  obtain ⟨m, hm⟩ := (Set.finite_range (Sigma.fst : (Σ i, Fin (finrank ℝ (V i))) → ℕ)).bddAbove
  have hk : ∀ i, m < i → finrank ℝ (V i) = 0 := fun i hi => by
    by_contra hne
    exact (not_le.2 hi) (hm ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hne⟩⟩, rfl⟩)
  obtain ⟨ε, -, -⟩ := Canon.exists_degreeListing hk rfl
  refine ⟨m, hk, ?_⟩
  rw [(totalEquiv X).finrank_eq]
  exact ((finrank_eq_card_basis (B.reindex ε)).trans (Fintype.card_fin _)).symm

/-- The pairs of a degree and a place in that degree, listed by increasing degree. -/
def listing : (Σ i : ℕ, Fin (finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i))) ≃
    Fin (finrank ℝ (Canon.TotalRealHomology X)) :=
  (Canon.exists_degreeListing (exists_bound X).choose_spec.1 (exists_bound X).choose_spec.2).choose

/-- The place of a pair in the list: those of lower degree come first. -/
theorem listing_apply (i : ℕ) (j : Fin (finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i))) :
    (listing X ⟨i, j⟩ : ℕ) = ∑ l ∈ Finset.range i, finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) l) + j :=
  (Canon.exists_degreeListing (exists_bound X).choose_spec.1
    (exists_bound X).choose_spec.2).choose_spec.1 i j

/-- **The homology orientations of the two versions**, for a space with finite-dimensional total
real homology: the alternating forms are reindexed by the listing by increasing degree. -/
def orientationEquiv : Canon.HomologyOrientation X ≃ HomologyOrientation X :=
  (Orientation.reindex ℝ _ (listing X).symm).trans (Orientation.map _ (totalEquiv X))

variable {X}

/-- The orientation of a basis of the total real homology that lists a graded basis by increasing
degree is the one that the graded basis determines. -/
theorem isPositive_orientationEquiv {k : ℕ → ℕ}
    (h : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ X).homology i))
    (b : Basis (Fin (finrank ℝ (Canon.TotalRealHomology X))) ℝ (Canon.TotalRealHomology X))
    (hb : ∀ i (j : Fin (k i)) (a : Fin (finrank ℝ (Canon.TotalRealHomology X))),
      (a : ℕ) = ∑ l ∈ Finset.range i, k l + j →
        b a = DirectSum.of (fun n => ((Canon.singularChainsOver ℝ X).homology n : Type)) i
          ((homologyCopy ℝ (Homeomorph.refl X) i).symm (h i j))) :
    (orientationEquiv X b.orientation).IsPositive h := by
  classical
  let W : ℕ → Type := fun i => relativeHomology ℝ (Set.univ : Set X) ∅ (Set.subset_univ ∅) i
  let g : ∀ i, Basis (Fin (k i)) ℝ (W i) := fun i =>
    (h i).map (HomologyOrientation.absoluteEquiv X i)
  have hk : ∀ i, k i = finrank ℝ (W i) := fun i => by
    rw [finrank_eq_card_basis (g i), Fintype.card_fin]
  let _ : Fintype (Σ i : ℕ, Fin (finrank ℝ (W i))) := Fintype.ofEquiv _ (listing X).symm
  refine ⟨hk, inferInstance, ?_⟩
  have key : ∀ i (j : Fin (k i)), DFinsupp.basis g ⟨i, j⟩ =
      totalEquiv X (b (listing X ⟨i, finCongr (hk i) j⟩)) := fun i j => by
    rw [hb i j _ ((listing_apply X i _).trans
      (congrArg₂ _ (Finset.sum_congr rfl fun l _ => (hk l).symm) rfl)), totalEquiv_of,
      HomologyOrientation.dfinsuppBasis_apply]
    refine congrArg (DFinsupp.single i) ?_
    show HomologyOrientation.absoluteEquiv X i (h i j) = HomologyOrientation.absoluteEquiv X i
      (homologyCopy ℝ (Homeomorph.refl X) i ((homologyCopy ℝ (Homeomorph.refl X) i).symm (h i j)))
    rw [LinearEquiv.apply_symm_apply]
  have hB : (DFinsupp.basis g).reindex (Equiv.sigmaCongrRight fun i => finCongr (hk i)) =
      (b.reindex (listing X).symm).map (totalEquiv X) := by
    refine Basis.eq_of_apply_eq fun ⟨i, j⟩ => ?_
    obtain ⟨j, rfl⟩ := (finCongr (hk i)).surjective j
    rw [Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, ← key]
    exact congrArg _ ((Equiv.symm_apply_eq _).2 rfl)
  exact (congrArg Basis.orientation hB).trans ((Basis.orientation_map _ _).trans
    (congrArg (Orientation.map _ (totalEquiv X)) (Basis.orientation_reindex _ _)))

/-- **The bases that determine an orientation correspond**: a graded basis determines an
orientation of one kind exactly when the basis `b` that lists it by increasing degree determines
the corresponding orientation of the other. -/
theorem isPositive_orientationEquiv_iff {k : ℕ → ℕ}
    (h : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ X).homology i))
    (b : Basis (Fin (finrank ℝ (Canon.TotalRealHomology X))) ℝ (Canon.TotalRealHomology X))
    (hb : ∀ i (j : Fin (k i)) (a : Fin (finrank ℝ (Canon.TotalRealHomology X))),
      (a : ℕ) = ∑ l ∈ Finset.range i, k l + j →
        b a = DirectSum.of (fun n => ((Canon.singularChainsOver ℝ X).homology n : Type)) i
          ((homologyCopy ℝ (Homeomorph.refl X) i).symm (h i j)))
    (ω : Canon.HomologyOrientation X) :
    (orientationEquiv X ω).IsPositive h ↔ b.orientation = ω := by
  have hω := isPositive_orientationEquiv h b hb
  refine ⟨fun h' => (orientationEquiv X).injective (hω.unique h'), ?_⟩
  rintro rfl
  exact hω

end Published3.Links.HomologyOrientation
