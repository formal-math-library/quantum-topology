/-
The filter of families of circles wound often round finitely many others.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.WoundFamily

/-!
# Wound families

For a family of circles the isotopic families that cross finitely many given families, miss
finitely many points and are wound often in the complement of the given families form a filter.

## Main definitions

* `FurtherProofs.FloerNaturality.IsWound`: families isotopic to a given one and wound often.
* `FurtherProofs.FloerNaturality.woundFamilies`: the filter.

## Main results

* `FurtherProofs.FloerNaturality.neBot_woundFamilies`: wound families exist.
-/

open Set Function Filter FloerAnalysis FloerAnalysis.Isotopy Manifold3
open HeegaardFloer.CurveFamily FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}

/-- The family `β'` comes from the family `β` with the cuts `F` by an isotopy off `w`.  It crosses
the families in `A`, misses the set `P` and is wound more than `N` times in the complement of `A`;
its cuts follow `F` off `Z`. -/
structure IsWound (F : CutFamily X (Fin n)) (w : X) (β : Fin n → Circle → X)
    (A : Set (Fin n → Circle → X)) (P Z : Set X) (N : ℕ) (β' : Fin n → Circle → X) : Prop where
  /-- The circles make a system. -/
  isSystem : IsSystem {w} β'
  /-- It is isotopic to the given one. -/
  isotopy : IsSmoothCircleIsotopy {w} β β'
  /-- The circles cross those of the given families. -/
  crosses : ∀ α ∈ A, Crosses α β'
  /-- They miss the given points. -/
  disjoint : Disjoint P (circleSet β')
  /-- They are wound in the complement of the given families. -/
  exists_paths : ∃ (F' : CutFamily X (Fin n)) (Q : Set X) (k : ℕ), N < k ∧
    F'.union = circleSet β' ∧ Follows F F' Z ∧ Disjoint Q (circleSet β') ∧
    Q ⊆ (⋃ α ∈ A, circleSet α)ᶜ ∧ HasWindingPaths F' w (⋃ α ∈ A, circleSet α)ᶜ Q k

omit [RiemannSurface X] in
/-- Fewer conditions. -/
theorem IsWound.mono {F : CutFamily X (Fin n)} {w : X} {β β' : Fin n → Circle → X}
    {A A' : Set (Fin n → Circle → X)} {P P' Z Z' : Set X} {N N' : ℕ}
    (h : IsWound F w β A P Z N β') (hA : A' ⊆ A) (hP : P' ⊆ P) (hZ : Z' ⊆ Z) (hN : N' ≤ N) :
    IsWound F w β A' P' Z' N' β' where
  isSystem := h.isSystem
  isotopy := h.isotopy
  crosses α hα := h.crosses α (hA hα)
  disjoint := h.disjoint.mono_left hP
  exists_paths := by
    obtain ⟨F', Q, k, hk, hF', hF, hQ, hQA, hpath⟩ := h.exists_paths
    have hU : (⋃ α ∈ A, circleSet α)ᶜ ⊆ (⋃ α ∈ A', circleSet α)ᶜ :=
      compl_subset_compl.2 (biUnion_subset_biUnion_left hA)
    refine ⟨F', Q, k, hN.trans_lt hk, hF', fun v => (hF v).imp fun g hg => ⟨hg.1, fun z hz =>
      hg.2 z (hZ hz)⟩, hQ, hQA.trans hU, fun i e he => ?_⟩
    obtain ⟨y, hy, γ, hγ, h'⟩ := hpath i e he
    exact ⟨y, hy, γ, fun t => hU (hγ t), h'⟩

/-- The filter of the families that come from the family `β` with the cuts `F` and are wound often
in the complement of any finite number of families. -/
def woundFamilies (F : CutFamily X (Fin n)) (w : X) (β : Fin n → Circle → X) :
    Filter (Fin n → Circle → X) where
  sets := {s | ∃ (A : Set (Fin n → Circle → X)) (P Z : Set X) (N : ℕ), A.Finite ∧
    (∀ α ∈ A, IsSystem {w} α) ∧ P.Finite ∧ Z.Finite ∧ Disjoint Z (circleSet β) ∧
    {β' | IsWound F w β A P Z N β'} ⊆ s}
  univ_sets := ⟨∅, ∅, ∅, 0, finite_empty, fun _ h => h.elim, finite_empty, finite_empty,
    empty_disjoint _, subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨A, P, Z, N, hA, hAs, hP, hZ, hZβ, hs⟩ hst
    exact ⟨A, P, Z, N, hA, hAs, hP, hZ, hZβ, hs.trans hst⟩
  inter_sets := by
    rintro s t ⟨A, P, Z, N, hA, hAs, hP, hZ, hZβ, hs⟩
      ⟨A', P', Z', N', hA', hAs', hP', hZ', hZβ', ht⟩
    exact ⟨A ∪ A', P ∪ P', Z ∪ Z', max N N', hA.union hA', fun α hα => hα.elim (hAs α) (hAs' α),
      hP.union hP', hZ.union hZ', disjoint_union_left.2 ⟨hZβ, hZβ'⟩, fun β' h =>
        ⟨hs (h.mono subset_union_left subset_union_left subset_union_left (le_max_left _ _)),
          ht (h.mono subset_union_right subset_union_right subset_union_right (le_max_right _ _))⟩⟩

variable {F : CutFamily X (Fin n)} {w : X} {β : Fin n → Circle → X}

omit [RiemannSurface X] in
/-- The conditions hold for families that are wound often. -/
theorem eventually_isWound {A : Set (Fin n → Circle → X)} {P Z : Set X} (hA : A.Finite)
    (hAs : ∀ α ∈ A, IsSystem {w} α) (hP : P.Finite) (hZ : Z.Finite)
    (hZβ : Disjoint Z (circleSet β)) (N : ℕ) : ∀ᶠ β' in woundFamilies F w β,
      IsWound F w β A P Z N β' :=
  ⟨A, P, Z, N, hA, hAs, hP, hZ, hZβ, subset_rfl⟩

/-- **Wound families exist.** -/
theorem neBot_woundFamilies [CompactSpace X] (hβ : IsSystem {w} β)
    (hF : ∀ i, F.curve i = range (β i)) : (woundFamilies F w β).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨A, P, Z, N, hA, hAs, hP, hZ, hZβ, h⟩ :
      ∅ ∈ woundFamilies F w β := h ▸ mem_bot
  have : Finite A := hA
  have hβZ : IsSystem (insert w Z) β := ⟨hβ.isSmoothEmbedding, hβ.disjoint, fun i => by
    rw [insert_eq]
    exact disjoint_union_right.2 ⟨hβ.disjoint_avoid i,
      (hZβ.mono_right (subset_iUnion (fun i => range (β i)) i)).symm⟩, hβ.isPreconnected_compl⟩
  obtain ⟨β', F', Q, hs, hi, hF', hfol, hcr, hdis, hQA, hQF, hpath⟩ := exists_wound_follows
    (hZ.insert w) (mem_insert w Z) hβZ (α := fun α : A => α.1) (fun α => hAs α α.2) hP hF (N + 1)
  have hw : ({w} : Set X) ⊆ insert w Z := singleton_subset_iff.2 (mem_insert w Z)
  have hu : F'.union = circleSet β' := iUnion_congr hF'
  have e : (⋃ α : A, circleSet α.1) = ⋃ α ∈ A, circleSet α := iUnion_subtype _ _
  rw [e] at hQA hpath
  exact h ⟨⟨hs.isSmoothEmbedding, hs.disjoint, fun i => (hs.disjoint_avoid i).mono_right hw,
    hs.isPreconnected_compl⟩, isSmoothCircleIsotopy_mono hi hw, fun α hα => hcr ⟨α, hα⟩, hdis,
    F', Q, N + 1, N.lt_succ_self, hu, fun v => (hfol v).imp fun g hg => ⟨hg.1, fun z hz =>
      hg.2 z (mem_insert_of_mem w hz)⟩, hu ▸ hQF, hQA, hpath⟩

end FurtherProofs.FloerNaturality
