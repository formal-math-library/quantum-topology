/-
One family of coherent systems through a system of one diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.CappedMoves
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.GroupTransfer
import Canon.Lemmas.FloerTheory.SuturedFamily.LinkedCapping

/-!
# One family of systems

A system of a diagram with connected surface, or with two circles in each component that has
one, has a group of capped systems.  The moves keep this property, so every
admissible diagram has, for all data, a system with this group for generic paths.  As a system
of any capping has such a group too, one family exists on every balanced sutured manifold.

## Main results

* `FarFloer.Sutured.exists_orientations_family`: the family through a system.
* `FarFloer.Sutured.exists_orientations_family_all`: a family on every manifold.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **One family of systems.**  A system of an admissible diagram with connected surface, or with
two circles in each component that has one, extends to systems for all admissible diagrams and
data with one group. -/
theorem exists_orientations_family
    (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface] (h₀ : D₀.IsAdmissible)
    (hlink : ConnectedSpace D₀.Surface ∨
      ∀ k, ∃ l, l ≠ k ∧ D₀.lower l 1 ∈ connectedComponent (D₀.lower k 1))
    (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper)) (or₀ : T₀.Orientations) :
    ∃ ors : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.Orientations,
      ors D₀ h₀ T₀ = or₀ ∧
        ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface]
          (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
          (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
          (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
          T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
            Nonempty (T.homology J (ors D hD T) univ ≃+
              T'.homology J' (ors D' hD' T') univ) := by
  obtain ⟨G, _, h, hG⟩ := exists_hasCappedGroup_of_orientations h₀
    (fun hK => exists_isLinkedCapping D₀ hlink hK) T₀ or₀
  have key : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), ∃ or : T.Orientations,
        T.HoldsForGenericPath (fun J => Nonempty (T.homology J or univ ≃+ G)) ∧
          (D = D₀ → HEq T T₀ → HEq or or₀) := by
    intro D _ hD T
    by_cases hDT : D = D₀ ∧ HEq T T₀
    · obtain ⟨rfl, hT⟩ := hDT
      obtain rfl := eq_of_heq hT
      exact ⟨or₀, h, fun _ _ => HEq.rfl⟩
    · obtain ⟨or, hor⟩ :=
        ((isKeptByOuterMoves_hasCappedGroup G).holds h₀ hG hD).exists_orientations hD T
      exact ⟨or, hor, fun e e' => absurd ⟨e, e'⟩ hDT⟩
  choose ors hors heq using key
  exact ⟨ors, eq_of_heq (heq D₀ h₀ T₀ rfl HEq.rfl), fun D D' _ _ hD hD' T T' =>
    (hors D hD T).mono fun _ ⟨e⟩ => (hors D' hD' T').mono fun _ ⟨e'⟩ => ⟨e.trans e'.symm⟩⟩

open Based in
/-- **A group of capped systems.**  Every admissible diagram has one, that of a system of a
capping around a large compact set. -/
theorem exists_hasCappedGroup {D : BalancedDiagram γ} [Nonempty D.Surface] (hD : D.IsAdmissible) :
    ∃ (G : Type) (_ : AddCommGroup G), HasCappedGroup G D := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact ⟨ℤ, inferInstance, fun _ => ⟨AddEquiv.refl ℤ⟩, fun h => absurd hs h.ne'⟩
  obtain ⟨Kc, hKc, hsame⟩ := exists_core_hasSameHatGroups D hD hs
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨Ki, hKi, hVi, -⟩ := D.exists_compact_inner T
  have hK : IsCompact (Kc ∪ Ki) := hKc.union hKi
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨A, -, -, -⟩ := exists_cappedData C hK
    (fun x ⟨a, ha, hna⟩ => hVi x ⟨a, ha, fun hm => hna (Or.inr hm)⟩) hs
  obtain ⟨oC⟩ := nonempty_systems A
  obtain ⟨G, hG, hgroup⟩ := exists_group_of_system (isAdmissible_cappedDiagram C hs hD) oC
  refine ⟨G, hG, fun h => absurd h hs.ne', fun h => ⟨Kc, hKc, fun {K'} C' _ hK' A' => ?_⟩⟩
  obtain ⟨oC', hpair⟩ := (hsame C' C (hK'.trans fun p hp => C'.subset_source hp)
    fun p hp => C.subset_source (Or.inl hp)).1 A' A oC
  obtain ⟨J, hJ, ⟨e⟩⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hpair hgroup
  exact ⟨oC', NearlySymmetricData.HoldsForGenericPath.mono hJ fun J' ⟨f⟩ => ⟨f.symm.trans e⟩⟩

/-- **A family on every manifold.**  There are systems for all admissible diagrams and data at
once with isomorphic homology for generic paths. -/
theorem exists_orientations_family_all :
    ∃ ors : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.Orientations,
      ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface]
        (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
        (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
        (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (T.homology J (ors D hD T) univ ≃+ T'.homology J' (ors D' hD' T') univ) := by
  by_cases h : ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface), D.IsAdmissible
  · obtain ⟨D₀, _, h₀⟩ := h
    obtain ⟨G, _, hG⟩ := exists_hasCappedGroup h₀
    choose ors hors using fun (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (hD : D.IsAdmissible)
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) =>
      ((isKeptByOuterMoves_hasCappedGroup G).holds h₀ hG hD).exists_orientations hD T
    exact ⟨fun D _ hD T => ors D ‹_› hD T, fun D D' _ _ hD hD' T T' =>
      (hors D ‹_› hD T).mono fun _ ⟨e⟩ => (hors D' ‹_› hD' T').mono fun _ ⟨e'⟩ =>
        ⟨e.trans e'.symm⟩⟩
  · exact ⟨fun D _ hD _ => absurd ⟨D, ‹_›, hD⟩ h, fun D _ _ _ hD => absurd ⟨D, ‹_›, hD⟩ h⟩

end FarFloer.Sutured

end
