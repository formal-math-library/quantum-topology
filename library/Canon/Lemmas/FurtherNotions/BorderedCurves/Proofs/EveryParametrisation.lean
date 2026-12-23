/-
The immersed curve invariant and the type D structures in all parametrisations.
-/
import Canon.Lemmas.BorderedFloer.Proofs.MinimalCollection
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.CurveInvariant

/-!
# The curve invariant in all parametrisations

The immersed curve invariant of a manifold with torus boundary contains the same information as the
type D structures: a collection of pulled tight curves represents it exactly when it gives
`CFD(M, α, β)` in every parametrisation, or only in one.

## Main results

* `FurtherNotions.BorderedCurves.isCurveInvariant_tfae`
* `FurtherNotions.BorderedCurves.isCurveInvariant_iff_isEquivalent`: the collections that represent the
  invariant are one class.
-/

open scoped Manifold ContDiff
open BorderedFloer FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherNotions.BorderedCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {φ : ℝ × ℝ → M} {r : ℕ} {C : Fin r → DecoratedCurve}

/-- **The curve invariant and the type D structures determine each other.**  A collection of pulled
tight curves represents the curve invariant of a manifold with torus boundary exactly when its type
D structure is `CFD(M, α, β)` in every parametrisation, and one parametrisation is enough. -/
theorem isCurveInvariant_tfae (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) (ht : ∀ c, (C c).IsPulledTight) :
    List.TFAE [IsCurveInvariant φ C,
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ ∘ H) N → IsTypeDOfCurves N C H,
      ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H ∧ ∃ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ ∘ H) N ∧ IsTypeDOfCurves N C H] := by
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  obtain ⟨s, D, ⟨s', D', hDD', hD', hDt', hDN'⟩, -, hD, hDi, hall, huniq⟩ :=
    exists_isCurveInvariant ho hφ
  -- a collection with the type D structure in one parametrisation is the invariant
  have key {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {n : ℕ} {N : TypeD (Fin n)}
      (hN : IsTorusCFD (φ ∘ H) N) (hNC : IsTypeDOfCurves N C H) :
      DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map D) := by
    obtain ⟨t, E, hE, hEt, he⟩ := (exists_isReducedCollection_and_unique
      (Finset.univ.val.map C) (by simpa using ht)).1
    obtain ⟨e, hDE⟩ := huniq H hH t E hE (fun c => ⟨hEt c, isTorusLift_id, .refl _ _,
      .inl ⟨PuncturedTorus.isFreelyHomotopic_refl (E c).isImmersed.1, fun _ => rfl⟩⟩) n N hN
      ((isTypeDOfCurves_iff_of_isEquivalent hH he).1 hNC)
    exact .trans _ _ _ he (.symm _ _ ((DecoratedCurve.isEquivalent_iff_exists_isIsomorphic hD
      (fun c => (hDi c).1) hE hEt).2 ⟨e, fun c =>
        (FloerLinks.isEquivalent_singleton_iff_isIsomorphic hD (fun c => (hDi c).1) hE hEt c
          (e c)).1 (hDE c)⟩))
  tfae_have 1 → 2 := by
    rintro ⟨t, E, he, -, -, n, N, hN, hNE⟩ H hH m N' hN'
    exact (isTypeDOfCurves_iff_of_isEquivalent hH (key hrefl hN
      ((isTypeDOfCurves_iff_of_isEquivalent hrefl he).2 hNE))).2 (hall H hH m N' hN')
  tfae_have 2 → 3 := fun h => by
    obtain ⟨n, N, hN⟩ := exists_isCFD ho hφ
    have hN' := (isTorusCFD_iff_isCFD ho N).2 hN
    exact ⟨_, hrefl, n, N, hN', h _ hrefl n N hN'⟩
  tfae_have 3 → 1 := fun ⟨H, hH, n, N, hN, hNC⟩ =>
    ⟨s', D', .trans _ _ _ (key hH hN hNC) hDD', hD', hDt', hDN'⟩
  tfae_finish

/-- **The curve invariant is one class of collections**: a collection represents it exactly when it
is equivalent to any other one that does. -/
theorem isCurveInvariant_iff_isEquivalent (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) (h : IsCurveInvariant φ C) {r' : ℕ}
    {C' : Fin r' → DecoratedCurve} : IsCurveInvariant φ C' ↔
      DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map C') := by
  obtain ⟨s, D, he, hD, ht, n, N, hN, hND⟩ := h
  constructor
  · rintro ⟨s', D', he', hD', ht', h'⟩
    have hφD' : IsCurveInvariant φ D' := ⟨s', D', .refl _, hD', ht', h'⟩
    have key : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ ∘ H) N → IsTypeDOfCurves N D' H :=
      ((isCurveInvariant_tfae ho hφ ht').out 0 1).1 hφD'
    obtain ⟨e, hDD'⟩ := CurveUniqueness.exists_equiv_isEquivalent_of_isPulledTight hD ht hD' ht' hND
      (key (.refl _) ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩ n N hN)
    exact .trans _ _ _ (.trans _ _ _ he ((DecoratedCurve.isEquivalent_iff_exists_isIsomorphic hD ht
      hD' ht').2 ⟨e, fun c => (FloerLinks.isEquivalent_singleton_iff_isIsomorphic hD ht hD' ht' c
        (e c)).1 (hDD' c)⟩)) (.symm _ _ he')
  · exact fun h => ⟨s, D, .trans _ _ _ (.symm _ _ h) he, hD, ht, n, N, hN, hND⟩

end FurtherNotions.BorderedCurves
