/-
The immersed curve invariant of a manifold from its reduced pulled tight collection.
-/
import Canon.BorderedFloer.CurveInvariant
import Canon.Lemmas.FurtherNotions.BorderedCurves.EquivalentCollections
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.HandleCores
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.ReducedInvariant

/-!
# Collections that represent the curve invariant

For an orientable manifold with torus boundary there is a reduced collection of pulled tight curves
that gives the type D invariant in every parametrisation.  It represents the curve invariant, its
curves lie in the punctured torus, and every reduced representative is the same collection, curve by
curve.

## Main results

* `FurtherNotions.BorderedCurves.exists_isCurveInvariant`, `exists_isCurveInvariant_unique`: the
  collection and its uniqueness.
* `FurtherNotions.BorderedCurves.exists_pulledTight_of_isCurveInvariant`: pulled tight positions of the
  curves of a reduced representative.
-/

open scoped Manifold ContDiff
open BorderedFloer FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherNotions.BorderedCurves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {φ : ℝ × ℝ → M}

/-- A closed curve in the plane without the lattice runs in the punctured torus. -/
theorem apply_mem_puncturedTorus (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) (t : ℝ) : φ (γ t) ∈ puncturedTorus (φ 0) := by
  refine ⟨hφ.range_eq ▸ Set.mem_range_self _, fun h => ?_⟩
  obtain ⟨i, j, hij⟩ := (hφ.apply_eq_iff _ _).1 h
  exact hγ.2.2 t (i, j) (by simpa [latticePoint] using hij)

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- **The components of a reduced representative of the curve invariant have pulled tight positions
with the type D structure of the manifold.** -/
theorem exists_pulledTight_of_isCurveInvariant (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    {r : ℕ} {C : Fin r → DecoratedCurve} (h : IsCurveInvariant φ C) (hC : IsReducedCollection C) :
    ∃ D : Fin r → DecoratedCurve, IsReducedCollection D ∧
      (∀ c, (D c).IsPulledTight ∧ DecoratedCurve.IsEquivalent {C c} {D c}) ∧
        ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M) φ N ∧
          IsTypeDOfCurves N D (Homeomorph.refl (ℝ × ℝ)) := by
  obtain ⟨r', C', heq, hC', ht, n, N, hN, hNC'⟩ := h
  obtain ⟨D, hD, hCD, hND⟩ := exists_pulledTight_of_isEquivalent hC hC' ht heq hNC'
  exact ⟨D, hD, hCD, n, N, (isTorusCFD_iff_isCFD ho N).1 hN, hND⟩

/-- **The curve invariant exists** and gives the type D structure in every parametrisation, and a
reduced collection of pulled tight curves that gives it in one parametrisation is the same. -/
theorem exists_isCurveInvariant (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ C ∧
      (∀ c t, φ ((C c).curve t) ∈ puncturedTorus (φ 0)) ∧
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsTorusCFD (φ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} := by
  obtain ⟨r, C, hC, him, hall, huniq⟩ := exists_reducedInvariant_of_unique ho
    (fun _ _ _ _ _ h h' => h.isHomotopyEquivalent ho h') hφ
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  obtain ⟨n, N, hN⟩ := exists_isCFD ho hφ
  exact ⟨r, C, ⟨r, C, Relation.EqvGen.refl _, hC, fun c => (him c).1, n, N,
      (isTorusCFD_iff_isCFD ho N).2 hN, hall _ hrefl n N hN⟩,
    fun c t => apply_mem_puncturedTorus hφ (C c).isImmersed.1 t, hC, him,
    fun H hH n N hN => hall H hH n N ((isTorusCFD_iff_isCFD ho N).1 hN),
    fun H hH r' C' hC' him' n N hN => huniq H hH r' C' hC' him' n N
      ((isTorusCFD_iff_isCFD ho N).1 hN)⟩

/-- **A reduced representative of the curve invariant is the same, curve by curve.** -/
theorem exists_isCurveInvariant_unique (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ C ∧
      (∀ c t, φ ((C c).curve t) ∈ puncturedTorus (φ 0)) ∧
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve), IsCurveInvariant φ C' → IsReducedCollection C' →
        ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} := by
  obtain ⟨r, C, h, hp, hC, him, hall, -⟩ := exists_isCurveInvariant ho hφ
  refine ⟨r, C, h, hp, hC, him, hall, fun r' C' h' hC' => ?_⟩
  obtain ⟨D, hD, hCD, n, N, hN, hND⟩ := exists_pulledTight_of_isCurveInvariant ho h' hC'
  obtain ⟨e, he⟩ := CurveUniqueness.exists_equiv_isEquivalent_of_isPulledTight hC
    (fun c => (him c).1) hD (fun c => (hCD c).1)
    (hall (.refl _) ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩ n N
      ((isTorusCFD_iff_isCFD ho N).2 hN)) hND
  exact ⟨e, fun c => .trans _ _ _ (he c) (.symm _ _ (hCD (e c)).2)⟩

end FurtherNotions.BorderedCurves
