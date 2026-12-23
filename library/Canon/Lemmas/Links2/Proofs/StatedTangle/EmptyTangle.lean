/-
The empty tangle, given by framed curves and by bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants
import Canon.Published2.SurfaceTangle

/-!
# The empty tangle

A stated tangle given by framed curves has no component exactly when it represents the empty tangle
of bands.

## Main results

* `Published2.Links.StatedTangle.isEmptyTangle_iff_represents_empty`
* `Published2.Links.StatedTangle.Represents.isEmptyTangle_iff`
-/

open Set Canon Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A system of bands has no point exactly when there is no band. -/
theorem bandSystemSet_eq_empty_iff {M : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) : bandSystemSet c a = ∅ ↔ n = 0 ∧ m = 0 := by
  constructor
  · intro h
    refine ⟨Nat.eq_zero_of_not_pos fun hn => ?_, Nat.eq_zero_of_not_pos fun hm => ?_⟩
    · exact h.le (Or.inl ⟨⟨0, hn⟩, 0, 0, by simp, rfl⟩ : c ⟨0, hn⟩ (0, 0) ∈ bandSystemSet c a)
    · exact h.le (Or.inr (mem_iUnion.2 ⟨⟨0, hm⟩, (0, 0), by simp [bandRect], rfl⟩) :
        a ⟨0, hm⟩ (0, 0) ∈ bandSystemSet c a)
  · rintro ⟨rfl, rfl⟩
    simp [bandSystemSet, bandSet, arcBandSet]

variable [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F}
  {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- A tangle of bands is empty exactly when it has no point. -/
theorem eq_empty_iff : T = SurfaceTangle.empty (𝓡∂ 2) F ℤˣ ↔ T.1.1 = ∅ :=
  ⟨fun h => h ▸ rfl, StatedTangle.eq_empty_of_fst_eq_empty⟩

/-- A tangle of framed curves with bands along them is empty exactly when the bands form the empty
tangle. -/
theorem IsBandsOf.isEmptyTangle_iff (h : IsBandsOf α T) :
    α.IsEmptyTangle ↔ T = SurfaceTangle.empty (𝓡∂ 2) F ℤˣ := by
  obtain ⟨c, a, -, hT, -⟩ := h
  rw [eq_empty_iff, hT]
  exact (bandSystemSet_eq_empty_iff c a).symm

/-- A tangle of framed curves is empty exactly when the tangle of bands which it represents is the
empty one. -/
theorem Represents.isEmptyTangle_iff (h : Represents α T) :
    α.IsEmptyTangle ↔ T = SurfaceTangle.empty (𝓡∂ 2) F ℤˣ := by
  obtain ⟨β, T', hβ, hT', n, m, c, a, σ, -, -, h₀, h₁⟩ := h
  rw [hβ.isEmptyTangle_iff, hT'.isEmptyTangle_iff, eq_empty_iff, eq_empty_iff, h₀, h₁,
    bandSystemSet_eq_empty_iff, bandSystemSet_eq_empty_iff]

/-- **The empty tangle.**  A tangle of framed curves has no component exactly when it represents the
empty tangle of bands. -/
theorem isEmptyTangle_iff_represents_empty (α : Canon.Skein.StatedTangle F) :
    α.IsEmptyTangle ↔ Represents α (SurfaceTangle.empty (𝓡∂ 2) F ℤˣ) := by
  refine ⟨fun h => ?_, fun h => h.isEmptyTangle_iff.2 rfl⟩
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := (SurfaceTangle.empty (𝓡∂ 2) F ℤˣ).2
  obtain ⟨hn, hm⟩ := (bandSystemSet_eq_empty_iff c a).1 hB.symm
  obtain rfl : n = α.numLoops := hn.trans h.1.symm
  obtain rfl : m = α.numArcs := hm.trans h.2.symm
  have : IsEmpty (Fin α.numLoops) := hn ▸ inferInstance
  have : IsEmpty (Fin α.numArcs) := hm ▸ inferInstance
  have hT : (SurfaceTangle.empty (𝓡∂ 2) F ℤˣ).1 = (bandSystemSet c a, bandEnds a σ) :=
    Prod.ext hB he
  refine ⟨α, _, .refl α, ⟨c, a, hca, ?_, isEmptyElim, isEmptyElim⟩, _, _, fun _ => c, fun _ => a, σ,
    ⟨isEmptyElim, isEmptyElim⟩, fun _ _ => hca, hT, hT⟩
  rwa [Subsingleton.elim (fun j b => α.state (j, b)) σ]

end Published2.Links.StatedTangle
