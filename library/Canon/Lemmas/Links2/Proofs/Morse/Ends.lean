/-
Tame Morse functions and standard pseudo-gradients on manifolds with ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Defs
import Canon.Lemmas.Links2.Proofs.Morse.Splitting

/-!
# Morse functions and pseudo-gradients on manifolds with ends

The proofs fix a proper height and a field near the two ends of an open manifold.  Their Morse
functions are the official ones that are tame there: they tend to the two infinities and increase
along the given field.  On a compact manifold there are no ends and nothing more is asked.

Their pseudo-gradients are the given field near the ends.  At the critical points they ask for less
than the official notion, for which the field is the gradient of the function in a Morse chart:
the two agree for the fields with this normal form, and every other field gets it by a change near
the critical points.

## Main results

* `Published2.Links.Morse.ends_isMorse_iff`,
  `Published2.Links.Morse.ends_isMorse_iff_of_compactSpace`: Morse functions.
* `Published2.Links.Morse.ends_isGradient_iff`,
  `Published2.Links.Morse.exists_isPseudoGradient_isStdField`: pseudo-gradients.
-/

open Set Filter HandleCalculus
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- **Tame Morse functions.**  A function is a Morse function for the given ends exactly when it is
an official Morse function that is tame at the ends. -/
theorem ends_isMorse_iff : E.IsMorse f ↔ Export.Manifold.IsMorseFunction n f ∧ E.IsTame f :=
  ⟨fun h => ⟨isMorseFunction_iff.1 h.isMorse, h.isTame⟩,
    fun h => ⟨isMorseFunction_iff.2 h.1, h.2⟩⟩

/-- On a compact manifold, which has no ends, the Morse functions are the official ones. -/
theorem ends_isMorse_iff_of_compactSpace [CompactSpace M] :
    E.IsMorse f ↔ Export.Manifold.IsMorseFunction n f :=
  ends_isMorse_iff.trans (and_iff_left ⟨by simp [Ends.top], by simp [Ends.bot], by simp⟩)

/-- **Pseudo-gradients.**  For a Morse function `f` and a field `X` that is the gradient of `f` in a
Morse chart at each critical point, `X` is a pseudo-gradient for the given ends exactly when it is
an official pseudo-gradient that is the given field near the ends. -/
theorem ends_isGradient_iff (hf : Export.Manifold.IsMorseFunction n f)
    (hX : ∀ p, Manifold.IsCriticalPoint (𝓡 n) f p → ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M,
      ∃ ε : Fin n → ℝ, p ∈ e.source ∧ e p = 0 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x ∈ e.source,
        f x = f p + ∑ i, ε i * e x i ^ 2 ∧
          mfderiv (𝓡 n) (𝓡 n) e x (X x) = WithLp.toLp 2 fun i => 2 * ε i * e x i) :
    E.IsGradient f X ↔ Export.Manifold.IsPseudoGradient n f X ∧ E.IsStdField X :=
  ⟨fun h => ⟨isPseudoGradient_iff.2 ⟨isMorseFunction_iff.2 hf, h.pseudo, hX⟩, h.std⟩,
    fun h => ⟨(isPseudoGradient_iff.1 h.1).2.1, h.2⟩⟩

/-- **Every pseudo-gradient for the given ends becomes an official one**, still the given field near
the ends, by a change near the critical points. -/
theorem exists_isPseudoGradient_isStdField [T2Space M] [SigmaCompactSpace M] (hf : E.IsMorse f)
    (hX : E.IsGradient f X) {L : Set M} (hLc : IsClosed L)
    (hL : ∀ p, Manifold.IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ Y : M → EuclideanSpace ℝ (Fin n), Export.Manifold.IsPseudoGradient n f Y ∧ E.IsStdField Y ∧
      EqOn Y X L := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have hfin := hf.finite_setOf_isCriticalPoint
  obtain ⟨K, hK, hfK⟩ := exists_compact_superset hfin.isCompact
  obtain ⟨Y, hY, hYX⟩ := exists_isPseudoGradient_eqOn hf.isMorse hfin hX.pseudo
    (hLc.union isOpen_interior.isClosed_compl) fun p hp h => h.elim (hL p hp) fun h => h (hfK hp)
  refine ⟨Y, hY, ?_, hYX.mono subset_union_left⟩
  filter_upwards [hX.std, hK.compl_mem_cocompact] with x hx hxK
  rw [hYX (Or.inr fun h => hxK (interior_subset h)), hx]

end Published2.Links.Morse
