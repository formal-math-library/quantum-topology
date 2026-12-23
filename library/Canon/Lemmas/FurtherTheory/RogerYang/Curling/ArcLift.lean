/-
Lifts of the arcs of a generalized multicurve.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.CrossingSquare
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.MaxMoves

/-!
# Lifts of arcs

The lift of an arc of a punctured surface runs from a cusp to a cusp.  For an arc in general
position it crosses itself in double points.

## Main result

* `FurtherTheory.RogerYang.IsGeneric.isCrossingArc`
-/

open Filter Set Skein.KRel Skein.RogerYang Skein.RogerYang.Classical Topology UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {p : ℍ → S}
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}

/-- **The lift of an arc in general position** crosses itself in double points. -/
theorem IsGeneric.isCrossingArc (hgen : IsGeneric V K) (hK : IsShadow V K) (hι : IsOpenEmbedding ι)
    (hp : IsLocalHomeomorph p) {j : Fin m} {c : ℝ → ℍ} {g₀ g₁ : SL(2, ℝ)}
    (hc : ContinuousOn c (Ioo 0 1)) (hk : ∀ u ∈ Ioo (0 : ℝ) 1, ι (p (c u)) = K (.inr j) u)
    (h₀ : Tendsto (fun t => g₀⁻¹ • c t) (𝓝[>] 0) atImInfty)
    (h₁ : Tendsto (fun t => g₁⁻¹ • c t) (𝓝[<] 1) atImInfty) : IsCrossingArc g₀ g₁ c := by
  have hI : interior (coreDom (n := n) (m := m) (.inr j)) = Ioo 0 1 := interior_Icc
  have hne : ∀ {s t : ℝ}, s ≠ t → ¬SameParam (n := n) (m := m) (.inr j) (.inr j) s t :=
    fun hst h => h.2.elim hst fun h => Bool.false_ne_true h.1
  refine ⟨hc, h₀, h₁, fun s t hs hst ht e => ?_, fun s t u hs hst htu hu e e' => ?_⟩
  · exact hgen.exists_isCrossingSquare hK hι hp (by rwa [hI]) (by rwa [hI])
      (by rw [hI]; exact ⟨hs, hst.trans ht⟩) (by rw [hI]; exact ⟨hs.trans hst, ht⟩) e (hne hst.ne)
  · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs, hst.trans (htu.trans hu)⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans hst, htu.trans hu⟩
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans (hst.trans htu), hu⟩
    have hV : K (.inr j) s ∉ V := by
      rw [hK.arcs.mem_iff j s (Ioo_subset_Icc_self hs')]
      exact not_or.2 ⟨hs'.1.ne', hs'.2.ne⟩
    rcases hgen.double (.inr j) (.inr j) s (Ioo_subset_Icc_self hs') t (Ioo_subset_Icc_self ht')
      (by rw [← hk s hs', ← hk t ht', e]) (hne hst.ne) hV (.inr j) u (Ioo_subset_Icc_self hu')
      (by rw [← hk s hs', ← hk u hu', e']) with h | h
    · exact hne (hst.trans htu).ne' h
    · exact hne htu.ne' h

end FurtherTheory.RogerYang
