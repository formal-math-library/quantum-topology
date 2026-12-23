import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Centre
import Canon.Geometry.Manifold.Bordism.HigherEmbedded
import Canon.Lemmas.Links2.Proofs.Submanifold.TangentPlane

/-!
# Centres of families of surfaces

A centre of a family of embedded surfaces is a critical point of the last time on a member of the
family.  In the proofs the members lie in `ℝ^∞ × ℝ²` and the tangent vectors are spanned by the
tangent cone.  Each family lies in some `ℝ^N × ℝ²`, and there a centre is a point of a member at
which the projection to the last time is officially not submersive.

## Main results

* `Published2.Links.CobordismLow.surjectsOntoTimesFrom_iff`: the two conditions of submersion.
* `Published2.Links.CobordismLow.exists_isCentre_iff`: the centres.
-/

open Set Manifold Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)

noncomputable section

namespace Published2.Links.CobordismLow

/-- **Submersions onto the last times agree**: let `M` be a family of `n`-dimensional submanifolds
of `ℝ^N × ℝ^n`.  At every point of a member, the tangent vectors of the proofs take all values at
the times from the `i`-th one on exactly when the projection of the member to these times is
officially submersive. -/
theorem surjectsOntoTimesFrom_iff {n l N : ℕ} {M : Set (Point n l)}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hM : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M)) {v : (Fin N → ℝ) × (Fin n → ℝ)}
    {s : Canon.TopologicalSimplex l} (hv : inclPoint N (v, s) ∈ M) (i : Fin n) :
    SurjectsOntoTimesFrom (verticalTangent M (inclPoint N (v, s))) i ↔
      _root_.Bordism.IsSubmersiveAt {w | inclPoint N (w, s) ∈ M} (Ici i) v := by
  have h := Submanifold.tangentPlane_eq_span_tangentConeAt hM (p := (v, s)) hv
  rw [verticalTangent_inclPoint hN]
  refine forall_congr' fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
    exact ⟨e, h.ge he, hw⟩
  · rintro ⟨e, he, hw⟩
    exact ⟨_, ⟨e, h.le he, rfl⟩, hw⟩

/-- **The centres agree**: for every family of surfaces and all large `N`, the members lie in
`ℝ^N × ℝ²`, and the centres of the family are the points of its members at which the projection of
the member to the last time is officially not submersive. -/
theorem exists_isCentre_iff {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∀ (e : Ambient 2) (s : Canon.TopologicalSimplex a.len),
      _root_.CobordismLow.Sites.IsCentre σ e s ↔
        ∃ v : (Fin N → ℝ) × (Fin 2 → ℝ), (e, s) = inclPoint N (v, s) ∧
          inclPoint N (v, s) ∈ σ.family.total ∧
            ¬ _root_.Bordism.IsSubmersiveAt {w | inclPoint N (w, s) ∈ σ.family.total} {1} v := by
  obtain ⟨N₀, h⟩ := σ.family.isBordismFamily_total.exists_chart_le
  refine ⟨N₀, fun N hN e s => ?_⟩
  obtain ⟨h0, hM⟩ := h N hN
  have hI : (Ici 1 : Set (Fin 2)) = {1} := Ici_top
  constructor
  · rintro ⟨he, hs⟩
    obtain ⟨⟨v, s'⟩, hv⟩ := exists_inclPoint (h0 _ he)
    obtain rfl : s' = s := congrArg Prod.snd hv
    rw [← hv] at he hs
    exact ⟨v, hv.symm, he, by rwa [← hI, ← surjectsOntoTimesFrom_iff h0 hM he]⟩
  · rintro ⟨v, hv, he, hs⟩
    rw [_root_.CobordismLow.Sites.IsCentre, hv, surjectsOntoTimesFrom_iff h0 hM he, hI]
    exact ⟨he, hs⟩

end Published2.Links.CobordismLow
