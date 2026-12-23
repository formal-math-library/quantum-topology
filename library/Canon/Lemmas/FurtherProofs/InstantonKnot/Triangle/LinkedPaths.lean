/-
Paths between data which are linked.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.LinkedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Frame

/-!
# Paths between linked data

Two data are linked if there is a path between them without solutions of dimension zero.  So the
number of solutions on any regular path between them is zero, up to homotopy.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.isPathMap_zero_of_areLinked`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {N N' : FloerSlice}
  {W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N') (endSign Unit Unit)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
  {σ : SignSystem W Q o₀ r r'} {𝒟 𝒟' : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {p q : Family F Unit}

/-- **Linked data** are joined by paths with the number zero, up to homotopy.  They may be linked
for the ends in another order. -/
theorem isPathMap_zero_of_areLinked (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (hE : finrank ℝ E = 4) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) {κ : Type}
    {K : κ → SliceDatum _} {ε : κ → ℝ} {W' : F.Ends K ε} {e : κ ≃ Unit ⊕ Unit}
    (hW' : W'.IsReindexed W e) (h𝒟' : 𝒟' ⊆ 𝒟) (hpq : Family.AreLinked W' Q 𝒟' p q) :
    IsPathMap σ 𝒟 p q 0 := by
  obtain ⟨P, hP, hd, h0, h1⟩ := hpq
  obtain ⟨a, ha⟩ := h.exists_isPathNumber hp hq
  obtain ⟨K, hK⟩ := ha.exists_eq_of_areLinked h h𝒟 hE hW ⟨P, ⟨hW'.isOver_iff.1 hP.toIsOver,
    fun t => h𝒟' (hP.mem t)⟩, fun x d z hz => hd z ⟨hz.1,
      (hW'.symm.withLimits_eq (hW'.symm.heq_limits x)).subset hz.2.1, hz.2.2⟩, h0, h1⟩
  refine ⟨a, ha, K.chainMap, ?_⟩
  rw [← Entries.chainMap_differentialRight, ← Entries.chainMap_differentialLeft, hK,
    Entries.chainMap_sub]
  abel

end FurtherProofs.InstantonKnot.Bordism
