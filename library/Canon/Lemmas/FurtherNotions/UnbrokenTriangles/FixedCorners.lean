/-
The parity of the number of triangles from which no disc can split off, for all regular families
with given paths at the vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyPathPoints
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyRegularPath
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.Convergence

/-!
# Triangles that do not break: families with the same paths at the vertices

In a class of index zero from whose triangles no disc can split off, a regular family over the
triangle has finitely many triangles.  Two regular families with the same paths at the vertices are
joined by a path of families whose triangles form a compact curve between the two times.  So the
numbers of their triangles have the same parity.

## Main results

* `FurtherNotions.UnbrokenTriangles.finite_triangleModuli`: the finiteness.
* `FurtherNotions.UnbrokenTriangles.natCast_card_triangleModuli_eq`: the parity.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
  (hreg : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K)

include Δ hij hjl hil hP hk hμ hJ hp hp' hK hreg in
/-- A regular family has finitely many triangles of the class. -/
theorem finite_triangleModuli : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Finite := by
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hdisc := Δ.discreteTopology_triangleModuli hij hjl hil (hJ 0) (hJ 1) (hJ 2) he hp hp'
    (J := ⟨K, hK⟩) (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T) hreg hμ
  refine IsCompact.finite (isCompact_iff_isSeqCompact.2 fun u hu => ?_) ⟨hdisc⟩
  obtain ⟨φ, hφ, U, hU, hlim⟩ := exists_subseq_tendsto Δ hij hjl hil hP hk (fun _ => hJ) hJ
    (fun _ => hK) hK tendsto_const_nhds hu
  exact ⟨U, hU, φ, hφ, hlim⟩

include Δ hij hjl hil hP hk hμ hJ hp hp' hK hreg in
/-- **The parity of the number of triangles.**  Regular families with the same paths at the vertices
have numbers of triangles of the class with the same parity. -/
theorem natCast_card_triangleModuli_eq {T' : ℝ}
    {K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T' K')
    (hreg' : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K') :
    (Nat.card (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k) : ZMod 2) =
      Nat.card (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hfred := Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp'
  obtain ⟨R, H, hR, hH, hHs, hHc, hH₀, hH₁, hsurj⟩ := Δ.exists_regular_path hij hjl hil (hJ 0)
    (hJ 1) (hJ 2) hp hp' (fun T _ => hfred T) (le_max_right T 1) (hK.mono (le_max_left T 1)) hK'
    hreg hreg'
  have hreal : ∀ a : pathModuli H k, ∃ c : OpenPartialHomeomorph (pathModuli H k) ℝ,
      a ∈ c.source := fun a => Δ.exists_realChart_path hij hjl hil (hJ 0) (hJ 1) (hJ 2) hH hHs hHc
    hp hp' (hfred R) (Δ.hasTriangleFredholmIndex hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' R) hμ
    (fun a Φ Ψ V₀ W₀ ρ R => hsurj x y v k a Φ Ψ V₀ W₀ ρ R) rfl a
  have := (finite_triangleModuli Δ hij hjl hil hP hk hμ hJ hp hp' hK hreg).to_subtype
  have := (finite_triangleModuli Δ hij hjl hil hP hk hμ hJ hp hp' hK' hreg').to_subtype
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have := natCast_card_path_ends_eq_zero (ι := PEmpty)
    (fun τ hτ => (hH₀ τ hτ).mono ball_subset_puncturedTriangle)
    (fun τ hτ => (hH₁ τ hτ).mono ball_subset_puncturedTriangle) hreal (τ₀ := PEmpty.elim) nofun
    (P := PEmpty.elim) (U := PEmpty.elim) (f := PEmpty.elim) (z := PEmpty.elim) nofun nofun nofun
    nofun nofun nofun (Φ := PEmpty.elim) nofun nofun nofun nofun fun w s hs => .inl ?_
  · simpa [CharTwo.add_eq_zero] using this
  obtain ⟨φ, hφ, U, hU, hlim⟩ := exists_subseq_tendsto Δ hij hjl hil hP hk (fun _ => hJ) hJ
    (fun n => hH (w n).1.1) (hH s) ((hHc.tendsto s).comp hs) fun n => (w n).2
  exact ⟨⟨(s, U), hU⟩, φ, hφ,
    tendsto_subtype_rng.2 ((hs.comp hφ.tendsto_atTop).prodMk_nhds hlim)⟩

end FurtherNotions.UnbrokenTriangles

end
