/-
A regular triangle and a regular continuation disc leaving its top vertex as pieces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Pieces
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.StripPiece
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TopVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckPieces

/-!
# The pieces at the top vertex

A regular triangle of index zero and a regular disc of index zero of a family of paths that
begins with the path of the triangle at its top vertex are two nondegenerate pieces in joined
chart families.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_topPieces`: the pieces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Punctured Continuation

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T₀ T' : ℝ}

/-- **The pieces at the top vertex.**  A regular triangle and a regular continuation disc, both of
index zero, with a common vertex are nondegenerate pieces in joined chart families. -/
theorem exists_topPieces (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    {F : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀ p)
    (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀ p)
    {x y v z : SymmetricProductSpace D.Surface D.d}
    {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hk : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F.1 k)
    (hregu : IsRegularTriangle p F.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hS : IsPathJoining S J J' T') (hSp : ∀ t, (Δ.pairData i l hil).IsPath (S t))
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v z}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0)
    (hw : w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v z φ)
    (hregw : IsRegularMember p S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v z w) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R,
    ∃ P : ∀ k, PuncturedPiece (CR.realSubspace D.d) (isSpaced_vertexPunctures k) p (Fin 0 → ℝ),
      IsTopPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y v z F.1 S u w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P ∧
      T₀ ≤ R ∧ T' ≤ R := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hs := Δ.isSmoothTriangle_of_mem hij hjl hil hJij hJjl hJ hu
  obtain ⟨K, hK, hpc⟩ := Δ.exists_pieceTriangle_of_mem hij hjl hil hJij hJjl hJ
    (he j i hij.symm) hu
  obtain ⟨hwW, -, -⟩ := (mem_discs_iff hS).1 hw
  obtain ⟨hv, hz⟩ := D.mem_of_isWhitneyDisk hwW
  obtain ⟨hwsm, hwends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds (Δ.pairData i l hil)
    (x := ⟨v, hv⟩) (y := ⟨z, hz⟩) hS hSp hw
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, h, ⟨ξ, hξ, hξb⟩, hread⟩ :=
    Δ.exists_joinedTop hij hjl hil hJ (he i l hil) hp' hs.1 hs.2.1 hK hpc hwW hv hz hwsm hwends
  obtain ⟨hW, rfl, -⟩ := id hu
  obtain ⟨Q₁, hQ₁, hQ₁r, hQ₁a, hQ₁b, hQ₁s⟩ := exists_piece_of_regular_triangle hp hp'
    (Δ.hasTriangleCoefficients hij hjl Jij Jjl J T₀) hfred hindex F hs hregu hk h.fst hξ hξb
  obtain ⟨Q₂, hQ₂, hQ₂r, hQ₂a, hQ₂b, hQ₂s⟩ := exists_puncturedPiece_of_isRegularMember
    (A := Δ.pairData i l hil) (x := ⟨v, hv⟩) (y := ⟨z, hz⟩) hS hSp hp hp' hw hregw hφ h.snd
    (half_pos h.snd.radius_pos) (half_lt_self h.snd.radius_pos)
    fun q hq => ⟨(hread q hq).1, (hread q hq).2.trans (by linarith)⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, max R (max T₀ T'), fun k => match k with
    | false => Q₁
    | true => Q₂, ⟨h.mono (le_max_left _ _), ?_, ?_, hQ₁a, hQ₁b, hQ₂a, hQ₂b, hQ₁s,
      fun q hq => (hQ₂s q hq).1⟩, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  · rintro (_ | _)
    exacts [hQ₁r, hQ₂r]
  · rintro (_ | _)
    exacts [hQ₁, hQ₂]

end FloerAnalysis.MultiAnalyticData
