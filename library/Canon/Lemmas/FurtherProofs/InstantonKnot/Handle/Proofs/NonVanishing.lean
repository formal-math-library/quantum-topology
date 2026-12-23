/-
The sutured instanton homology of closed three-manifolds in the cylinder over a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.CrossNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Twist
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Closures in the cylinder over a closure

Let a closed three-manifold `K` in the cylinder over a closure `C` separate the ends, and let the
surface and the curve of a closure on `K` be the preimages of those of `C`.  If the sutured
instanton homology of `C` does not vanish, then neither does that of the closure on `K`.

## Main results

* `FurtherProofs.InstantonKnot.IsCrossNeck.suturedHomology_ne_bot`
-/

open scoped Manifold ContDiff
open Set Manifold Function Module InstantonFloer.Admissible Sutured
open FurtherProofs.PropertyP (IsCircleMap)
open FurtherProofs.AdmissibleFloer (apply_mem_maxGenEigenspace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Closures in the cylinder over a closure have homology** if that closure has. -/
theorem IsCrossNeck.suturedHomology_ne_bot {M M' Y K : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
    [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K]
    [T2Space K] [CompactSpace K] [ConnectedSpace K] {oK : Manifold.Orientation (𝓡 3) K}
    {c : OpenPartialHomeomorph (ℝ × K) (ℝ × Y)} {t : ℝ × Y → ℝ} {b : ℝ}
    (h : IsCrossNeck oK oY c t b) (F : Values) (L : OperatorLaws) {C : γ.Closure oY}
    {C' : γ'.Closure oK} (hC : ∀ y, C'.dual y = C.dual (c (0, y)).2) (hg : C'.genus = C.genus)
    {w : Set Y} (hw : IsOddCurve C w)
    (h0 : ∀ (a : FloerData oY w) (d : OrientationData a), d.suturedHomology C.fibreSurface ≠ ⊥)
    (hs : ∀ y, (c (0, y)).2 ∈ w → Surjective (mfderiv (𝓡 3) (𝓡 3) (fun y => (c (0, y)).2) y))
    {w' : Set K} (hw' : IsOddCurve C' w') (hww' : w' = (fun y => (c (0, y)).2) ⁻¹' w)
    {a : FloerData oK w'} (d : OrientationData a) : d.suturedHomology C'.fibreSurface ≠ ⊥ := by
  subst hww'
  let A : Marked := .ofClosure C hw.meetsOddly isCircleMap_neg_one
  let B : Marked := .ofClosure C' hw'.meetsOddly isCircleMap_neg_one
  obtain ⟨a₀, ⟨d₀⟩⟩ := L.exists_data A
  obtain ⟨ε₀, hε₀⟩ := L.exists_isParity d₀
  obtain ⟨ε, hε⟩ := L.exists_isParity (A := B) d
  obtain ⟨r₀⟩ := Official.nonempty_markedConnection (A := a₀.atlas) A.orientation
    A.isTransverseCurve fun i => (a₀.isPositive i).1
  obtain ⟨r⟩ := Official.nonempty_markedConnection (A := a.atlas) B.orientation
    B.isTransverseCurve fun i => (a.isPositive i).1
  let N : FloerSlice := ⟨A, a₀, d₀, ε₀, hε₀, r₀, SurgeryFrame.nonempty_orientedFrame _⟩
  let N' : FloerSlice := ⟨B, a, d, ε, hε, r, SurgeryFrame.nonempty_orientedFrame _⟩
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y => (c (0, y)).2 := fun y =>
    contMDiffAt_snd.comp y ((h.contMDiffOn.contMDiffAt (c.open_source.mem_nhds
      (h.mem_source (by norm_num) y))).comp y (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
  obtain ⟨f, hf, hfθ, hfp⟩ := exists_injective_of_isCrossNeck (N := N) (K := N') F h
    (N.isOfLine hP) (N'.isOfLine (hP.comp hp hs))
  have hN : topEigenspace (d₀.muOfMap C.dual) d₀.muPoint C.genus ≠ ⊥ := fun h =>
    h0 a₀ d₀ ((OrientationData.suturedHomology_closure d₀ hw.meetsOddly).trans h)
  rw [d.suturedHomology_closure hw'.meetsOddly]
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hN
  refine (Submodule.ne_bot_iff _).2 ⟨f x, ⟨?_, ?_⟩, (map_ne_zero_iff f hf).2 hx0⟩
  · have h1 := apply_mem_maxGenEigenspace (hfθ C.dual ⟨C.contMDiff_dual, C.norm_dual⟩) hx.1
    rwa [hg, show C'.dual = _ from funext hC]
  · exact apply_mem_maxGenEigenspace hfp hx.2

end FurtherProofs.InstantonKnot

end
