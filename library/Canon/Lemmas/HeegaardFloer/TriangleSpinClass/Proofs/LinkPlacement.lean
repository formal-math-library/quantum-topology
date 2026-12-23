/-
The ends of the trace of a framed link and the common handlebody.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Placement
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Proofs.OutEndMap
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame

/-!
# The ends of the trace of a framed link

The framed link of a Heegaard triple lies in the upper handlebody.  So the trace of the surgery
contains the product of the lower handlebody with the interval, which joins the two ends.

## Main results

* `FloerAnalysis.IsCobordismMap.IsLinkTriple.isPlacement`
-/

open scoped Manifold ContDiff
open HeegaardFloer Manifold Set Function FloerAnalysis.TriangleSpinClass

noncomputable section

namespace FloerAnalysis.IsCobordismMap.IsLinkTriple

open FloerTheory.NegativeDefinite.TraceSquare (Plane outEnd_mem_boundary)

variable {M N : BordismB.ClosedOrientedManifold 3} {D : AnalyticDiagram M.orientation}
  {D' : AnalyticDiagram N.orientation} {r : ℕ}
  {T : Fin r → FramedSphere.Embedding M.orientation 1 2} {W : BordismB M N}
  {c : M.carrier × unitInterval → W.carrier} {h : Fin r → Plane × Plane → W.carrier}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} {hd : D.genus + 1 - 1 = D'.genus + 1 - 1}
  (H : IsLinkTriple T W c h e hd)

include H in
/-- **The placement of the two ends** of the trace of a framed link. -/
theorem isPlacement : IsPlacement M.orientation N.orientation D.lowerBody D'.lowerBody D.inclusion
    (D'.inclusion ∘ e) c W.outEnd where
  isBoundaryPiece_zero := by
    have h1 := isBoundaryPiece_inEnd W (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    exact (funext H.isLinkBordism.inEnd_eq : (fun y => W.inEnd y) = _) ▸ h1
  isBoundaryPiece := isBoundaryPiece_outEnd W (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  regular q hq t := by
    refine H.isLinkBordism.2.2.2.2.2.2.2.1 (q, t) ?_
    rintro ⟨-, a, p, -, hp⟩
    exact (H.range_subset a ⟨p, hp⟩).2 hq
  injOn := H.isLinkBordism.1.injective.injOn
  eq_one y a ha hy := by
    have h0 : a.2 ≠ 0 := fun h0 => by
      rw [show a = (a.1, 0) from Prod.ext rfl h0, ← H.isLinkBordism.inEnd_eq] at hy
      exact disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, hy⟩
    have h1 : a.2 = 1 := ((H.isLinkBordism.eq_zero_or_of_mem_boundary
      (hy ▸ outEnd_mem_boundary y)).resolve_left h0).1
    obtain ⟨y', hy', hyy⟩ := H.isCommonSurface.2.2.2.ge ⟨a.1, ha.resolve_left h0,
      (congrArg (fun t => c (a.1, t)) h1).symm.trans hy.symm⟩
    exact ⟨h1, Sum.inr_injective (W.isClosedEmbedding_sumElim_ends.injective hyy) ▸ hy'⟩
  exists_map := by
    obtain ⟨i, O, hO, hi, hio, hiW, hex⟩ := H.isLinkBordism.exists_endMap
    have hlow : ∀ x ∈ D.lowerBody, ∀ a, x ∉ range (T a).toFun := fun x hx a ha =>
      (H.range_subset a ha).2 hx
    have hex' : ∀ y ∈ D'.lowerBody, y ∈ O ∧ i y ∈ D.lowerBody := fun y hy => by
      obtain ⟨x, hx, hxy⟩ := H.isCommonSurface.2.2.2.le (mem_image_of_mem _ hy)
      obtain ⟨h1, rfl⟩ := hex y x (hlow x hx) hxy.symm
      exact ⟨h1, hx⟩
    exact ⟨i, O, hO, fun y hy => (hex' y hy).1, hi, fun y hy => ⟨hio y hy, hiW y hy⟩,
      fun y hy => (hex' y hy).2, fun p => (hex _ _ (hlow _
        (D.isDiagram.complexStructure.range_eq.le (mem_range_self p)).1)
        (H.isCommonSurface.2.2.1 p)).2⟩

end FloerAnalysis.IsCobordismMap.IsLinkTriple

end
