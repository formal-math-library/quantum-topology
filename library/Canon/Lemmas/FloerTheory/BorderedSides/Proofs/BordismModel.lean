/-
Diagrams of a bordered manifold on a bordism.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BorderedBordism
import Canon.Lemmas.BorderedFloer.Transport.Represents
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Bordered manifolds and bordisms

A bordered manifold is carried by a diffeomorphism to a bordism from its boundary to nothing in
the lowest universe.  The diagrams which represent the manifold represent the bordism, so
questions on diagrams of one manifold are questions on diagrams of one bordism.

## Main results

* `FloerTheory.BorderedSides.exists_bordismModel`: the bordism.
-/

open scoped Manifold ContDiff
open Set BorderedFloer

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **A bordism carrying the diagrams of a bordered manifold.** -/
theorem exists_bordismModel {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) :
    ∃ (M : BordismB.ClosedOrientedManifold 2)
      (W : BordismB M (BordismB.ClosedOrientedManifold.empty 2)) (ψ : Z.Surface → W.carrier),
      IsBorderedManifold Z W.orientation ψ ∧
        ∀ H : AnalyticBorderedDiagram Z, H.Represents o φ → H.Represents W.orientation ψ := by
  obtain ⟨Q, _, _, _, _, oQ, φQ, G, hQ, hloc, hint, hpres, hGφ⟩ := h.exists_smallModel
  have := hQ.compactSpace
  obtain ⟨M, c, hM, hc, hci, hcp, hc0⟩ := exists_bordismB_boundary oQ
  let W : BordismB M (BordismB.ClosedOrientedManifold.empty 2) :=
    { carrier := Q
      orientation := oQ
      inCollar := c
      outCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_inCollar := hc
      injective_inCollar := hci
      preserves_inCollar := hcp
      isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
      injective_outCollar := fun p => isEmptyElim p.2
      reverses_outCollar := fun p => isEmptyElim p.2
      disjoint_range := Set.disjoint_right.2 fun z hz => by
        obtain ⟨p, -⟩ := hz
        exact isEmptyElim p.2
      boundary_eq := by
        refine Subset.antisymm (fun y hy => .inl ?_) (union_subset ?_ ?_)
        · exact ⟨(Manifold.halfLineMk 0, hM.symm ⟨y, hy⟩), by simp [Manifold.halfLineMk],
            (hc0 _).trans (congrArg Subtype.val (hM.apply_symm_apply ⟨y, hy⟩))⟩
        · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
          obtain rfl : t = Manifold.halfLineMk 0 := Subtype.ext (PiLp.ext fun i => by
            rw [Subsingleton.elim i 0]
            simpa [Manifold.halfLineMk] using (ht : t.1 0 = 0))
          rw [hc0]
          exact (hM x).2
        · rintro _ ⟨p, -, rfl⟩
          exact isEmptyElim p.2 }
  let D : Q ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y :=
    IsLocalDiffeomorph.diffeomorphOfBijective (f := G) (fun y => hloc y) G.bijective
  have hD : ∀ y, G.symm y = D.symm y := fun y => by
    rw [G.symm_apply_eq]
    exact (D.apply_symm_apply y).symm
  refine ⟨M, W, φQ, hQ, fun H hH => hH.comp_homeomorph G.symm (fun y hy => ?_) (fun y _ => ?_)
    (fun y _ => ?_) (fun x => ?_) hQ⟩
  · rw [hD]
    exact ((D.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).1 hy
  · rw [show (G.symm : Y → Q) = D.symm from funext hD]
    exact D.symm.isLocalDiffeomorph y
  · rw [show (G.symm : Y → Q) = D.symm from funext hD]
    exact Manifold.Orientation.Preserves.diffeomorph_symm (f := D) hpres y
  · rw [G.symm_apply_eq, hGφ]

end FloerTheory.BorderedSides

end
