/-
Surgeries on framed links that Fenn-Rourke moves relate.
-/
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke

/-!
# Surgery along chains of Fenn–Rourke moves

For results of surgery modelled on `ℝ³`, with nothing asked of their topology, a chain of isotopies
and Fenn–Rourke moves gives a homeomorphism that keeps the orientations.  In particular the
direction of a knot and the knot within its isotopy class do not matter.

## Main results

* `Kirby.IsSurgery.exists_homeomorphPreserves_of_fennRourkeEquivalent`
* `Kirby.fennRourkeEquivalent_of_isotopicB_or_reverse`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}

/-- **Fenn–Rourke moves keep the oriented manifold.**  Results of surgery on framed links that a
chain of isotopies and Fenn–Rourke moves relates are homeomorphic, orientations kept. -/
theorem IsSurgery.exists_homeomorphPreserves_of_fennRourkeEquivalent (hM : IsSurgery L M o)
    (hN : IsSurgery L' N o') (h : FennRourkeEquivalent L L') :
    ∃ e : M ≃ₜ N, o.HomeomorphPreserves o' e := by
  obtain ⟨F, a, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨G, b, hG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨P, hP⟩ := F.exists_isSurgeryPresentation
  obtain ⟨Q, hQ⟩ := G.exists_isSurgeryPresentation
  have hFG : F.IsFennRourkeEquivalent G :=
    (eqvGen_iff_of_bridge (Q := @IsFennRourkeMove)
      (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
      (fun a b h => eqvGen_of_spatial_isFennRourkeMove a b h) (x := ⟨m, L⟩) (y := ⟨n, L'⟩)
      (isotopicB_numbering hF (Equiv.refl _)) (isotopicB_numbering hG (Equiv.refl _))).1
      (fennRourkeEquivalent_iff_eqvGen.1 h)
  obtain ⟨e, he⟩ := (hM.areOrientedHomeomorphic_of_isSurgeryPresentation hP hF).trans
    (((hP.areOrientedHomeomorphic_iff_isFennRourkeEquivalent hQ).2 hFG).trans
      (hN.areOrientedHomeomorphic_of_isSurgeryPresentation hQ hG).symm)
  exact ⟨e, (o.homeomorphPreserves_toOther_iff o' e).1 he⟩

/-- Knots that are isotopic up to direction give related framed knots. -/
theorem fennRourkeEquivalent_of_isotopicB_or_reverse
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K' ∨ K.IsotopicB K'.reverse) (f : Fin 1 → ℤ) :
    FennRourkeEquivalent (⟨K, f⟩ : Knot.IntFramedLink (𝓡 3) _ 1) ⟨K', f⟩ := by
  rcases h with h | h
  · exact Relation.ReflTransGen.single (Or.inl
      (show Knot.IntFramedLink.IsotopicB _ _ from
        ⟨Equiv.refl _, fun _ => false,
          (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by simp)).trans h,
          fun _ => rfl⟩))
  · exact Relation.ReflTransGen.single (Or.inl
      (show Knot.IntFramedLink.IsotopicB _ _ from
        ⟨Equiv.refl _, fun _ => true,
          ((h.reorient fun _ => true).trans
            (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by simp [Knot.Link.flip]))),
          fun _ => rfl⟩))

end Kirby

end
