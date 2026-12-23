/-
A blown down circle leaves a knot of a known type.
-/
import Canon.Lemmas.Kirby.DualHandles.StateChain
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.BlowDown
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.FennRourkeSurgery
import Canon.Lemmas.Knot.PolygonChain.Class

/-!
# Blowing down to a knot

## Main results

* `Kirby.ExoticTrace.IsBlowDownPosition.fennRourkeEquivalent_knot`: the circle framed one and a
  component framed zero that it links once give the knot after the twist, framed minus one.
-/

open Kirby.DualHandles Knot Metric PolyLink
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- **Blowing down to a knot**: if the twisted component is isotopic to `K` up to direction, the
position with framings `(1, 0)` and linking number `±1` is related to `K` framed `-1`. -/
theorem IsBlowDownPosition.fennRourkeEquivalent_knot {u u' : Fin 2 → List IntPoint}
    {strands : List (Strand 1)} (h : IsBlowDownPosition u u' strands) {l : List IntPoint}
    (hl : u' 1 = l) (hP : (realLink u).Embedded) (hP' : (realLink u').Embedded)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hrec : ∀ L₁, IsRoundedBy (realLink (stateLists 1 [l])) L₁ →
      L₁.toSphere.IsotopicB K ∨ L₁.toSphere.IsotopicB K.reverse)
    {L : Knot.Link 𝓘(ℝ, R3) R3 2} (hL : IsRoundedBy (realLink u) L)
    (hlk : L.linkingNumber 1 0 ^ 2 = 1) :
    FennRourkeEquivalent (⟨L.toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨K, fun _ => -1⟩ := by
  obtain ⟨L', hL'⟩ := exists_isRoundedBy hP'
  have hrun : IsRoundedBy (realLink (stateLists 1 [l])) (L'.sublink (Fin.succEmb 1)) := by
    have h₁ := hL'.sublink hP' (Fin.succEmb 1)
    have e : (fun i => realLink u' (Fin.succEmb 1 i)) = realLink (stateLists 1 [l]) := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [realLink, stateLists, hl]
    rwa [e] at h₁
  refine (h.fennRourkeEquivalent hP hP' hL hL' (f := ![1, 0]) (f' := fun _ => -1) rfl
    fun i => ?_).trans (fennRourkeEquivalent_of_isotopicB_or_reverse (hrec _ hrun) _)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [hlk]

end Kirby.ExoticTrace

end
