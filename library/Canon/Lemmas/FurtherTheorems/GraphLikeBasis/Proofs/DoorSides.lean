/-
Lollipops round a hole as tangles of the two parts of a cut cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands
import Canon.Lemmas.WRT.PointStateSpace.Empty

/-!
# Drawn tangles in the parts of a cut cylinder

A cylinder over a surface with banded points is cut into two parts.  A tangle which is drawn over
the points and stays in one of the parts runs through this part, without points at the cut.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsLowerLollipop.isThrough`: the incoming part.
* `FurtherTheorems.GraphLikeBasis.isThrough_preimage_union`: the outgoing part, with closed bands
  beside the tangle.
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum FurtherNotions.PointAction Set
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints)
open scoped Manifold

namespace FurtherTheorems.GraphLikeBasis

/-- A tangle that runs through to no strands is one of the incoming end. -/
theorem isTangle_inCollar_of_isThrough {R S : ExtendedSurface} {P : BandedPoints R}
    {Q : BandedPoints S} {W : BordismB R.surface S.surface} {V : Set W.carrier}
    (h : IsThrough P Q W V) (h0 : Q.strandCount = 0) : P.IsTangle W.inCollar V :=
  let ⟨_, hε, hq⟩ := h.exists_inCollar
  .of_inCollar (h.isRelLink.comp_neg.reindex (finCongr (by rw [h0, zero_add])) fun i t _ => by
    rw [show finCongr _ i = Fin.natAdd _ i from Fin.ext (by simp [h0]), Fin.append_right, neg_neg])
    hε hq

/-- A tangle that runs through from no strands is one of the outgoing end. -/
theorem isTangle_outCollar_of_isThrough {R S : ExtendedSurface} {P : BandedPoints R}
    {Q : BandedPoints S} {W : BordismB R.surface S.surface} {V : Set W.carrier}
    (h : IsThrough P Q W V) (h0 : P.strandCount = 0) : Q.IsTangle W.outCollar V :=
  let ⟨_, hε, hq⟩ := h.exists_outCollar
  .of_outCollar (h.isRelLink.reindex (finCongr (by rw [h0, add_zero])) fun i t _ => by
    rw [show finCongr _ i = Fin.castAdd _ i from Fin.ext rfl, Fin.append_left]) hε hq

variable {S T : ExtendedSurface} {P : BandedPoints S} {D : ExtendedBordismB S T}
  {C : ExtendedBordismB T S} {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  (hDC : D.IsGluing C (cylinder S) l₁ l₂)
include hDC

/-- **A lower lollipop** runs through the incoming part, from the banded points to no points. -/
theorem IsLowerLollipop.isThrough {i : Fin P.count} {c : Fin P.count → ℕ} {e m : ℕ}
    {T₁ : Set (ℝ × ℝ)} {W : Set D.toBordismB.carrier}
    (hW : IsLowerLollipop P i c l₁ l₂ e m T₁ W) :
    IsThrough (P.recolour (update c i m)) (BandedPoints.empty T) D.toBordismB W :=
  isThrough_empty_right.2 ((preimage_image_eq W hDC.1.injective_left : l₁ ⁻¹' (l₁ '' W) = W) ▸
    isTangle_preimage_inCollar _ hDC.1 (isTangle_inCollar_of_isThrough hW.isDrawnTangle.isThrough
      (strandCount_recolour_zero P)) fun _ hz => disjoint_left.1 hW.disjoint hz)

/-- **A drawn tangle of the outgoing part**, with closed bands beside it, runs through this part,
from no points to the banded points. -/
theorem isThrough_preimage_union {c : Fin P.count → ℕ} {T₂ : Fin P.count → Set (ℝ × ℝ)}
    {V : Set (cylinder S).toBordismB.carrier} (hV : IsDrawnTangle P c (fun _ => 0) T₂ V)
    {k : ℕ} {b : Fin k → ℝ × ℝ → (cylinder S).toBordismB.carrier}
    (hb : Skein.IsBandFamily (𝓡∂ (2 + 1)) b) (hd : Disjoint (Skein.bandSet b) V)
    (hC : ∀ z ∈ V ∪ Skein.bandSet b, z ∉ range l₁) :
    IsThrough (BandedPoints.empty T) (P.recolour c) C.toBordismB
      (l₂ ⁻¹' (V ∪ Skein.bandSet b)) := by
  have h := (isJoin_empty (P.recolour fun _ => 0)).isThrough_union (isJoin_empty (P.recolour c))
    hV.isThrough (isThrough_empty_right.2 ((WRT.PointStateSpace.isTangle_empty_inCollar_iff
      (cylinder S) _).2 ⟨⟨Skein.bandSet b, k, b, hb, rfl⟩, rfl⟩)) hd.symm
  exact isThrough_empty_left.2 (isTangle_preimage_outCollar _ hDC.1
    (isTangle_outCollar_of_isThrough h (strandCount_recolour_zero P)) hC)

end FurtherTheorems.GraphLikeBasis

end
