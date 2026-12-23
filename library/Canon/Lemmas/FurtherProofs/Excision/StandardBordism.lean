/-
The cobordism of a torus excision as a bordism between the parts of its ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.DividedEnds
import Canon.Lemmas.FurtherProofs.Excision.StandardTopology
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsStrata
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.RealisedCounts

/-!
# The standard cobordism of an excision as a bordism

The standard cobordism of an excision is an orbifold with ends over the parts of the slices.  Each
part of the orbifold and of its strata has an end, so that the cobordism is a bordism between the
slices.

## Main result

* `FarTopology.Excision.CobordismData.IsDivided.exists_isRealisedBy`: **the bordism.**
-/

open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] borel

local instance {X X' : TwistedLink} {T : TorusExcision X X'} {S : T.StandardCobordism} :
    BorelSpace S.W := ⟨rfl⟩

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ} {ι κ : Type}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ}
  {V : m.bundle.Ends (Bordism.slice D.slice D'.slice) (Bordism.endSign ι κ)}

/-- **The cobordism is a bordism** of the slices. -/
theorem IsDivided.exists_isRealisedBy (hV : IsDivided m D D' V) :
    ∃ (Y : Bordism D.slice D'.slice) (j : OpenPartialHomeomorph Y.Space (Bifold E.atlas)),
      Y.IsRealisedBy V j := by
  have h := E.complexField.isLocallyDouble
  have h1 : m.ends.MeetStrata := m.meetStrata fun x => by
    obtain ⟨C, hC, hxC, ⟨_, hyC, ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩⟩, hCS⟩ := S.exists_isPreconnected x
    · exact ⟨C, hC, hxC, ⟨.inl 0, _, hyC, y,
        show 1 < -1 * y.1 by linarith [show y.1 < -1 from hy.1], rfl⟩, hCS⟩
    · exact ⟨C, hC, hxC, ⟨.inr 0, _, hyC, y, show 1 < 1 * y.1 by linarith [show 1 < y.1 from hy.1],
        rfl⟩, hCS⟩
  refine Bordism.exists_isRealisedBy (by simp) h.hasIndexStep fun U hU hU' => ?_
  obtain ⟨y, hyU, hy⟩ := h1.exists_time_pos_of_isClopenOnStrata h hU hU'
  exact ⟨y, hyU, hV.time_pos hy⟩

end FarTopology.Excision.CobordismData
