import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Class
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Existence.Proofs.AssignedMap

/-!
# The class of a map assigned to a step between link diagrams

A map assigned to a step between two marked link diagrams has the class of the cobordism of this
step.

## Main results

* `FurtherTheorems.TangleCobordism.hasClass_of_isMadeBy`.
-/

open CategoryTheory KhovanovRozansky
open Canon.Bridge.KhovanovRozansky (exists_eq_discMatching isMadeBy_dress_inverse)

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} (hn : 0 < n) {K : Knot.Frame X}
  {K' : Knot.Frame Y} {E : Knot.LinkCobordism K.link K'.link} {s : Knot.MovieStep X Y}

/-- A map assigned to a step is a morphism of the marked complexes. -/
theorem isChainMap_of_isLocallyAssignedMap {L : DiscMatching X Y} {k : Knot.MoveKind}
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hg : L.IsLocallyAssignedMap n k g) :
    L.marking.IsChainMap n L.marking' (stepParity X Y k) 0
      ((1 - (n : ℤ)) * stepEulerCharacteristic k) g := by
  cases k
  case isotopy => exact (mul_zero (1 - (n : ℤ))).symm ▸ hg.1.isChainMap
  case reidemeister => exact (mul_zero (1 - (n : ℤ))).symm ▸ hg.1.isChainMap
  all_goals exact hg.2.2.1

/-- A map assigned to a step that makes the matching of the marks has the class of the cobordism of
this step. -/
theorem hasClass_of_isMadeBy (h : s.IsRealizedBy K K' E) (hk : s.kind ≠ .reidemeister)
    {L : DiscMatching X Y} (hL : L.IsMadeBy s) {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}
    (hg : L.IsLocallyAssignedMap n s.kind g) : HasClass g (linkClass hn E) := by
  have hc := isChainMap_of_isLocallyAssignedMap hg
  obtain ⟨φ, hφ, hi⟩ := DiscMatching.exists_induces_of_lift hL.2.1 hc
    (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hL.1)
    fun _ _ _ _ => DiscMatching.represents_zero_of_isCycleOver_zero hL.1 hL.2.1 hc
  refine ⟨_, _, ⟨φ, _, hφ⟩, hi, Eq.symm ?_⟩
  obtain ⟨μ, hμ, hE⟩ := isDressedClass_of_isRealizedBy hn h hk
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ := exists_eq_discMatching L hL.1 hL.2.1
    fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩
  exact class_eq_of_isMadeBy_dress_inverse μ hμ.1 hE hL (isMadeBy_dress_inverse (h₁ := h₁)
    (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) hμ hk hL) hg hi

end FurtherTheorems.TangleCobordism
