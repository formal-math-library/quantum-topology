import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingClass
import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Step

/-!
# The class of the maps assigned to a step that is dressed

Let a matching of two marked link diagrams be made by a step, and, seen through the inverse
relabellings of a dressed step, by the step that is dressed.  If the morphism of the dressed step is
that of a cobordism, the maps assigned to the step have the class of this cobordism, and for an
isotopy and a Reidemeister move there is one.

## Main results

* `FurtherTheorems.TangleCobordism.hasClass_of_isMadeBy_dress`: the class of the assigned maps.
* `FurtherTheorems.TangleCobordism.exists_isLocallyAssignedMap_of_isMadeBy_dress`: there is one.
-/

open CategoryTheory KhovanovRozansky
open Canon.Bridge.KhovanovRozansky (discMatching exists_eq_discMatching toLinkMarking)
open Canon.LinkHomology (DressedStep)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)

noncomputable section

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {n : ℕ} (hn : 0 < n) {K : Knot.Frame X}
  {K' : Knot.Frame Y} {E : Knot.LinkCobordism K.link K'.link} {s : Knot.MovieStep X Y}
  {L : DiscMatching X Y} {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- The maps assigned to a step have the class of a cobordism with the morphism of the dressed
step. -/
theorem hasClass_of_isMadeBy_dress (hL : L.IsMadeBy s) (hμ : μ.step.codeKind = s.kind)
    (hE : ∀ ρ₀ χ ρ₁, Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ₀ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
      Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ₁ →
      frameClass hn K K' E = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom)
    (hd : ∀ {m : LinkMarking X} {m' : LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅},
      L = discMatching m m' σ τ α →
      (DiagramMatching.dress μ.pre.inverse μ.post.inverse
        (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
          DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step)
    {g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n} (hg : L.IsLocallyAssignedMap n s.kind g) :
    HasClass g (linkClass hn E) := by
  have hc := isChainMap_of_isLocallyAssignedMap hg
  obtain ⟨φ, hφ, hi⟩ := DiscMatching.exists_induces_of_lift hL.2.1 hc
    (fun _ _ _ _ => LinkMarking.exists_isCycle_forget_eq hL.1)
    fun _ _ _ _ => DiscMatching.represents_zero_of_isCycleOver_zero hL.1 hL.2.1 hc
  refine ⟨_, _, ⟨φ, _, hφ⟩, hi, Eq.symm ?_⟩
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ := exists_eq_discMatching L hL.1 hL.2.1
    fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩
  exact class_eq_of_isMadeBy_dress_inverse μ hμ hE hL
    (hd (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) rfl) hg hi

include hn in
/-- An isotopy and a Reidemeister move have an assigned map. -/
theorem exists_isLocallyAssignedMap_of_isMadeBy_dress (hL : L.IsMadeBy s)
    (hμ : μ.step.codeKind = s.kind) (hk : s.kind = .isotopy ∨ s.kind = .reidemeister)
    (hd : ∀ {m : LinkMarking X} {m' : LinkMarking Y} {h₁ h₂ σ τ α h₃ h₄ h₅},
      L = discMatching m m' σ τ α →
      (DiagramMatching.dress μ.pre.inverse μ.post.inverse
        (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
          DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step) :
    ∃ g, L.IsLocallyAssignedMap n s.kind g := by
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ := exists_eq_discMatching L hL.1 hL.2.1
    fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩
  exact exists_isLocallyAssignedMap_of_isMadeBy_dress_inverse hn μ hμ hL
    (hd (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) rfl) fun h => by simp [h] at hk

end FurtherTheorems.TangleCobordism
