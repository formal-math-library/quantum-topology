/-
The signs of solutions over a cobordism from orientations of paths of connections over its ends.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.JoinedProducts
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameCobordisms

/-!
# Signs of solutions and the two-element sets `Λ(β)`

An isolated solution `A` from `β₁` to `β₀` over a cobordism of links with an arc carries elements of
`Λ(β₁) = Λ(θ₁, β₁)` to elements of `Λ(β₀) = Λ(θ₀, β₀)`, for an I-orientation of the cobordism.  Here
`θ₁` and `θ₀` are the base points of the two ends.

## Main result

* `SingularInstanton.CobordismData.isCobordismSign_iff_isJoinedProduct`: **the sign of an isolated
  solution.**
-/

open scoped Quaternion Topology
open SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])} {β₁ β₀ : Form} {A : PairPath} {μ : Set (Border PairPath PairPath)}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}

/-- **The sign of an isolated solution** `A` is that by which it carries orientations of the paths
from the base points to its limits.  Let `κ₁` and `κ₀` be the elements of `Λ(β₁)` and `Λ(β₀)` which
the pairs `o₁` and `o₀` of orientations give.  Then `A` carries `o₁` to `σ o₀`, for an I-orientation
`μ` of the cobordism, if and only if `1_A κ₁ = σ κ₀ μ`. -/
theorem isCobordismSign_iff_isJoinedProduct (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A)
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A)
    (hμ : μ ∈ c.orientations)
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀)
    {κ₁ : a₁.PathOrientation a₁.basepoint β₁} {κ₀ : a₀.PathOrientation a₀.basepoint β₀}
    (h₁ : ∀ p ∈ o₁.1, ∀ q ∈ o₁.2, κ₁.HasEnds J₁ p q 1)
    (h₀ : ∀ p ∈ o₀.1, ∀ q ∈ o₀.2, κ₀.HasEnds J₀ p q 1) {σ : ℤ} :
    IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ ↔
      IsJoinedProduct c.complement c.metric c.perturbation A c.baseConnection
        {b | b.m = 0 ∧ b.n = 0} κ₁ κ₀ μ σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  obtain ⟨a, ha, hAa, hl₁, hi⟩ := h.exists_isField_solution hβ₁ hβ₀ hA hA'
  obtain ⟨a', ha', hAa', hl₀⟩ := h.exists_isField_baseConnection
  obtain ⟨i₁, i₀⟩ := h.isInvertible_limitTerm hβ₁ hβ₀
  obtain ⟨𝒮⟩ := h.isCobordism.nonempty_bordismSpaces
  obtain ⟨L, hL, i⟩ := exists_isExtension_level_zero 𝒮 hi
  have hp := exists_isJoinedProduct (h.isCobordism.isClock h.isReadAt_incoming h.isReadAt_outgoing)
    h.isCobordism h.incoming h.outgoing h.isReadAt_incoming h.isReadAt_outgoing h.isCylindrical
    h.metric_eq h.isReadAs_operator h.isDiracOver_operator a₁.isAdmissible.2.2.2.2.2.2 hβ₁.1
    a₀.isAdmissible.2.2.2.2.2.2 hβ₀.1 ha ha' hAa hAa' hl₁ hl₀ i₁ i₀
    ⟨fun j => j.elim0, fun i => i.elim0⟩ hL i hμ κ₁ κ₀
  rw [← setOf_level_zero] at hp
  refine Iff.trans ⟨fun h => h.2.2.2.2.2, fun h => ⟨⟨hβ₁, hβ₀⟩, ⟨hA, hA'⟩, hμ, ho₁, ho₀, h⟩⟩
    (exists_hasJoinedSign_iff_isJoinedProduct ha₁ ha₀ hβ₁.1 hβ₀.1 ho₁ ho₀ h₁ h₀
      (h.joinedSigns hβ₁ hβ₀ hA hA' hμ ho₁ ho₀).1 hp)

end SingularInstanton.CobordismData
