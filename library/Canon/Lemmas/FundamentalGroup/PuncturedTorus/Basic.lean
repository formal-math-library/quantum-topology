/-
First lemmas: the fundamental group of the punctured torus.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The fundamental group of the punctured torus: first lemmas
-/

open Set MulOpposite unitInterval

namespace FundamentalGroup

namespace PuncturedTorus

/-- A set that is deformed inside itself to one of its points is simply connected. -/
theorem isSimplyConnected_of_deformation {E : Type*} [TopologicalSpace E] {S : Set E}
    (F : ℝ × E → E) (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ S))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, F (t, x) ∈ S) (h0 : ∀ x ∈ S, F (0, x) = x)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h1 : ∀ x ∈ S, F (1, x) = x₀) : IsSimplyConnected S := by
  have hc : Continuous fun p : I × S => (⟨F (p.1, p.2), hS p.1 p.1.2 p.2 p.2.2⟩ : S) :=
    Continuous.subtype_mk (hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩) _
  have h : (ContinuousMap.id S).Homotopic (ContinuousMap.const S ⟨x₀, hx₀⟩) :=
    ⟨{ toFun := fun p => ⟨F (p.1, p.2), hS p.1 p.1.2 p.2 p.2.2⟩
       continuous_toFun := hc
       map_zero_left := fun x => Subtype.ext (h0 x x.2)
       map_one_left := fun x => Subtype.ext (h1 x x.2) }⟩
  have : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).2 ⟨⟨x₀, hx₀⟩, h⟩
  exact SimplyConnectedSpace.ofContractible S

end PuncturedTorus

end FundamentalGroup
