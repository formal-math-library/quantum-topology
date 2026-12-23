/-
The orientation of a cobordism of links with an arc that an almost complex structure gives.
-/
import Canon.Lemmas.InstantonFloer.ComplexOrientation
import Canon.Lemmas.InstantonFloer.OrthogonalExists
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns

/-!
# The I-orientation of an almost complex structure

Over a cobordism between links with tame auxiliary data an almost complex structure and framings of
the two base points give one of the two I-orientations.

## Main result

* `SingularInstanton.CobordismData.complexOrientation_mem_orientations`
-/

open scoped Quaternion Topology
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])}

/-- **An almost complex structure gives an I-orientation**: over a cobordism between links with tame
auxiliary data the orientation of the operator `D_{A_θ}` that an almost complex structure and
framings of the two base points give is one of the two I-orientations. -/
theorem complexOrientation_mem_orientations (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀) (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    c.complexOrientation j c.baseConnection τ₁ τ₀ ∈ c.orientations := by
  obtain ⟨J', hJ⟩ := j.exists_isOrthogonalPart c
  obtain ⟨τ₁, -, ⟨⟨b₁, -, rfl⟩, -⟩, hb₁, -⟩ := τ₁
  obtain ⟨τ₀, -, ⟨⟨b₀, -, rfl⟩, -⟩, hb₀, -⟩ := τ₀
  obtain ⟨σ₁, h₁, -⟩ := a₁.exists_hasFramingSigns ha₁ J₁
  obtain ⟨σ₀, h₀, -⟩ := a₀.exists_hasFramingSigns ha₀ J₀
  obtain ⟨ρ, hρ⟩ := c.exists_hasBaseSigns_of_isTame hs₁ hs₀ ha₁ ha₀ j hJ h₁ h₀
  exact hρ.complexOrientation_mem h₁ h₀ hb₁ hb₀

end SingularInstanton.CobordismData
