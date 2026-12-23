/-
The product cobordism of the auxiliary data of a link with an arc.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.PerturbationSpace

/-!
# The product cobordism

The cylinders over a link with an arc and the product metric are data of a cobordism from the link
to itself.

## Main definitions

* `SingularInstanton.AuxData.productCobordism`: the data of the product cobordism.
-/

open Metric

noncomputable section

namespace SingularInstanton.AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The product cobordism of auxiliary data: the cylinders over the link and the arc, the
product metric, the model connection constant in the time and no secondary perturbations. -/
def productCobordism (a : AuxData Γ M) : CobordismData Γ.linkCylinder a a where
  sheet := Γ.arcCylinder
  metric _ x := productGram (a.metric x)
  model _ := (0, M)
  secondary₁ _ := 0
  secondary₀ _ := 0
  isSurface := by
    obtain ⟨ζ, hζ, -⟩ := a.isAdmissible.2.2.1
    exact ArcLink.isSurface_linkCylinder hζ
  surface_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  isSheet := Γ.isSheet_arcCylinder
  sheet_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  isOrbifoldMetricAlong := a.isAdmissible.2.2.1.cylinder
  metric_ends := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  isSingularModelAlong := by
    obtain ⟨ζ, hζ, -⟩ := a.isAdmissible.2.2.1
    exact a.isAdmissible.2.2.2.2.2.1.cylinder hζ
  model_ends := ⟨fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
  isHolonomyPerturbation₁ :=
    isHolonomyPerturbation_zero_of_isOpen Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter _ _
  isHolonomyPerturbation₀ :=
    isHolonomyPerturbation_zero_of_isOpen Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter _ _

/-- The slices of the product cobordism are those of the link and the arc. -/
theorem complement_productCobordism (a : AuxData Γ M) :
    a.productCobordism.complement = fun _ => Γ.complement :=
  funext fun t => Γ.sliceComplement_cylinder t

end SingularInstanton.AuxData

end
