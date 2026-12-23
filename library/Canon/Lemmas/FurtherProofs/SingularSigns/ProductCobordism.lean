/-
Signs over the product cobordism of a link with an arc.
-/
import Canon.Lemmas.InstantonFloer.SheetEquation
import Canon.Lemmas.FurtherNotions.InstantonSigns.SphereDatum
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns

/-!
# Signs over the product cobordism

The product of the real line with a link with an arc is a cobordism from this link to itself.  For
tame auxiliary data the framings of the connection between the base points have signs.

## Main definition

* `SingularInstanton.CobordismData.IsProduct`: the data of the product cobordism.

## Main result

* `SingularInstanton.CobordismData.IsProduct.exists_hasBaseSigns`: **the signs**.
-/

open scoped Quaternion Topology
open Metric (sphere)

noncomputable section

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The data `c` are those of the product cobordism of the auxiliary data `a`, without secondary
perturbations. -/
structure CobordismData.IsProduct {a : AuxData Γ M} (c : CobordismData Γ.linkCylinder a a) :
    Prop where
  sheet : c.sheet = Γ.arcCylinder
  metric : c.metric = fun _ x => productGram (a.metric x)
  model : c.model = fun _ => (0, M)
  secondary₁ : c.secondary₁ = fun _ => 0
  secondary₀ : c.secondary₀ = fun _ => 0

namespace CobordismData.IsProduct

variable {a : AuxData Γ M} {c : CobordismData Γ.linkCylinder a a} (hc : c.IsProduct)
include hc

/-- The product cobordism without its perturbations. -/
theorem isGeometry : IsGeometry Γ Γ a.metric a.metric M M Γ.linkCylinder Γ.arcCylinder
    (fun _ x => productGram (a.metric x)) fun _ => (0, M) := by
  obtain ⟨-, -, ε, hε, hflat, -⟩ := a.isSingularModel
  have h1 : IsSheet Γ.linkCylinder Γ.arcCylinder := hc.sheet ▸ c.isSheet
  refine ⟨hc.model ▸ hc.metric ▸ hc.sheet ▸ c.isCobordismBetween rfl rfl,
    fun _ => h1.exists_isSurfaceFunctionOn, fun p hp => ?_⟩
  filter_upwards [(Metric.isOpen_thickening.preimage continuous_snd).mem_nhds
    (Metric.self_subset_thickening hε Γ.singularSet hp)] with q hq hqV k
  rw [Γ.sliceComplement_cylinder] at hqV
  exact ⟨by simp [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def], hflat k _ ⟨hqV, hq⟩⟩

/-- **Signs over the product cobordism.** -/
theorem exists_hasBaseSigns (ha : IsTame Γ.complement a.metric M a.perturbation)
    {J₁ J₀ : TangentField Γ.link} (j : AlmostComplexStructure Γ.linkCylinder J₁ J₀) {J : Gram4}
    (hJ : j.IsOrthogonalPart c J) {σ₁ σ₀ : Border PairPath PairPath → ℤ}
    (hσ₁ : (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J₁.toFun) a.basepoint) σ₁)
    (hσ₀ : (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
      a.perturbation (unitField a.metric J₀.toFun) a.basepoint) σ₀) :
    ∃ ρ, HasBaseSigns c j σ₁ σ₀ ρ := by
  have hz : IsTame Γ.complement a.metric M (fun _ => 0) := by
    obtain ⟨hΓ, F, C, hF, -⟩ := ha
    exact ⟨hΓ, F, C, hF, 0, by first | exact zero_mem _ | simp [perturbationSequences],
      fun B _ => by simp⟩
  exact c.exists_hasBaseSigns_of_isTame (hc.secondary₁ ▸ hz) (hc.secondary₀ ▸ hz) ha ha j hJ hσ₁ hσ₀

end CobordismData.IsProduct

end SingularInstanton
