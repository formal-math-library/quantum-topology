/-
Connections between two connections of the ends of a cobordism as one-forms on double covers.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SingularCobordism.Ends
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Reference

/-!
# Connections between two connections of the ends of a cobordism

Before a time `a` and after a later time `b` let a cobordism of links with an arc be a product.  Two
connections of the links are joined by cutting off their differences from the model connection at
these times.  The connection over the cobordism which this gives is smooth over the orbifold: its
difference from the model connection is smooth on the double covers.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.isOrbifoldForm_between`: these one-forms are smooth on the
  double covers.
-/

open scoped Manifold Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

variable {S : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {W : ℝ → Set ℍ[ℝ]} {A₀ : PairPath} {a b : ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {ζ₁ ζ₀ : SimpleFunction} {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ₁) 3}
  {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3} {F₁ : QuaternionBundle T₁} {F₀ : QuaternionBundle T₀}
  {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {g₁ : ConeMetric ζ₁}
  {g₀ : ConeMetric ζ₀} {M₁ M₀ β₁ β₀ : Form} {R₁ R₀ : Gram}

/-- **A connection between two connections of the ends** of a cobordism is smooth on the double
covers, where the ends begin at the times `a < b`. -/
theorem IsStructureOf.isOrbifoldForm_between (hD : IsStructureOf D S G)
    (hF : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (hab : a < b)
    (hζ₁ : IsDefiningFunction Γ₁ ζ₁.toFun) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    (hM₁ : IsSingularModel Γ₁ M₁) (hM₀ : IsSingularModel Γ₀ M₀)
    (h₁ : IsSphere Γ₁.complement g₁.gram M₁ R₁ F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ R₀ F₀ fun x => x.1)
    (hc₁ : IsCollar (Iio a) S W G A₀ R g₁ Γ₁.complement M₁ R₁)
    (hc₀ : IsCollar (Ioi b) S W G A₀ R g₀ Γ₀.complement M₀ R₀)
    (hβ₁ : β₁ ∈ configurationSpace Γ₁.complement g₁.gram M₁)
    (hβ₀ : β₀ ∈ configurationSpace Γ₀.complement g₀.gram M₀) :
    IsOrbifoldForm S W G A₀ fun t => (0, Real.smoothTransition (a - t) • (β₁ - M₁) +
      Real.smoothTransition (t - b) • (β₀ - M₀)) := by
  obtain ⟨T', F', Z, hF', hZ₁, hZ₀⟩ := hF.exists_cobordism hab (0 : SliceTerm F₁) (0 : SliceTerm F₀)
    hD hζ₁ hζ₀ hM₁ hM₀ h₁ h₀ hc₁ hc₀
  have e (ζ : SimpleFunction) (y : ConeSphere ζ) : toQuaternion ((toConeSphere ζ).symm y) = y.1 :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply y)
  have hk₁ := hF'.isReadAt (W := Z) (k := .inl 0) h₁ (c := a) (fun p hp => by
    have hp' : 0 < -1 * p.1 := hp
    rw [hZ₁ p (by linarith), e, add_comm]) fun t ht => hc₁.slice_eq (by
      have ht' : 0 < -1 * t := ht
      exact mem_Iio.2 (by linarith))
  have hk₀ := hF'.isReadAt (W := Z) (k := .inr 0) h₀ (c := b) (fun p hp => by
    have hp' : 0 < 1 * p.1 := hp
    rw [hZ₀ p (by linarith), e, add_comm]) fun t ht => hc₀.slice_eq (by
      have ht' : 0 < 1 * t := ht
      exact mem_Ioi.2 (by linarith))
  obtain ⟨u, hu, hu', -⟩ := hF'.exists_isField_between h₁ h₀ hab.le hk₁ hk₀ hβ₁ hβ₀
    (B := fun t => A₀ t + (0, Real.smoothTransition (a - t) • (β₁ - M₁) +
      Real.smoothTransition (t - b) • (β₀ - M₀))) fun _ => rfl
  refine hD.isOrbifoldForm hF' hW hu.1 fun q hq => (hu' q hq).trans ?_
  exact congrArg (InstantonKnot.readPath R _ · q) (funext fun t => add_sub_cancel_left _ _)

end FurtherProofs.Orbifold
