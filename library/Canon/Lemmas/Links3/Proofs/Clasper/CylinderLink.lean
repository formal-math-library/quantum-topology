/-
String links in the cylinder over a surface, for the two models of the cylinder.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Bridge.Proofs.Clasper.StringLink.Basic

/-!
# String links for two models of the cylinder over a surface

A surface `S` over the plane has the cylinder `S × [0, 1]`. The official `Clasper.StringLink` takes
it as a product of manifolds with boundary, and `Clasper.CylinderLink` takes its charts in
three-space. The two kinds of string links have the same arcs and the same ambient isotopies.

## Main results

* `Published3.Links.stringLinkEquiv`: the two kinds of string links over the same points.
* `Published3.Links.stringLinkEquiv_arc`: the arcs are the same.
* `Published3.Links.equivalent_stringLinkEquiv_iff`: equivalence of string links is the same.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The identity of the cylinder over a surface, as a diffeomorphism between its two models. -/
def cylinderModelDiffeomorph (S : Type*) [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] :
    (S × unitInterval) ≃ₘ⟮I.prod (𝓡∂ 1), Canon.surfaceCylinderModel I⟯ (S × unitInterval) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv _ _ Canon.planeLineEquiv

variable [T2Space S] {n : ℕ} (x : Fin n → S)

/-- The string links over the points `x` for the two models of the cylinder. -/
def stringLinkEquiv : Clasper.StringLink I x ≃ Clasper.CylinderLink I x where
  toFun γ := γ.mapDiffeomorph (cylinderModelDiffeomorph I S) fun _ => rfl
  invFun γ := γ.mapDiffeomorph (cylinderModelDiffeomorph I S).symm fun _ => rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {I x}

/-- The string links for the two models have the same arcs. -/
@[simp]
theorem stringLinkEquiv_arc (γ : Clasper.StringLink I x) (i : Fin n) (t : unitInterval) :
    (stringLinkEquiv I x γ).arc i t = γ.arc i t :=
  rfl

/-- String links for one model are equivalent exactly when they are so for the other. -/
theorem equivalent_stringLinkEquiv_iff {γ γ' : Clasper.StringLink I x} :
    (stringLinkEquiv I x γ).Equivalent (stringLinkEquiv I x γ') ↔ γ.Equivalent γ' :=
  ⟨fun h => h.mapDiffeomorph (cylinderModelDiffeomorph I S).symm fun _ => rfl,
    fun h => h.mapDiffeomorph (cylinderModelDiffeomorph I S) fun _ => rfl⟩

end Published3.Links
