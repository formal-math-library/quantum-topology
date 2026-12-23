/-
Stacks of links in a cylinder over a surface are stackings of string links.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.AComposition
import Canon.Clasper.StringLinkStacking

/-!
# Stacks in the cylinder over a surface and stackings of string links

For a surface `S` modelled on the plane and points `x` of `S`, `Clasper.CylinderLink I x` consists
of the links in `S × [0, 1]`, modelled on space, with one arc from the bottom to the top over each
of the points.  `Clasper.CylinderLink.IsStack γ γ' δ` says that `δ` is made of `γ`, squeezed into
the lower half, and `γ'`, squeezed into the upper half.  The official
`Clasper.StringLink.IsStacking` is the relation of the string links over `x`, in the product of the
manifolds `S` and `[0, 1]`.

## Main results

* `Published2.Links.Clasper.stringLinkEquiv`: the string links over `x` are the links in the
  cylinder modelled on space, with the same arcs.
* `Published2.Links.Clasper.isStack_iff`: the two relations agree.
-/

open _root_.Clasper
open scoped Manifold ContDiff

namespace Published2.Links.Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

omit [T2Space S] in
variable (I S) in
/-- The identity of the cylinder over a surface as a diffeomorphism from the model on the product of
the plane and the line to the model on space. -/
noncomputable def cylinderModelChange :
    (S × unitInterval) ≃ₘ^∞⟮I.prod (𝓡∂ 1), Canon.surfaceCylinderModel I⟯ (S × unitInterval) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv (I.prod (𝓡∂ 1)) (S × unitInterval)
    Canon.planeLineEquiv

/-- The string links over the points `x` of a surface are the links of the same pattern in the
cylinder modelled on space. -/
noncomputable def stringLinkEquiv : StringLink I x ≃ CylinderLink I x where
  toFun γ := γ.mapDiffeomorph (cylinderModelChange I S) fun _ => rfl
  invFun γ := γ.mapDiffeomorph (cylinderModelChange I S).symm fun _ => rfl
  left_inv _ := Link.ext (fun _ _ => rfl) fun _ _ => rfl
  right_inv _ := Link.ext (fun _ _ => rfl) fun _ _ => rfl

/-- The arcs stay the same. -/
@[simp]
theorem stringLinkEquiv_arc (γ : StringLink I x) (i : Fin n) (t : Set.Icc (0 : ℝ) 1) :
    (stringLinkEquiv γ).arc i t = γ.arc i t :=
  rfl

/-- **Stacks and stackings agree**: three string links over points of a surface stand in the
relation `Clasper.CylinderLink.IsStack` exactly when the third is the stacking of the first two in
the sense of `Clasper.StringLink.IsStacking`. -/
theorem isStack_iff {γ γ' δ : StringLink I x} :
    CylinderLink.IsStack (stringLinkEquiv γ) (stringLinkEquiv γ') (stringLinkEquiv δ) ↔
      StringLink.IsStacking γ γ' δ :=
  Iff.rfl

end Published2.Links.Clasper
