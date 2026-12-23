/-
Modular functors whose spaces, morphisms, disjoint unions and glueings are those of the covariantly
constant vacua.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor
import Canon.Lemmas.FurtherProofs.LevelVacua.SectionSpace
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# Identifications with the vacua modular functor

The modular functor of conformal field theory gives to a labelled marked surface the covariantly
constant sections of the twisted vacua, carries them along a morphism by the diffeomorphism and
by the change of the preferred frame with the integer, takes disjoint unions to tensor products
of forms and glueings to sewing.

## Main definitions

* `LevelVacua.IsVacuaIdentification`: identifications of the spaces of a modular
  functor with the flat sections, compatible with morphisms, disjoint unions and sewing.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT FarTopology.ConformalBlocks

namespace LevelVacua

variable {D : LevelData}

/-- The value of a section at the pointed curve `c` on the tensor `u`. -/
def sectionValue (X : MarkedSurface.Labeled D.Label) {m : ℕ} (c : PointedCurve X.toMarkedSurface m)
    (u : StateSpace D X.label m) : sectionSpace X →ₗ[ℂ] ℂ :=
  LinearMap.applyₗ u ∘ₗ LinearMap.proj c ∘ₗ LinearMap.proj m ∘ₗ (sectionSpace X).subtype

/-- `z` is the scalar of the morphism `f = (f, s)` from `(Σ₁, L₁)` to `(Σ₂, L₂)` at the complex
atlas of `Σ₂`: the change of frame from `f_* L₁` to `L₂` with the anomaly of `s`, that is
`frameFactor` of the exponent comparing these subgroups and of `s`. -/
def IsMorphismFactor {X Y : MarkedSurface.Labeled D.Label} (f : X ⟶ Y)
    [ChartedSpace ℂ Y.toMarkedSurface.surface.carrier] (z : ℂ) : Prop :=
  ∃ Λ, IsFrameExponent Y.toMarkedSurface.surface
      (MarkedSurface.Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian)
      Y.toMarkedSurface.lagrangian Λ ∧
    z = frameFactor D.centralCharge Λ f.toMorphism.weight

/-- The section `Ψ` is the image of the section `Φ` under the morphism `f = (f, s)` from
`(Σ₁, L₁)` to `(Σ₂, L₂)`: at the image of a curve under a diffeomorphism of the class it is the
push-forward of the value at the curve times the scalar of `f` there. -/
def IsSectionImage {X Y : MarkedSurface.Labeled D.Label} (f : X ⟶ Y) (Φ : sectionSpace X)
    (Ψ : sectionSpace Y) : Prop :=
  ∀ (φ : MarkedSurface.Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) (m : ℕ)
    (c : PointedCurve X.toMarkedSurface m) (c' : PointedCurve Y.toMarkedSurface m) (z : ℂ),
    PointedCurve.IsImage φ c c' →
    (letI := c'.complexStructure.chartedSpace
     IsMorphismFactor f z) →
    IsPushforward D φ X.label Y.label (f.preservesLabels φ hφ) (z • Φ.1 m c) (Ψ.1 m c')

/-- The section `Ψ` on the disjoint union of `X` and `Y` is given by the tensor `t` of sections
of the two: at a curve made of two curves, on a tensor made of two tensors, its value is the
product of the values of the factors. -/
def IsSectionProduct {X Y : MarkedSurface.Labeled D.Label} (t : sectionSpace X ⊗[ℂ] sectionSpace Y)
    (Ψ : sectionSpace (X.sum Y)) : Prop :=
  ∀ (m₁ m₂ : ℕ) (c₁ : PointedCurve X.toMarkedSurface m₁) (c₂ : PointedCurve Y.toMarkedSurface m₂)
    (c : PointedCurve (X.sum Y).toMarkedSurface (m₁ + m₂)), PointedCurve.IsUnion c₁ c₂ c →
    ∀ (u₁ : ∀ i, D.module (pointWeight D X.label i))
      (u₂ : ∀ i, D.module (pointWeight D Y.label i))
      (u : ∀ i, D.module (pointWeight D (X.sum Y).label i)),
      (∀ p, u (Sum.inl (MarkedSurface.sumInl _ _ p)) = u₁ (Sum.inl p)) →
      (∀ p, u (Sum.inl (MarkedSurface.sumInr _ _ p)) = u₂ (Sum.inl p)) →
      (∀ k, u (Sum.inr (Fin.castAdd m₂ k)) = u₁ (Sum.inr k)) →
      (∀ k, u (Sum.inr (Fin.natAdd m₁ k)) = u₂ (Sum.inr k)) →
        sectionValue (X.sum Y) c (PiTensorProduct.tprod ℂ u) Ψ =
          LinearMap.mul' ℂ ℂ
            (TensorProduct.map (sectionValue X c₁ (PiTensorProduct.tprod ℂ u₁))
              (sectionValue Y c₂ (PiTensorProduct.tprod ℂ u₂)) t)

/-- **The identifications by which a modular functor is the one of the vacua**, on its spaces,
morphisms, disjoint unions and glueings: the data by which the vacua modular functor is
constructed.  Each space is identified with the
covariantly constant sections of the vacua twisted by the power `c / 2` of the abelian vacua,
read in the frame fixed by the Lagrangian subgroup.
A morphism `(f, s)` from `(Σ₁, L₁)` to `(Σ₂, L₂)` takes a section to the one which at the image
of a curve under a diffeomorphism `φ` of `f` is the push-forward of its value at the curve times
the power `c / 2` of the change of frame from `f_* L₁` to `L₂`, with the anomaly of `s`; this
scalar is the only one at each curve, whatever bases and loops are taken.  On a disjoint union the
value of a section at a curve made of two curves is the product of the values of the two factors.
The glueing isomorphisms are sewing. -/
def IsVacuaIdentification (V : BordismB.ModularFunctor D.Label) (e : SectionIdentification V) :
    Prop :=
  (∀ (X Y : MarkedSurface.Labeled D.Label) (f : X ⟶ Y) (x : V.obj X),
    IsSectionImage f (e X x) (e Y (V.map f x))) ∧
  (∀ (X Y : MarkedSurface.Labeled D.Label) (x : V.obj (X.sum Y)),
    IsSectionProduct (TensorProduct.map (e X).toLinearMap (e Y).toLinearMap (V.unionIso X Y x))
      (e (X.sum Y) x)) ∧
  IsSewing V e

end LevelVacua

end
