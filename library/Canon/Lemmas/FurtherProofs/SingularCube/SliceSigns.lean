/-
Signs of all limits for the slices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.LimitSigns
import Canon.Lemmas.FurtherProofs.SingularCube.VertexSlice

/-!
# Signs of all limits at the vertices

The singular connections of a vertex of a cube of resolutions live on a bundle which is isomorphic
to that of a slice.  Signs of all limits which give the orientations of these connections correspond
to signs which give those of the slice.

## Main definitions

* `FurtherProofs.SingularCube.VertexSlice.AreSigns`: signs of both kinds which correspond.
* `FurtherProofs.SingularCube.VertexSlice.HasFramedChains`: the chain group of a vertex, with the
  signs of the framed critical points.
* `FurtherProofs.SingularCube.VertexSlice.IsSignedBy`: the chain group of a vertex, with the signs
  of all limits.

## Main result

* `FurtherProofs.SingularCube.VertexSlice.exists_isSignedBy`: **these signs**, for the complex
  structure of the official vector field.
-/

open MeasureTheory Set SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube.VertexSlice

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o} {K : FloerSlice}
  {s : P.Crossing → Fin 2} (S : VertexSlice X K s)

/-- **The signs of all limits** of the singular connections, `D`, and of the slice, `D'`,
correspond.  They give the orientations, and the complex structure is that of the official vector
field. -/
structure AreSigns (D : S.datum.NormalSigns) (D' : K.datum.NormalSigns) : Prop where
  gives : D.Gives (fun c => K.degree (S.classes c)) S.signs
  hasNormalSigns : K.HasNormalSigns D'
  carriesNormalSigns : S.isTurn.CarriesNormalSigns (N := S.datum) (P := K.datum.term)
    S.isCarriedFrom.function_eq D D'
  unitForm_eq (x) : S.point x ∈ (X.ball s).arcLink.complement → D.unitForm.toFun x =
    -readField (X.aux s).metric S.matrix S.point (unitField (X.aux s).metric (X.field s).toFun) x

/-- **The chain group of the vertex** is that of the slice, along `e`: an oriented critical point
is its class `cls` with a sign.  The framings of the critical points have the signs `σ`, which
belong to the signs `D` of all limits, and those of the base point have the signs `σ₀`. -/
structure HasFramedChains (e : FloerChain (X.aux s) (X.field s) ≃+ K.Chain)
    (D : S.datum.NormalSigns) (cls : Form → K.Generator) (σ₀ : Border PairPath PairPath → ℤ)
    (σ : Form → Border PairPath PairPath → ℤ) : Prop where
  isCarriedComplexOf : K.IsCarriedComplexOf S.isTurn S.term S.signs (X.ball s).arcLink.complement
    (X.aux s).metric S.matrix (X.model s) S.point (X.aux s).perturbation
    (unitField (X.aux s).metric (X.field s).toFun) (X.aux s).basepoint cls σ₀ σ
  isFramedBy : IsFramedBy S.datum (X.ball s).arcLink.complement (X.aux s).metric S.matrix
    (X.model s) S.point (X.aux s).perturbation (unitField (X.aux s).metric (X.field s).toFun) D σ
  apply_single (p : Generator _ _ _ _ _ _) : e (QuotientAddGroup.mk (Finsupp.single p 1)) =
    Finsupp.single (cls p.1.1) (p.sign σ₀ fun β b =>
      (-InstantonKnot.lineSign) ^ (K.degree (cls β)).val * σ β b)

/-- The chain group of the vertex is that of the slice, along `e`, and the signs `D'` of all limits
give the orientations of the slice.  If there are critical points, then `D'` corresponds to signs
for the singular connections, to which the signs of the framings belong. -/
structure IsSignedBy (D' : K.datum.NormalSigns)
    (e : FloerChain (X.aux s) (X.field s) ≃+ K.Chain) : Prop where
  map_differential (x) : e (floerDifferential (X.aux s) (X.field s) x) = K.boundary (e x)
  hasNormalSigns : K.HasNormalSigns D'
  exists_areSigns : (criticalSet (X.ball s).arcLink.complement (X.aux s).metric (X.model s)
      (X.aux s).perturbation).Nonempty →
    ∃ D cls σ₀ σ, S.AreSigns D D' ∧ S.HasFramedChains e D cls σ₀ σ

/-- Signs of all limits for the slice, from those for the singular connections. -/
private theorem exists_normalSigns {D : S.datum.NormalSigns}
    (hD : D.Gives (fun c => K.degree (S.classes c)) S.signs) {v : K.datum.UnitForm}
    (hv : v.toFun =ᵐ[K.frame.volume] D.unitForm.toFun) :
    ∃ D' : K.datum.NormalSigns, D'.unitForm = v ∧ K.HasNormalSigns D' ∧
      S.isTurn.CarriesNormalSigns (N := S.datum) (P := K.datum.term) S.isCarriedFrom.function_eq
        D D' := by
  have hN : S.term.IsRegular := S.isTurn.isBundleMap.isRegular (fun A A' hA hA' hAA' =>
    (congrArg K.datum.term.function (funext hAA')).trans (S.isCarriedFrom.function_eq A' hA'))
      K.isRegular
  exact S.isTurn.exists_carriesNormalSigns (N := S.datum) (P := K.datum.term)
    S.isCarriedFrom.function_eq hN hD hv (fun _ => rfl) S.isCarriedFrom.carriesSigns

/-- **The chain group of a vertex and signs of all limits** for its framed critical points exist for
each one-form which is that of the official vector field. -/
theorem exists_isSignedBy {v : K.datum.UnitForm}
    (hv : ∀ x, S.point x ∈ (X.ball s).arcLink.complement → v.toFun x =
      -readField (X.aux s).metric S.matrix S.point (unitField (X.aux s).metric (X.field s).toFun)
        x) :
    ∃ D' e, D'.unitForm = v ∧ S.IsSignedBy D' e := by
  obtain ⟨e, he, h⟩ := S.exists_equiv
  by_cases h1 : (criticalSet (X.ball s).arcLink.complement (X.aux s).metric (X.model s)
    (X.aux s).perturbation).Nonempty
  · obtain ⟨cls, σ₀, σ, h2, h3⟩ := h h1
    obtain ⟨D, h4, h5⟩ := h2.exists_isFramedBy
    have h6 := ae_restrict_mem (μ := K.frame.volume)
      S.isCarriedFrom.isSphere.isOpen_preimage.measurableSet
    rw [S.isCarriedFrom.isSphere.restrict_volume] at h6
    obtain ⟨D', h7, h8, h9⟩ := S.exists_normalSigns h4 (v := v)
      (h6.mono fun x hx => (hv x hx).trans (h5.1 x hx).symm)
    exact ⟨D', e, h7, he, h8, fun _ => ⟨D, cls, σ₀, σ, ⟨h4, h8, h9, h5.1⟩, h2, h5, h3⟩⟩
  · have := S.compactSpace
    have h2 : IsEmpty {B // K.datum.term.IsCritical B} := ⟨fun B => h1 ⟨_,
      S.isCarriedFrom.isSphere.add_ofForm_mem_criticalSet S.isCarriedFrom.isTermOf
        (S.classes.symm ⟦B⟧).out.2⟩⟩
    obtain ⟨D', d, o', h3, h4, -⟩ := SliceDatum.exists_normalSigns K.isRegular v
    exact ⟨D', e, h3, he, ⟨fun B => h2.elim B, h4.isNormal.isNormalLine, h4.isNormal.orients,
      fun B => h2.elim B⟩, fun h => (h1 h).elim⟩

end FurtherProofs.SingularCube.VertexSlice
