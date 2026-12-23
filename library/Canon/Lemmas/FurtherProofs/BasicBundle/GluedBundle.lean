/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Lift
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedDeformation
import Canon.Lemmas.FurtherProofs.BasicBundle.SmoothChart

/-!
# Bundles glued by a point of the group

A point of the group over the overlap of two affine charts of a curve, with parameters in `R`, glues
a bundle over `Spec R`.

## Main definitions

* `ClassicalLanglands.BunG.gluedBundle`: the bundle glued by a point.

## Main results

* `ClassicalLanglands.BunG.exists_gluedBundle_hom_iff`: the maps of glued bundles.
* `ClassicalLanglands.BunG.liftsDeformations_gluedBundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- A model of the family glued by a point. -/
def gluedModel (g : Points k H (R ⊗[k] C.toTwoChartCurve.A)) :
    Model (TwoChartTorsor.glue C.toTwoChartCurve g) :=
  (nonempty_model _).some

/-- The bundle over `Spec R` glued by a point of the group over the overlap. -/
def gluedBundle (g : Points k H (R ⊗[k] C.toTwoChartCurve.A)) :
    Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
  (gluedModel C g).obj

variable {C}

/-- **The maps of glued bundles.** Over a map of parameters they are pairs of points on the charts
that carry one transition to the other. -/
theorem exists_gluedBundle_hom_iff (f : R →ₐ[k] R') (g : Points k H (R ⊗[k] C.toTwoChartCurve.A))
    (g' : Points k H (R' ⊗[k] C.toTwoChartCurve.A)) :
    (∃ m : gluedBundle C g' ⟶ gluedBundle C g, m.base = algHomEquivSpec f) ↔
      ∃ (u₀ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₀))
        (u₁ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₁)),
        paramMap H _ f g * pointsMap k H ((C.toTwoChartCurve.res₁ R').restrictScalars k) u₁ =
          pointsMap k H ((C.toTwoChartCurve.res₀ R').restrictScalars k) u₀ * g' := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨f', φ, rfl⟩ := (gluedModel C g).exists_map (gluedModel C g') m
    obtain rfl : f' = f := algHomEquivSpec.injective hm
    obtain ⟨u₀, u₁, -, -, e⟩ := (TwoChartTorsor.isTransition_glue g).exists_points
      (TwoChartTorsor.isTransition_glue g') φ
    exact ⟨u₀, u₁, e⟩
  · rintro ⟨u₀, u₁, e⟩
    obtain ⟨φ, -⟩ := (TwoChartTorsor.isTransition_glue g).exists_hom
      (TwoChartTorsor.isTransition_glue g') f u₀ u₁ e
    exact ⟨(gluedModel C g).map (gluedModel C g') φ, rfl⟩

omit [IsAlgClosed k] in
/-- Algebra maps from the dual numbers to the field are the projection. -/
theorem algHom_trivSqZeroExt_eq (f : TrivSqZeroExt k k →ₐ[k] k) : f = TrivSqZeroExt.fstHom k k k :=
  TrivSqZeroExt.algHom_ext fun m ↦ by
    have h : f (TrivSqZeroExt.inr m) * f (TrivSqZeroExt.inr m) = 0 := by
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    simpa using mul_self_eq_zero.1 h

variable {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {E₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))}

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- The restriction of an object over `Spec R` to a rational point is an object over `Spec k`. -/
theorem exists_isIso_comp_eq {P₀ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} {z : R →ₐ[k] k}
    (i₀ : Bun.ofAlgebra E₀ ⟶ Bun.ofAlgebra E) (hi₀ : i₀.base = algHomEquivSpec z)
    {u : pointBase k ⟶ Bun.toBase.obj (Bun.ofAlgebra E)}
    (hu : u.left = Spec.map (CommRingCat.ofHom z.toRingHom)) (i : P₀ ⟶ Bun.ofAlgebra E)
    (hi : Bun.toBase.IsHomLift u i) : ∃ e : Bun.ofAlgebra E₀ ⟶ P₀, IsIso e ∧ e ≫ i = i₀ := by
  have hP₀ : Bun.toBase.obj P₀ = pointBase k := IsHomLift.domain_eq Bun.toBase u i
  let ν : (Spec (.of k)).asOver (Spec (.of k)) ⟶ pointBase k := Over.homMk _ (Category.comp_id _)
  have hν : ν ≫ u = algHomEquivSpec z := Over.OverMorphism.ext
    ((congrArg (· ≫ _) (left_eq_id_of_pointBase ν)).trans ((Category.id_comp _).trans hu))
  have hν₀ : IsIso ν := by
    have : IsIso ((Over.forget _).map ν) := by
      rw [Over.forget_map, left_eq_id_of_pointBase ν]
      exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
    exact isIso_of_reflects_iso ν (Over.forget _)
  let ν' : Bun.toBase.obj (Bun.ofAlgebra E₀) ⟶ Bun.toBase.obj P₀ := ν ≫ eqToHom hP₀.symm
  have hν' : IsIso ν' := inferInstanceAs (IsIso (ν ≫ eqToHom hP₀.symm))
  obtain ⟨e, ⟨he, hei⟩, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := Bun.toBase) i i₀
    ν' (by
      rw [IsHomLift.fac' Bun.toBase u i, eqToHom_refl, Category.comp_id]
      refine Eq.trans ?_ (hν.trans hi₀.symm)
      refine (Category.assoc _ _ _).trans (congrArg (ν ≫ ·) ?_)
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  have : IsIso (Bun.toBase.map e) := by rwa [he]
  exact ⟨e, Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) e, hei⟩

/-- **A versal family lifts deformations.** -/
theorem liftsDeformations_gluedBundle {G : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    {z : R →ₐ[k] k} (hG : (TwoChartTorsor.glue C.toTwoChartCurve G).IsVersalAt z)
    (u : pointBase k ⟶ Bun.toBase.obj (gluedBundle C G))
    (hu : u.left = Spec.map (CommRingCat.ofHom z.toRingHom)) :
    LiftsDeformations Bun.toBase (gluedBundle C G) u := by
  intro P₀ P j i hj hi
  obtain ⟨S, E⟩ := P
  obtain rfl : S = squareZeroBase k k := IsHomLift.codomain_eq Bun.toBase (squareZeroPoint k k) j
  -- the restriction of the family to the point
  let M := gluedModel C G
  let M₀ := gluedModel C (paramMap H C.toTwoChartCurve.A z G)
  obtain ⟨φ, -⟩ := TwoChartTorsor.exists_glue_hom (C := C.toTwoChartCurve) (f := z) (g := G) rfl
  obtain ⟨e, he, hei⟩ := exists_isIso_comp_eq (M.map M₀ φ) rfl hu i hi
  -- a model of the deformation
  obtain ⟨T', M', v, hv⟩ := exists_model_hom C (⟨squareZeroBase k k, E⟩ : Bun X _)
    (R := TrivSqZeroExt k k) (𝟙 _)
  have : IsIso (Bun.toBase.map v) := by
    rw [show Bun.toBase.map v = 𝟙 (squareZeroBase k k) from hv]
    exact inferInstanceAs (IsIso (𝟙 (squareZeroBase k k)))
  have : IsIso v := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) v
  obtain ⟨f, ψ, hψ⟩ := M'.exists_map M₀ (e ≫ j ≫ inv v)
  obtain rfl := algHom_trivSqZeroExt_eq f
  obtain ⟨t, χ, h⟩ := hG _ φ _ ψ
  have key : e ≫ j ≫ inv v ≫ M.map M' χ = M.map M₀ φ := by
    rw [← Category.assoc j, ← Category.assoc, ← hψ, ← Model.map_comp]
    exact Model.map_congr M M₀ h
  exact ⟨inv v ≫ M.map M' χ, (cancel_epi e).1 (key.trans hei.symm)⟩

end ClassicalLanglands.BunG
