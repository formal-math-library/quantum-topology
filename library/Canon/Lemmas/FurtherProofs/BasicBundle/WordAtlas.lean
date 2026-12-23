/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Atlas
import Canon.Lemmas.FurtherProofs.BasicBundle.AtlasVacua
import Canon.Lemmas.FurtherProofs.BasicBundle.ChartValue
import Canon.Lemmas.FurtherProofs.BasicBundle.WordChart

/-!
# An atlas of words with the values of vacua

The disjoint union of the charts of words is a smooth atlas of the stack of bundles, and the values
of vacua at the words of the charts are regular functions on it.

## Main results

* `HopfAlgebra.CellDatum.exists_wordAtlas`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom] {C : TwoChartCover Z.hom}
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- **An atlas of words**, with the values of the words of its charts: regular functions at
vacua. -/
theorem exists_wordAtlas (hH : IsReductive ℂ (A := H)) [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.toTwoChartCurve.Disc)
    (hfac : ∀ w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A),
      C.toTwoChartCurve.GluesSame (D.word w) (D.word w') →
      ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E,
        N.value E χ w = c ^ ℓ * N.value E χ w') :
    ∃ (a : Bun Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))) (I : Type)
      (W : I → D.WordBundle C) (m : ∀ i, (W i).M.obj ⟶ a)
      (v : ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), Module.Dual ℂ N.V → Γ(a.base.left, ⊤)),
      Functor.IsSchematicAt Bun.toBase (@Smooth ⊓ @Surjective) a ∧ Smooth a.base.hom ∧
      Nonempty a.base.left ∧ Functor.IsDisjointCover (fun i => (m i).base.left) ∧
      IsWordValue E a v ∧
      (∀ i (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ) χ,
        (m i).base.left.appTop (v ℓ N χ) = (W i).function E N χ) ∧
      ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ χ ∈ N.vacua E, χ ≠ 0 →
        Scheme.IsRegularFunction (v ℓ N χ) := by
  have : Algebra.Smooth ℂ H := hH.1
  obtain ⟨I, U, hU⟩ := exists_wordCharts hH hD E
  obtain ⟨a, m, hm, ha⟩ :=
    Functor.exists_smoothAtlas isStackInGroupoids_spec hU fun i => (U i).isSchematicAt
  obtain ⟨v, hv, hvW⟩ := exists_isWordValue (E := E) (hκ := hκ) (hκs := hκs)
    (fun i => (U i).toWordBundle) m hm
  refine ⟨a, I, fun i => (U i).toWordBundle, m, v, ha, ?_, ?_, hm, hv, hvW, fun ℓ N χ hχ hχ0 =>
    Scheme.isRegularFunction_of_exists fun s => ?_⟩
  · have : IsZariskiLocalAtSource @Smooth :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
      (Scheme.Cover.mkOfCovers I _ (fun i => (m i).base.left) hm.exists_mem hm.isOpenImmersion)]
    intro i
    change Smooth ((m i).base.left ≫ a.base.hom)
    rw [Over.w (m i).base]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth.{0})
      (φ := CommRingCat.ofHom (algebraMap ℂ (U i).R))).2 (RingHom.smooth_algebraMap.2 (U i).smooth)
  · obtain ⟨i, z, f, g, x, -⟩ := hU (wordBundle D C ℂ []).M.obj
      (show Spec (CommRingCat.of ℂ) from IsLocalRing.closedPoint ℂ)
    exact ⟨(m i).base.left (f.base.left x)⟩
  · obtain ⟨i, hi⟩ := hm.exists_mem s
    refine ⟨_, (m i).base.left, hm.isOpenImmersion i, hi, ?_⟩
    rw [hvW]
    refine (U i).isRegularFunction_iff.2 ((U i).value_mem_nonZeroDivisors_of_factor E hD N hχ0
      fun w w' h => ?_)
    obtain ⟨c, hc⟩ := hfac w w' h
    exact ⟨c, hc ℓ N χ hχ⟩

end HopfAlgebra.CellDatum
