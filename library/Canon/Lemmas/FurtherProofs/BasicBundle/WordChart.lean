/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedBundle
import Canon.Lemmas.FurtherProofs.BasicBundle.WordFamily

/-!
# The atlas of words

The stack of bundles of a simply connected group on a curve is covered by smooth charts that are
open parts of affine spaces, over which the bundle is glued by a word.

## Main results

* `ClassicalLanglands.BunG.exists_smooth_atlas`
* `ClassicalLanglands.BunG.exists_isSchematicAt_smooth_of_isVersalAt`
* `HopfAlgebra.CellDatum.exists_wordCharts`
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

set_option backward.isDefEq.respectTransparency.types false in
/-- A stack smooth of some dimension has a smooth atlas that is a smooth scheme. -/
theorem CategoryTheory.Functor.IsSmoothOfDimension.exists_smooth_atlas {B : Scheme.{u}} {𝒳 : Type w}
    [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} {d : ℤ} (h : p.IsSmoothOfDimension d) :
    ∃ a, p.IsSchematicAt (@Smooth ⊓ @Surjective) a ∧ Smooth (p.obj a).hom := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, ?_⟩
  choose a' j r n hj hu _ hn _ using h
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{u})
    (fun u ↦ (p.map (j u)).left.opensRange) (top_unique fun u _ ↦ TopologicalSpace.Opens.mem_iSup.2
      ⟨u, hu u⟩) fun u ↦ ?_
  have : Smooth ((p.map (j u)).left ≫ (p.obj a).hom) := by
    rw [Over.w]
    exact (hn u).smooth
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
  infer_instance

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

include C in
/-- The stack of bundles of a connected reductive group on a curve has a schematic diagonal and a
smooth atlas that is a smooth scheme. -/
theorem exists_smooth_atlas (hG : HopfAlgebra.IsReductive k H) :
    (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).HasSchematicDiagonal ⊤ ∧
      ∃ a : Bun X ((Spec (.of H)).asOver (Spec (.of k))),
        Bun.toBase.IsSchematicAt (@Smooth ⊓ @Surjective) a ∧ Smooth (Bun.toBase.obj a).hom := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  obtain ⟨N, c, σ, hc, hσ, htop⟩ :=
    HopfAlgebra.exists_isSelfPairing_adjoin_eq_top M.isComatrix M.adjoin_eq_top
  obtain ⟨-, -, hΔ, h⟩ := isAlgebraicStack_of_universalFrames (X := X) (C := C) hc M.isIntegral
    (fun m a ↦ nonempty_universalFrames hσ hc M.isIntegral htop m a) fun {_ _} F i [_] [_] ↦
      F.finrank_derivation_eq i hc hG
  refine ⟨fun a b h ↦ ?_, h.exists_smooth_atlas⟩
  obtain ⟨z, φ, ψ, h₁, -, h₂⟩ := hΔ a b h
  exact ⟨z, φ, ψ, h₁, trivial, h₂⟩

/-- **A versal family is a smooth chart near the point.** -/
theorem exists_isSchematicAt_smooth_of_isVersalAt (hG : HopfAlgebra.IsReductive k H) {R : Type u}
    [CommRing R] [Algebra k R] [Algebra.Smooth k R] {G : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    {z : R →ₐ[k] k} (h : (TwoChartTorsor.glue C.toTwoChartCurve G).IsVersalAt z) :
    ∃ f : R, z f ≠ 0 ∧
      (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt @Smooth
        (gluedBundle C (paramMap H _ (IsScalarTower.toAlgHom k R (Localization.Away f)) G)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨hΔ, a, ha, ha'⟩ := exists_smooth_atlas C hG
  let x := gluedBundle C G
  have hx : Smooth (Bun.toBase.obj x).hom := (HasRingHomProperty.Spec_iff (P := @Smooth.{u})
    (φ := CommRingCat.ofHom (algebraMap k R))).2 (RingHom.smooth_algebraMap.2 inferInstance)
  obtain ⟨U, hU, hUs⟩ := exists_opens_isSchematicAt_smooth hΔ ha x
  have hz : Spec.map (CommRingCat.ofHom z.toRingHom) ≫ (Bun.toBase.obj x).hom = 𝟙 _ := by
    show Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show z.toRingHom.comp (algebraMap k R) = RingHom.id k from RingHom.ext z.commutes]
    exact Spec.map_id _
  let u : pointBase k ⟶ Bun.toBase.obj x := Over.homMk (Spec.map (CommRingCat.ofHom z.toRingHom)) hz
  have hu := (hU u).2 (liftsDeformations_gluedBundle h u rfl) (IsLocalRing.closedPoint k)
  obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hu U.2
  obtain ⟨m, hm⟩ := (exists_gluedBundle_hom_iff (C := C)
    (IsScalarTower.toAlgHom k R (Localization.Away f)) G _).2
      ⟨1, 1, by rw [map_one, map_one, mul_one, one_mul]⟩
  have hm' : (Bun.toBase.map m).left =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) :=
    congrArg (fun g ↦ g.left) hm
  refine ⟨f, fun h0 ↦ hf ?_, hUs _ m ?_ ?_⟩
  · show z f ∈ (IsLocalRing.closedPoint k).asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  · have ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) :=
      inferInstance
    rw [hm']
    exact ho
  · rw [hm']
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le.trans hfU

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

open ClassicalLanglands ClassicalLanglands.BunG

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  {D : CellDatum ℂ H ι X Y} {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {C : TwoChartCover Z.hom}

/-- A rational point at which a function does not vanish is a point of the localisation. -/
theorem exists_comp_toAlgHom_eq {k R : Type*} [Field k] [CommRing R] [Algebra k R] {z : R →ₐ[k] k}
    {f : R} (hf : z f ≠ 0) : ∃ z' : Localization.Away f →ₐ[k] k,
      z'.comp (IsScalarTower.toAlgHom k R (Localization.Away f)) = z := by
  have hu : ∀ y : Submonoid.powers f, IsUnit (z y) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow z f n).symm ▸ (isUnit_iff_ne_zero.2 hf).pow n
  exact ⟨IsLocalization.liftAlgHom hu, AlgHom.ext fun p ↦ IsLocalization.lift_eq _ p⟩

/-- Every word lies in a chart of words. -/
theorem exists_wordChart (hH : IsReductive ℂ (A := H))
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    (w₀ : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)) :
    ∃ (U : D.WordChart C) (z : U.R →ₐ[ℂ] ℂ), paramMap H _ z (D.word U.w) = D.word w₀ := by
  have : Algebra.Smooth ℂ H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨r, W, hW, hv⟩ := D.exists_isVersalAt_word hD hμ w₀
  have : Algebra.Smooth ℂ (MvPolynomial (Fin r) ℂ) := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, hf, hs⟩ := exists_isSchematicAt_smooth_of_isVersalAt C hH
    (hv _ (TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, TwoChartTorsor.isTransition_glue _⟩))
  let R := Localization.Away f
  have : Algebra.Smooth (MvPolynomial (Fin r) ℂ) R := .of_isLocalization_Away f
  let j := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin r) ℂ) R
  let w := W.map (Prod.map id (Algebra.TensorProduct.map j (AlgHom.id ℂ C.toTwoChartCurve.A)))
  have hw : paramMap H _ j (D.word W) = D.word w := D.map_word _ W
  obtain ⟨z, hz⟩ := exists_comp_toAlgHom_eq hf
  let B : D.WordBundle C :=
    { R := R
      w := w
      T := .glue _ (D.word w)
      isGluedBy := TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, TwoChartTorsor.isTransition_glue _⟩
      M := gluedModel C (D.word w) }
  have hB : (Bun.toBase : Bun Z _ ⥤ _).IsSchematicAt @Smooth (gluedBundle C (D.word w)) := by
    rwa [← hw]
  refine ⟨⟨B, .comp ℂ (MvPolynomial (Fin r) ℂ) R, hB⟩, z, ?_⟩
  show paramMap H _ z (D.word w) = _
  rw [← hw, paramMap_paramMap, hz, hW]

/-- **The atlas of words.** -/
theorem exists_wordCharts (hH : IsReductive ℂ (A := H))
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.toTwoChartCurve.Disc) :
    ∃ (I : Type) (U : I → D.WordChart C), ∀ (t : Bun Z _) (s : t.base.left),
      ∃ (i : I) (z : Bun Z _) (_ : z ⟶ (U i).M.obj) (g : z ⟶ t), s ∈ Set.range g.base.left := by
  choose U z hz using fun w ↦ exists_wordChart (C := C) hH hD w
  obtain ⟨-, a, ha, ha'⟩ := exists_smooth_atlas C hH
  have : LocallyOfFiniteType (Bun.toBase.obj a).hom := inferInstance
  refine ⟨_, U, exists_span_of_points ha (fun w ↦ (U w).isSchematicAt) fun P₀ hP₀ ↦ ?_⟩
  let ν : (Spec (.of ℂ)).asOver (Spec (.of ℂ)) ⟶ pointBase ℂ := Over.homMk _ (Category.comp_id _)
  have hν : IsIso ν := by
    have : IsIso ((Over.forget _).map ν) := by
      rw [Over.forget_map, left_eq_id_of_pointBase ν]
      exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℂ))))
    exact isIso_of_reflects_iso ν (Over.forget _)
  let j : (Spec (.of ℂ)).asOver (Spec (.of ℂ)) ⟶ P₀.base := ν ≫ eqToHom hP₀.symm
  have hj : IsIso j := inferInstanceAs (IsIso (ν ≫ eqToHom hP₀.symm))
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C P₀ j
  have : IsIso (Bun.toBase.map u) := by
    rwa [show Bun.toBase.map u = j from hu]
  have : IsIso u := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) u
  obtain ⟨w, hw⟩ := D.exists_isGluedBy_word E hD T
  obtain ⟨φ⟩ := ((U w).isGluedBy.nonempty_hom_iff hw).2 ⟨1, 1, by
    rw [hz, map_one, map_one, mul_one, one_mul]⟩
  exact ⟨w, ⟨inv u ≫ (U w).M.map M φ⟩⟩

end HopfAlgebra.CellDatum
