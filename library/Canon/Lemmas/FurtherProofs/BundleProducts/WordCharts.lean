/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.WordChart
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Charts of words and the trivial bundle

A word in the root elements of a simply connected group, with coefficients that are functions on a
chart and on the overlap of two affine charts of a curve, is the value of a word whose coefficients
depend linearly on the coordinates of an affine space.  At the origin this word is trivial.  So the
charts of words map to bundles over affine spaces that contain the trivial bundle.

## Main results

* `ClassicalLanglands.BunG.isGluedBy_one`: the trivial bundle is glued by the unit.
* `HopfAlgebra.CellDatum.exists_linear_word`: words as values of linear families of words.
* `HopfAlgebra.CellDatum.isCoveredByAffineSpaces`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra TensorProduct WithConv StatementNotions BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

open scoped MonObj in
/-- The regular coaction gives the multiplication of the group. -/
theorem lift_specAct_regular {T : Over (Spec (CommRingCat.of k))}
    (x g : T ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    lift x g ≫ SchemeTorsor.specAct (isAlgebraCoaction_regular k H) = x * g := by
  let l : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeLeft
  let r : WithConv (H →ₐ[k] H ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  have h : (isAlgebraCoaction_regular k H).algHom = (l * r).ofConv := AlgHom.ext fun a ↦ by
    rw [RightComodule.IsAlgebraCoaction.algHom_eq_act, AlgHom.convMul_apply]
    rfl
  rw [SchemeTorsor.specAct, h, algHomEquivSpec_mul, MonObj.comp_mul, MonObj.comp_mul]
  simp [l, r]

variable [Algebra.FinitePresentation k H]

/-- A scheme over a field has only one map to the point. -/
theorem hom_point_ext {Y : Over (Spec (CommRingCat.of k))}
    (a b : Y ⟶ (Spec (.of k)).asOver (Spec (.of k))) : a = b := by
  have h (a : Y ⟶ (Spec (.of k)).asOver (Spec (.of k))) : a.left = Y.hom :=
    (Category.comp_id _).symm.trans ((congrArg (a.left ≫ ·) (asOver_self_hom k).symm).trans
      (Over.w a))
  exact Over.OverMorphism.ext ((h a).trans (h b).symm)

variable (H) in
/-- A trivial torsor is a base change of the group as a torsor over the ground field. -/
theorem isBaseChange_trivial_unit {Y : Over (Spec (CommRingCat.of k))}
    (f : Y ⟶ (Spec (.of k)).asOver (Spec (.of k))) :
    IsBaseChange (SchemeTorsor.trivial ((Spec (.of H)).asOver (Spec (.of k))) Y)
      (AffineTorsor.unit k H).torsor f (snd _ _) :=
  .of_equivariant (hom_point_ext _ _) ((lift_snd _ _).trans (lift_specAct_regular _ _).symm)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {R : Type u} [CommRing R] [Algebra k R]

/-- **The trivial bundle is glued by the unit.** -/
theorem isGluedBy_one {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    (u : M.obj ⟶ Bun.trivialPoint X ((Spec (.of H)).asOver (Spec (.of k)))) : T.IsGluedBy 1 := by
  have hu : IsBaseChange M.E _ _ u.map.hom := ⟨u.map.isPullback, u.map.act_hom⟩
  have h := hu.comp (isBaseChange_trivial_unit H (Over.homMk (X ⊗ 𝟙_ _).hom
    ((congrArg (_ ≫ ·) (asOver_self_hom k)).trans (Category.comp_id _))))
  have h₀ := M.isRealisation.isBaseChange₀.comp h
  have h₁ := M.isRealisation.isBaseChange₁.comp h
  rw [hom_point_ext (_ ≫ _) (algHomEquivSpec (Algebra.ofId k _))] at h₀ h₁
  obtain ⟨τ₀, h₀⟩ := AffineTorsor.exists_hom_of_isBaseChange h₀
  obtain ⟨τ₁, h₁⟩ := AffineTorsor.exists_hom_of_isBaseChange h₁
  refine ⟨τ₀, τ₁, (AffineTorsor.translateLeft_one _).trans (AffineTorsor.Hom.specMap_injective ?_)⟩
  refine (algHomEquivSpec_comp _ _).trans (Eq.trans ?_ (algHomEquivSpec_comp _ _).symm)
  show T.ι₁.specMap ≫ τ₁.specMap = T.ι₀.specMap ≫ τ₀.specMap
  rw [h₀, h₁, reassoc_of% M.isRealisation.comm]

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

open ClassicalLanglands Bun BunG

/-- **Words are values of linear families of words**, which are trivial at the origin. -/
theorem exists_linear_word {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R A : Type u} [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] (w : List (ι × R ⊗[k] A)) :
    ∃ (n : ℕ) (W : List (ι × MvPolynomial (Fin n) k ⊗[k] A)) (f : MvPolynomial (Fin n) k →ₐ[k] R),
      paramMap H A f (D.word W) = D.word w ∧
        paramMap H A (MvPolynomial.aeval (0 : Fin n → k)) (D.word W) = 1 := by
  obtain ⟨V, hV, hs⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    {s | s ∈ w.map Prod.snd} (List.finite_toSet _)
  obtain ⟨v, rfl⟩ : w ∈ Set.range (List.map (Prod.map id (V.subtype.rTensor A))) := by
    rw [Set.range_list_map]
    exact fun p hp ↦ ⟨(p.1, (hs (List.mem_map_of_mem hp)).choose),
      Prod.ext rfl (hs (List.mem_map_of_mem hp)).choose_spec⟩
  let b := Module.finBasis k V
  let P := MvPolynomial (Fin (Module.finrank k V)) k
  let L : V →ₗ[k] P := b.constr k MvPolynomial.X
  let f : P →ₐ[k] R := MvPolynomial.aeval fun i ↦ (b i : R)
  have h {S : Type u} [CommRing S] [Algebra k S] (φ : P →ₐ[k] S) (s : V ⊗[k] A) :
      Algebra.TensorProduct.map φ (AlgHom.id k A) (L.rTensor A s) =
        (φ.toLinearMap ∘ₗ L).rTensor A s := by
    rw [LinearMap.rTensor_comp]
    rfl
  have h₁ : f.toLinearMap ∘ₗ L = V.subtype := b.ext fun i ↦ by simp [f, L, P]
  have h₂ : (MvPolynomial.aeval (0 : Fin (Module.finrank k V) → k)).toLinearMap ∘ₗ L = 0 :=
    b.ext fun i ↦ by simp [L, P]
  refine ⟨_, v.map (Prod.map id (L.rTensor A)), f, ?_, ?_⟩
  · rw [paramMap, map_word, List.map_map]
    refine congrArg D.word (List.map_congr_left fun p _ ↦ Prod.ext rfl ?_)
    exact (h f p.2).trans (congrArg (fun g ↦ LinearMap.rTensor A g p.2) h₁)
  · rw [paramMap, map_word, List.map_map]
    refine List.prod_eq_one fun y hy ↦ ?_
    simp only [List.map_map, List.mem_map] at hy
    obtain ⟨p, -, rfl⟩ := hy
    have hp := (h (MvPolynomial.aeval 0) p.2).trans
      (congrArg (fun g ↦ LinearMap.rTensor A g p.2) h₂)
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply] at hp
    exact (congrArg (D.x p.1) hp).trans (D.isRootHom p.1).rootPoint_zero

/-- **The stack of bundles of a simply connected group is covered by affine spaces** through the
trivial bundle. -/
theorem isCoveredByAffineSpaces {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] {D : CellDatum ℂ H ι X Y}
    {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
    {C : TwoChartCover Z.hom} (hH : IsReductive ℂ (A := H))
    [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.toTwoChartCurve.Disc) :
    IsCoveredByAffineSpaces (toBase : Bun Z _ ⥤ _)
      (trivialPoint Z ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of ℂ)))) := by
  have : Algebra.FinitePresentation ℂ H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨I, U, hU⟩ := exists_wordCharts (C := C) hH hD E
  refine ⟨isIso_hom_trivialPoint _ _, I, fun i ↦ (U i).M.obj,
    ⟨fun i ↦ (U i).isSchematicAt, fun i ↦ ?_, hU⟩, fun i ↦ ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
      (algebraMap ℂ (U i).R))).2 (RingHom.smooth_algebraMap.2 inferInstance)
  obtain ⟨n, W, f, hf, hW⟩ := D.exists_linear_word (U i).w
  have hz : (TwoChartTorsor.glue C.toTwoChartCurve (D.word W)).IsGluedBy (D.word W) :=
    TwoChartTorsor.isGluedBy_iff.2 ⟨_, _, TwoChartTorsor.isTransition_glue _⟩
  obtain ⟨φ⟩ := (hz.nonempty_hom_iff (U i).isGluedBy).2 ⟨1, 1, by
    rw [hf, map_one, map_one, mul_one, one_mul]⟩
  refine ⟨n, gluedBundle C (D.word W), Iso.refl _, (gluedModel C _).map (U i).M φ, ?_⟩
  let o := trivialPoint Z ((Spec (.of H)).asOver (Spec (.of ℂ)))
  let j : (Spec (.of ℂ)).asOver (Spec (.of ℂ)) ⟶ o.base := toUnit _
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C o j
  have : IsIso (toBase.map u) := by
    have : IsIso ((Over.forget _).map j) := by
      rw [Over.forget_map, left_eq_id_of_pointBase]
      exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℂ))))
    rw [show toBase.map u = j from hu]
    exact isIso_of_reflects_iso j (Over.forget _)
  have : IsIso u := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := toBase) u
  obtain ⟨ψ⟩ := (hz.nonempty_hom_iff (isGluedBy_one M u)).2 ⟨1, 1, by
    rw [hW, map_one, map_one, mul_one, one_mul]⟩
  exact ⟨inv u ≫ (gluedModel C _).map M ψ⟩

end HopfAlgebra.CellDatum

end
