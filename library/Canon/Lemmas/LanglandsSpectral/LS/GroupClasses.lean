import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIdentity
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionSections

/-!
# Classes of forms pushed from a reduction

A map of torsors along a map of groups over one base identifies the bundles of a representation
and of its restriction, and so the one-forms with values in them.  A map from a representation
`W` of the smaller group to the restriction of `V` then pushes the classes of forms of the
reduction on the overlap of two opens to those of the torsor.

## Main results

* `LanglandsSpectral.TorsorMapAlong.bijective_formsRestrict`.
* `LanglandsSpectral.TorsorMapAlong.exists_classesPush`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral.TorsorMapAlong

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- **The restriction of sections is bijective.** -/
theorem isIso_bundleRestrict {Y : Over (Spec (CommRingCat.of k))}
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    (w : TorsorMapAlong π P' P) (V : FDComod.{u, u} k H) : IsIso (w.bundleRestrict V) :=
  isIso_inducedHom (V := V) (V' := restrictRep π V) Y.hom P.proj.left P'.proj.left P.schemeAct
    P.schemeAct_proj P'.schemeAct P'.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H')
    (π : H →ₐ[k] H') w.changeFactor_comp (LinearEquiv.refl k V) _ Function.injective_id
    P.isTorsorAction P'.isTorsorAction

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (w : TorsorMapAlong π P' P)

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- The restriction of one-forms is an isomorphism. -/
theorem isIso_formsRestrict (V : FDComod.{u, u} k H) : IsIso (w.formsRestrict V) := by
  have := (w.pullback (firstFst X ▷ S)).isIso_bundleRestrict V
  have := w.isIso_bundleRestrict V
  unfold formsRestrict
  infer_instance

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- The restriction of one-forms is bijective on sections. -/
theorem bijective_formsRestrict {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (V : FDComod.{u, u} k H) (U : (X ⊗ S).left.Opens) :
    Function.Bijective
      (((scalars (X := X) sA).map (w.formsRestrict V)).hom.app (op U)).hom := by
  have := w.isIso_formsRestrict V
  exact ConcreteCategory.bijective_of_isIso
    (((sheafToPresheaf _ _).mapIso ((scalars (X := X) sA).mapIso
      (asIso (w.formsRestrict V)))).app (op U)).hom

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- The restriction of one-forms carries the relations of two opens onto relations. -/
theorem chartRelations_le_map {V : FDComod.{u, u} k H} {c' : P'.ConnectionAlongFst}
    {c : P.ConnectionAlongFst} (hc : w.IsCompatible c' c) {A : CommRingCat.{u}}
    (sA : S.left ⟶ Spec A) (U₀ U₁ : (X ⊗ S).left.Opens) :
    c'.chartRelations sA (restrictRep π V) U₀ U₁ ≤ (c.chartRelations sA V U₀ U₁).map
        (((scalars (X := X) sA).map (w.formsRestrict V)).hom.app (op (U₀ ⊓ U₁))).hom := by
  rw [chartRelations, chartRelations, Submodule.map_sup, Submodule.map_sup]
  refine sup_le_sup (sup_le_sup ?_ ?_) ?_
  all_goals rintro _ ⟨x, rfl⟩
  · obtain ⟨y, rfl⟩ := (w.bijective_formsRestrict sA V U₀).2 x
    exact ⟨_, ⟨y, rfl⟩, ConcreteCategory.congr_hom (((scalars (X := X) sA).map
      (w.formsRestrict V)).hom.naturality (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op) y⟩
  · obtain ⟨y, rfl⟩ := (w.bijective_formsRestrict sA V U₁).2 x
    exact ⟨_, ⟨y, rfl⟩, ConcreteCategory.congr_hom (((scalars (X := X) sA).map
      (w.formsRestrict V)).hom.naturality (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op) y⟩
  · have := w.isIso_bundleRestrict V
    obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (((sheafToPresheaf _ _).mapIso
      ((scalars (X := X) sA).mapIso (asIso (w.bundleRestrict V)))).app
        (op (U₀ ⊓ U₁))).hom).2 x
    exact ⟨_, ⟨y, rfl⟩, w.formsRestrict_derivative hc sA V (U₀ ⊓ U₁) y⟩

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **Maps of representations push classes of forms of a reduction** to classes of forms. -/
theorem exists_classesPush {V : FDComod.{u, u} k H} {W : FDComod.{u, u} k H'}
    {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst} (hc : w.IsCompatible c' c)
    (φ : W ⟶ restrictRep π V) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
    (U₀ U₁ : (X ⊗ S).left.Opens) :
    ∃ j : (((scalars (X := X) sA).obj (formsModule P' W)).obj.obj (op (U₀ ⊓ U₁)) ⧸
          c'.chartRelations sA W U₀ U₁) →ₗ[A]
        (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
          c.chartRelations sA V U₀ U₁),
      ∀ m', ∃ m, (((scalars (X := X) sA).map (w.formsRestrict V)).hom.app (op (U₀ ⊓ U₁))).hom m =
          (((scalars (X := X) sA).map (formsMap P' φ)).hom.app (op (U₀ ⊓ U₁))).hom m' ∧
        j (Submodule.Quotient.mk m') = Submodule.Quotient.mk m := by
  let e := LinearEquiv.ofBijective _ (w.bijective_formsRestrict sA V (U₀ ⊓ U₁))
  let g := e.symm.toLinearMap ∘ₗ
    (((scalars (X := X) sA).map (formsMap P' φ)).hom.app (op (U₀ ⊓ U₁))).hom
  have hg : c'.chartRelations sA W U₀ U₁ ≤ (c.chartRelations sA V U₀ U₁).comap g := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := w.chartRelations_le_map hc sA U₀ U₁
      (AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.map_chartRelations_le c' sA φ U₀ U₁
        (Submodule.mem_map_of_mem hx))
    show g x ∈ c.chartRelations sA V U₀ U₁
    rwa [show g x = y from e.symm_apply_eq.2 hxy.symm]
  exact ⟨Submodule.mapQ _ _ g hg, fun m' => ⟨g m', e.apply_symm_apply _, rfl⟩⟩

end LanglandsSpectral.TorsorMapAlong

namespace LanglandsSpectral

open ClassicalLanglands.Picard (TwoChartCover)

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **Classes of forms of a reduction of a local system are pushed** to those of the local
system. -/
theorem exists_overlapClassesPush (C : TwoChartCover X.hom)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
    (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor)
    (hc : w.IsCompatible c' A.connection) {V : FDComod.{u, u} k H} {W : FDComod.{u, u} k H'}
    (φ : W ⟶ restrictRep π V) :
    ∃ j : (overlapForms C W (reductionPoint A c') ⧸
          overlapRelations C W (reductionPoint A c')) →ₗ[A.toBunPoint.algebra]
        (overlapForms C V A ⧸ overlapRelations C V A),
      ∀ x' : overlapForms C W (reductionPoint A c'), ∃ x : overlapForms C V A,
        (((scalars (X := X) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).map
            (w.formsRestrict V)).hom.app
          (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom x =
          (((scalars (X := X) (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).map
            (formsMap Q φ)).hom.app
            (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom x' ∧
        j (Submodule.Quotient.mk x') = Submodule.Quotient.mk x :=
  w.exists_classesPush hc φ (A := CommRingCat.of A.toBunPoint.algebra)
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (𝟙 _)
    (chartPreimage A C.U₀) (chartPreimage A C.U₁)

end LanglandsSpectral

end
