import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology

/-!
# De Rham cohomology at a field point on two charts of the curve

Let `U₀`, `U₁` be affine opens covering a curve `X` and `A` a bundle with connection on `X_K`
over a field `K`.  The de Rham cohomology of an associated bundle of `A` is the cohomology of
`E(W₀) × E(W₁) → E(W) × (Ω(W₀) × Ω(W₁)) → Ω(W)`, with `W₀`, `W₁`, `W` the preimages in `X_K` of
the opens and their intersection and `Ω` the one-forms with values in `E`.

## Main definitions

* `LanglandsSpectral.chartPreimage`: the preimage in `X_R` of an open of `X`.

## Main results

* `LanglandsSpectral.isAffineOpen_chartPreimage`
* `LanglandsSpectral.nonempty_deRhamCohomology_zero_equiv_charts`,
  `LanglandsSpectral.nonempty_deRhamCohomology_one_equiv_charts`,
  `LanglandsSpectral.nonempty_deRhamCohomology_two_equiv_charts`,
  `LanglandsSpectral.subsingleton_deRhamCohomology`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The preimage in `X_R` of an open of `X`, for a point over `R`. -/
abbrev chartPreimage [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (U : X.left.Opens) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left.Opens :=
  (CartesianMonoidalCategory.fst X ((algSpec (CommRingCat.of k)).obj
    (op A.toBunPoint.algebra))).left ⁻¹ᵁ U

/-- The preimage of an affine open in the product with an affine scheme is affine. -/
theorem isAffineOpen_chartPreimage [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    {U : X.left.Opens} (hU : IsAffineOpen U) : IsAffineOpen (chartPreimage A U) := by
  let S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  have : IsAffineHom S.hom :=
    inferInstanceAs (IsAffineHom
      (Spec.map (CommRingCat.ofHom (algebraMap k A.toBunPoint.algebra))))
  have : IsAffineHom (CartesianMonoidalCategory.fst X S).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom S.hom).flip this
  exact hU.preimage _

/-- The product of a separated scheme over the field with an affine one is separated. -/
theorem isSeparated_tensor_affine [IsSeparated X.hom] (S : Over (Spec (CommRingCat.of k)))
    [IsAffine S.left] : (X ⊗ S).left.IsSeparated :=
  have : IsSeparated (CartesianMonoidalCategory.snd X S).left :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom S.hom))
  ⟨terminal.comp_from (CartesianMonoidalCategory.snd X S).left ▸ inferInstance⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- Over a ring that is a field both terms of the de Rham complex split on affine opens. -/
theorem splitsOnAffines_deRhamTerms_of_isField {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (V : FDComod.{u, u} k H) :
    SplitsOnAffines (𝟙 _) (TwoChart.underlying ((ConnectionAlongFst.scalars (X := X)
        (A := CommRingCat.of K) (𝟙 _)).obj (P.associatedBundle V))) ∧
      SplitsOnAffines (𝟙 _) (TwoChart.underlying
        (ConnectionAlongFst.oneForms P (A := CommRingCat.of K) (𝟙 _) V)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have : (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))).left.IsSeparated :=
    have : IsAffine (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of K)))
    isSeparated_tensor_affine _
  exact splitsOnAffines_deRhamTerms (ConnectionAlongFst.hasFormFrames _ P V) _

variable (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H) {U₀ U₁ : X.left.Opens}

/-- The sheaf of sections of the associated bundle, over the ring of the point. -/
abbrev bundleTerm : TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space :=
  (ConnectionAlongFst.scalars (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)).obj
    (A.toBunPoint.torsor.associatedBundle V)

/-- The sheaf of one-forms with values in the associated bundle. -/
abbrev formsTerm : TopCat.Sheaf (ModuleCat.{u} A.toBunPoint.algebra) A.space :=
  ConnectionAlongFst.oneForms A.toBunPoint.torsor
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V

/-- The preimages of two opens covering the curve cover the product. -/
theorem preimages_cover (hcov : U₀ ⊔ U₁ = ⊤) :
    ∀ y, y ∈ chartPreimage A U₀ ∨ y ∈ chartPreimage A U₁ := fun y =>
  Opens.mem_sup.1 (hcov.ge (Opens.mem_top
    ((CartesianMonoidalCategory.fst X ((algSpec (CommRingCat.of k)).obj
      (op A.toBunPoint.algebra))).left y)))

/-- The de Rham complex starts in degree zero. -/
theorem isStrictlyGE_double_covariantDerivative :
    CochainComplex.IsStrictlyGE (HomologicalComplex.double (A.covariantDerivative V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi =>
    HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)

/-- Affine opens of the product meet in affine opens. -/
theorem isAffineOpen_inf_product (U W : (X ⊗ (algSpec (CommRingCat.of k)).obj
      (op A.toBunPoint.algebra)).left.Opens) (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    IsAffineOpen (U ⊓ W) :=
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of A.toBunPoint.algebra)))
  have := isSeparated_tensor_affine (X := X)
    ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
  hU.inf hW

variable (hA : IsField A.toBunPoint.algebra) (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
  (hcov : U₀ ⊔ U₁ = ⊤)

include hA hU₀ hU₁ hcov

/-- **Degree zero.** -/
theorem nonempty_deRhamCohomology_zero_equiv_charts :
    Nonempty (A.deRhamCohomology V 0 ≃ₗ[A.toBunPoint.algebra] LinearMap.ker
      (chartFirst (A.covariantDerivative V) (chartPreimage A U₀) (chartPreimage A U₁))) :=
  have hs := splitsOnAffines_deRhamTerms_of_isField hA A.toBunPoint.torsor V
  nonempty_hypercohomology_zero_equiv_chart (E := bundleTerm A V) (M := formsTerm A V)
    (A.covariantDerivative V) (isAffineOpen_chartPreimage A hU₀)
    (isAffineOpen_chartPreimage A hU₁) (preimages_cover A hcov) (isAffineOpen_inf_product A)
    hs.1 hs.2 (isStrictlyGE_double_covariantDerivative A V)

/-- **Degree one.** -/
theorem nonempty_deRhamCohomology_one_equiv_charts :
    Nonempty (A.deRhamCohomology V 1 ≃ₗ[A.toBunPoint.algebra]
      LinearMap.ker
          (chartSecond (A.covariantDerivative V) (chartPreimage A U₀) (chartPreimage A U₁)) ⧸
        (LinearMap.range
          (chartFirst (A.covariantDerivative V) (chartPreimage A U₀)
            (chartPreimage A U₁))).comap (LinearMap.ker (chartSecond (A.covariantDerivative V)
              (chartPreimage A U₀) (chartPreimage A U₁))).subtype) :=
  have hs := splitsOnAffines_deRhamTerms_of_isField hA A.toBunPoint.torsor V
  nonempty_hypercohomology_one_equiv_chart (E := bundleTerm A V) (M := formsTerm A V)
    (A.covariantDerivative V) (isAffineOpen_chartPreimage A hU₀)
    (isAffineOpen_chartPreimage A hU₁) (preimages_cover A hcov) (isAffineOpen_inf_product A)
    hs.1 hs.2 (isStrictlyGE_double_covariantDerivative A V)

/-- **Degree two.** -/
theorem nonempty_deRhamCohomology_two_equiv_charts :
    Nonempty (A.deRhamCohomology V 2 ≃ₗ[A.toBunPoint.algebra]
      (formsTerm A V).obj.obj (op (chartPreimage A U₀ ⊓ chartPreimage A U₁)) ⧸
        LinearMap.range
          (chartSecond (A.covariantDerivative V) (chartPreimage A U₀) (chartPreimage A U₁))) :=
  have hs := splitsOnAffines_deRhamTerms_of_isField hA A.toBunPoint.torsor V
  nonempty_hypercohomology_two_equiv_chart (E := bundleTerm A V) (M := formsTerm A V)
    (A.covariantDerivative V) (isAffineOpen_chartPreimage A hU₀)
    (isAffineOpen_chartPreimage A hU₁) (preimages_cover A hcov) (isAffineOpen_inf_product A)
    hs.1 hs.2 (isStrictlyGE_double_covariantDerivative A V)

/-- **Nothing outside degrees zero to two.** -/
theorem subsingleton_deRhamCohomology {n : ℤ} (hn : n < 0 ∨ 2 < n) :
    Subsingleton (A.deRhamCohomology V n) :=
  have hs := splitsOnAffines_deRhamTerms_of_isField hA A.toBunPoint.torsor V
  subsingleton_hypercohomology_chart (E := bundleTerm A V) (M := formsTerm A V)
    (A.covariantDerivative V) (isAffineOpen_chartPreimage A hU₀)
    (isAffineOpen_chartPreimage A hU₁) (preimages_cover A hcov) (isAffineOpen_inf_product A)
    hs.1 hs.2 (isStrictlyGE_double_covariantDerivative A V) hn

end LanglandsSpectral
