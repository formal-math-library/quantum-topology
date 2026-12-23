import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportPair
import Canon.Lemmas.LanglandsStatement.RightAdjointOn
import Canon.Lemmas.LanglandsStatement.TensorShift
import Canon.Lemmas.LanglandsStatement.Whittaker.TwistedCohomologyExists

/-!
# Untwisting the twisted cohomology

For a sheaf `x` with inverse `x'` the functor `F ↦ Γ(Z, Q F ⊗ x)[n]` is right adjoint on the
values of `Q` to `V ↦ π^* V ⊗ y`, where `y` is `x'[-n]`: tensoring with `x` is an equivalence and
the shift is tensoring with the shifted unit of the point.

## Main results

* `LanglandsStatement.isEquivalence_of_isTensorWith`: tensoring with an invertible sheaf.
* `LanglandsStatement.IsTwistedCohomology.exists_untwist`: the untwisting.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

attribute [local instance] TwoCells.homCategoryQCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  {x x' e : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- A product of two sheaves, as constant functors on any parameters. -/
theorem IsTensorWith.const_of_point {y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y))
    (A : SSet.{u + 1}) :
    IsTensorWith x' (SSet.const x : A ⟶ Prestack.QCoh Z) (SSet.const y) := by
  simpa only [comp_const] using
    h.comp_left (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[0])

/-- Tensoring with a sheaf and with its inverse in turn does nothing. -/
theorem IsTensorWith.areNaturallyEquivalent_cancel
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z)) (he : IsUnitVertex (Prestack.qcohProj Z) e.1)
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z) (SSet.const e))
    {A : SSet.{u + 1}} {Q T U : A ⟶ Prestack.QCoh Z} (hT : IsTensorWith x Q T)
    (hU : IsTensorWith x' T U) : AreNaturallyEquivalent U Q :=
  (hT.assoc hZ hU (h.const_of_point A)).unit hZ he

/-- **Tensoring with an invertible sheaf is an equivalence.** -/
theorem isEquivalence_of_isTensorWith (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (he : IsUnitVertex (Prestack.qcohProj Z) e.1)
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z) (SSet.const e))
    {U : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hU : IsTensorWith x' (𝟙 _) U) : IsEquivalence U := by
  have := hZ.isCoCartesianFibration.1
  have hD : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨U', hU'⟩ := exists_isTensorWith hZ x (𝟙 _)
  have h₁ : IsTensorWith x U (U ≫ U') := by
    simpa only [Category.comp_id] using hU'.comp_left U
  have h₂ : IsTensorWith x' U' (U' ≫ U) := by
    simpa only [Category.comp_id] using hU.comp_left U'
  exact ⟨hD, hD, U', (IsTensorWith.areNaturallyEquivalent_cancel hZ he (h.comm hZ) hU h₁).symm,
    IsTensorWith.areNaturallyEquivalent_cancel hZ he h hU' h₂⟩

/-- **Twisted cohomology by an invertible sheaf is right adjoint to tensoring pullbacks with the
shifted inverse.** -/
theorem IsTwistedCohomology.exists_untwist [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hpt : IsStableCategory (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
    (hten : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (Prestack.qcohProj (Prestack.point k)))
    (hadj : ∀ d, ∃ v : (overObjects (Prestack.underlyingPullback (Prestack.toPoint Z)) d) _⦋0⦌,
      IsStronglyFinal v)
    {X : SSet.{u + 1}} {Q : X ⟶ Prestack.QCoh Z} {n : ℤ}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x n c) :
    ∃ (w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ Prestack.QCoh Z),
      IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) (-n)
          (Prestack.structureSheaf (Prestack.point k)) w ∧
        IsTensorWith x' (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
          Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y) ∧
        IsTensorWith y (Prestack.underlyingPullback (Prestack.toPoint Z)) Ψ ∧
        IsRightAdjointOn Ψ Q c := by
  obtain ⟨T, c₀, hT, hc₀, hshift⟩ := isTwistedCohomology_iff.1 hc
  have hP := Prestack.isSymmetricMonoidal_qcohProj hq (Prestack.point k)
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have he := Prestack.isUnitVertex_structureSheaf (k := k)
  have := hpt.quasicategory
  have := hZ.isCoCartesianFibration.1
  have hD : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  let π := Prestack.underlyingPullback (Prestack.toPoint Z)
  -- the shifts of the point
  obtain ⟨w, hw⟩ := exists_isShift_of_isStableCategory hpt (-n)
    (Prestack.structureSheaf (Prestack.point k))
  obtain ⟨w', hw'⟩ := exists_isShift_of_isStableCategory hpt n
    (Prestack.structureSheaf (Prestack.point k))
  obtain ⟨S, hS⟩ := exists_isTensorWith hP w (𝟙 _)
  obtain ⟨S', hS'⟩ := exists_isTensorWith hP w' (𝟙 _)
  have shift : ∀ {A : SSet.{u + 1}} {v : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
      {m : ℤ} {R R' R'' : A ⟶ Prestack.QCoh (Prestack.point k)},
      IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) m
        (Prestack.structureSheaf (Prestack.point k)) v → IsTensorWith v R R' →
      IsShift ((ihom A).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) m
        (homVertexEquiv _ _ R) (homVertexEquiv _ _ R'') → AreNaturallyEquivalent R'' R' :=
    fun {A _ _ _ _ _} hv hR hR'' => areNaturallyEquivalent_iff_vertexIso.2
      (hR''.nonempty_iso (isStableCategory_ihom A hpt) (Iso.refl _)
        (hR.isShift hP hpt hten (he _) hv))
  have hSS' : AreNaturallyEquivalent (S ≫ S') (𝟙 _) :=
    (shift hw' (by simpa only [Category.comp_id] using hS'.comp_left S) (by
      simpa only [neg_neg] using
        (hS.isShift hP hpt hten (he _) hw).neg (isStableCategory_ihom _ hpt))).symm
  have hS'S : AreNaturallyEquivalent (S' ≫ S) (𝟙 _) :=
    (shift hw (by simpa only [Category.comp_id] using hS.comp_left S')
      ((hS'.isShift hP hpt hten (he _) hw').neg (isStableCategory_ihom _ hpt))).symm
  have hc' : AreNaturallyEquivalent c (c₀ ≫ S') :=
    shift hw' (by simpa only [Category.comp_id] using hS'.comp_left c₀) hshift
  -- tensoring with the inverse
  obtain ⟨U, hU⟩ := exists_isTensorWith hZ x' (𝟙 _)
  have hTU : AreNaturallyEquivalent (T ≫ U) Q :=
    IsTensorWith.areNaturallyEquivalent_cancel hZ (he Z) hx hT
      (by simpa only [Category.comp_id] using hU.comp_left T)
  -- the adjunctions
  let C : SSet.QCat.{u + 1} :=
    ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), hpt.quasicategory⟩
  let D : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), hD⟩
  let π' : C ⟶ D := ObjectProperty.homMk π
  let S₁ : C ⟶ C := ObjectProperty.homMk S
  let U₁ : D ⟶ D := ObjectProperty.homMk U
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects π' hadj
  have hc₀' : AreNaturallyEquivalent c₀ (T ≫ G.hom) :=
    (isRightAdjointOn_iff adj T c₀).1 hc₀
  obtain ⟨RS, ⟨adjS⟩, -, ⟨iS⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := S₁)
    ⟨hpt.quasicategory, hpt.quasicategory, S', hSS'.symm, hS'S⟩
  obtain ⟨RU, ⟨adjU⟩, -, ⟨iU⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := U₁)
    (isEquivalence_of_isTensorWith hZ (he Z) hx hU)
  obtain ⟨a₁⟩ := (Adjunction.nonempty_iff_bicategory π' G).1 ⟨adj⟩
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory (S₁ ≫ π' ≫ U₁) ((RU ≫ G) ≫ RS)).2
    ⟨adjS.comp (a₁.comp adjU)⟩
  have hiS : AreNaturallyEquivalent (S ≫ RS.hom) (𝟙 _) :=
    (@InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ iS.hom
      ⟨iS.inv, iS.hom_inv_id, iS.inv_hom_id⟩).symm
  have hiU : AreNaturallyEquivalent (U ≫ RU.hom) (𝟙 _) :=
    (@InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ iU.hom
      ⟨iU.inv, iU.hom_inv_id, iU.inv_hom_id⟩).symm
  have hRS : AreNaturallyEquivalent S' RS.hom := by
    refine (?_ : AreNaturallyEquivalent S' (S' ≫ S ≫ RS.hom)).trans ?_
    · simpa only [Category.comp_id] using hiS.symm.comp_left S'
    · simpa only [Category.assoc, Category.id_comp] using hS'S.comp_right RS.hom
  have hTR : AreNaturallyEquivalent T (Q ≫ RU.hom) := by
    refine (?_ : AreNaturallyEquivalent T (T ≫ U ≫ RU.hom)).trans ?_
    · simpa only [Category.comp_id] using hiU.symm.comp_left T
    · simpa only [Category.assoc] using hTU.comp_right RU.hom
  have hcQ : AreNaturallyEquivalent c (Q ≫ ((RU ≫ G) ≫ RS).hom) := by
    refine hc'.trans ((hRS.comp_left c₀).trans ?_)
    change AreNaturallyEquivalent (c₀ ≫ RS.hom) (Q ≫ (RU.hom ≫ G.hom) ≫ RS.hom)
    simpa only [Category.assoc] using (hc₀'.trans (hTR.comp_right G.hom)).comp_right RS.hom
  -- the left adjoint as a tensor product
  obtain ⟨T₀, hT₀⟩ := exists_isTensorWith hZ x' (SSet.const (π.app _ w) : Δ[0] ⟶ _)
  obtain ⟨y, rfl⟩ := exists_eq_const T₀
  refine ⟨w, y, S ≫ π ≫ U, hw, hT₀, ?_, (isRightAdjointOn_iff a Q c).2 hcQ⟩
  have h₁ : IsTensorWith (π.app _ w) π (S ≫ π) := by
    simpa only [Category.id_comp] using hS.pullback hq (Prestack.toPoint Z)
  refine h₁.assoc hZ ?_ (hT₀.const_of_point _)
  simpa only [Category.assoc, Category.comp_id] using hU.comp_left (S ≫ π)

end LanglandsStatement

end
