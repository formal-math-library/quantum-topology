import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ConeLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DualCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedLegs
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamAtPointCharts

/-!
# De Rham cohomology from the kernels and cokernels on two charts

At a field point `A`, let spaces `Nᵢ`, `N`, `Mᵢ`, `M` with maps `qᵢ`, `rᵢ` describe the horizontal
sections of an associated bundle and the cokernels of its covariant derivative on two affine
charts and their intersection.  The de Rham cohomology is the kernel of the difference of the
`qᵢ`, the cokernel of the `qᵢ` with the kernel of the difference of the `rᵢ`, and the cokernel of
the `rᵢ`; it is the dual cohomology of the complex of their duals without differential.

## Main results

* `LanglandsSpectral.nonempty_chart_cohomology_of_legs`: the algebra on two charts.
* `LanglandsSpectral.nonempty_deRhamCohomology_equiv_legs`
* `LanglandsSpectral.finite_legs`
* `LanglandsSpectral.nonempty_deRhamCohomology_iso_dualCohomology_of_legs`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry
open ClassicalLanglands hiding associatedBundle

namespace LanglandsSpectral

section Chart

variable {R : Type u} [CommRing R] {Y : Scheme.{u}}
  {E F : TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat} {D : E ⟶ F} {U₀ U₁ : Y.Opens}
  {N₀ N₁ N M₀ M₁ M : ModuleCat.{u} R} {q₀ : N₀ ⟶ N} {q₁ : N₁ ⟶ N} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {ι₀ : N₀ →ₗ[R] E.obj.obj (op U₀)} {ι₁ : N₁ →ₗ[R] E.obj.obj (op U₁)}
  {ι : N →ₗ[R] E.obj.obj (op (U₀ ⊓ U₁))} {π₀ : F.obj.obj (op U₀) →ₗ[R] M₀}
  {π₁ : F.obj.obj (op U₁) →ₗ[R] M₁} {π : F.obj.obj (op (U₀ ⊓ U₁)) →ₗ[R] M}

/-- The sum and the difference of two maps have one range. -/
theorem range_legsDifference (f : N₀ ⟶ N) (g : N₁ ⟶ N) :
    LinearMap.range (legsDifference f g) = LinearMap.range (f.hom.coprod g.hom) := by
  rw [legsDifference, LinearMap.range_coprod, LinearMap.range_coprod, LinearMap.range_neg]

/-- The cohomology of the complex of two charts, from descriptions of the kernels and cokernels
of a map of sheaves on the opens and their intersection. -/
theorem nonempty_chart_cohomology_of_legs (hR : IsField R)
    (hι₀ : Function.Injective ι₀)
    (hι₀r : LinearMap.range ι₀ = LinearMap.ker (D.hom.app (op U₀)).hom)
    (hι₁ : Function.Injective ι₁)
    (hι₁r : LinearMap.range ι₁ = LinearMap.ker (D.hom.app (op U₁)).hom)
    (hι : Function.Injective ι)
    (hιr : LinearMap.range ι = LinearMap.ker (D.hom.app (op (U₀ ⊓ U₁))).hom)
    (hπ₀ : Function.Surjective π₀)
    (hπ₀k : LinearMap.ker π₀ = LinearMap.range (D.hom.app (op U₀)).hom)
    (hπ₁ : Function.Surjective π₁)
    (hπ₁k : LinearMap.ker π₁ = LinearMap.range (D.hom.app (op U₁)).hom)
    (hπ : Function.Surjective π)
    (hπk : LinearMap.ker π = LinearMap.range (D.hom.app (op (U₀ ⊓ U₁))).hom)
    (hq₀ : ∀ x, E.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op (ι₀ x) = ι (q₀ x))
    (hq₁ : ∀ x, E.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op (ι₁ x) = ι (q₁ x))
    (hr₀ : ∀ y, π (F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op y) = r₀ (π₀ y))
    (hr₁ : ∀ y, π (F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op y) = r₁ (π₁ y)) :
    Nonempty (LinearMap.ker (chartFirst D U₀ U₁) ≃ₗ[R] LinearMap.ker (legsDifference q₀ q₁)) ∧
      Nonempty ((LinearMap.ker (chartSecond D U₀ U₁) ⧸ (LinearMap.range
          (chartFirst D U₀ U₁)).comap (LinearMap.ker (chartSecond D U₀ U₁)).subtype) ≃ₗ[R]
        (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) × LinearMap.ker (legsDifference r₀ r₁)) ∧
      Nonempty ((F.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartSecond D U₀ U₁)) ≃ₗ[R]
        M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)) := by
  obtain ⟨_, rfl⟩ : ∃ K : Field R, K.toCommRing = ‹CommRing R› := ⟨hR.toField, rfl⟩
  have hιp : Function.Injective (ι₀.prodMap ι₁) := fun a b h =>
    Prod.ext (hι₀ (congrArg Prod.fst h)) (hι₁ (congrArg Prod.snd h))
  have hιpr : LinearMap.range (ι₀.prodMap ι₁) = LinearMap.ker (twoChartMap D U₀ U₁) := by
    rw [LinearMap.range_prodMap, hι₀r, hι₁r, ← LinearMap.ker_prodMap]
    rfl
  have hπp : Function.Surjective (π₀.prodMap π₁) := fun ⟨a, b⟩ => by
    obtain ⟨a', rfl⟩ := hπ₀ a
    obtain ⟨b', rfl⟩ := hπ₁ b
    exact ⟨(a', b'), rfl⟩
  have hπpk : LinearMap.ker (π₀.prodMap π₁) = LinearMap.range (twoChartMap D U₀ U₁) := by
    rw [LinearMap.ker_prodMap, hπ₀k, hπ₁k, ← LinearMap.range_prodMap]
    rfl
  have hl : chartDiff U₀ U₁ E ∘ₗ ι₀.prodMap ι₁ = ι ∘ₗ legsDifference q₀ q₁ :=
    LinearMap.ext fun ⟨a, b⟩ => (chartDiff_apply U₀ U₁ E _ _).trans
      ((congrArg₂ (· - ·) (hq₀ a) (hq₁ b)).trans
        ((map_sub ι _ _).symm.trans (congrArg ι (sub_eq_add_neg _ _))))
  have hl' : legsDifference r₀ r₁ ∘ₗ π₀.prodMap π₁ = π ∘ₗ chartDiff U₀ U₁ F :=
    LinearMap.ext fun ⟨a, b⟩ => ((sub_eq_add_neg _ _).symm.trans
      (congrArg₂ (· - ·) (hr₀ a).symm (hr₁ b).symm)).trans
      ((congrArg π (chartDiff_apply U₀ U₁ F a b)).trans (map_sub π _ _)).symm
  obtain ⟨h₀, ⟨c₁⟩, ⟨c₂⟩⟩ := nonempty_cone_cohomology_of_legs
    (chartDiff_comp_twoChartMap D U₀ U₁) hιp hιpr hι hιr hπp hπpk hπ hπk hl hl'
  exact ⟨h₀, ⟨c₁.trans ((Submodule.quotEquivOfEq _ _ (range_legsDifference q₀ q₁)).prodCongr
    (LinearEquiv.refl _ _))⟩,
    ⟨c₂.trans (Submodule.quotEquivOfEq _ _ (range_legsDifference r₀ r₁))⟩⟩

end Chart

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H) {U₀ U₁ : X.left.Opens}
  {N₀ N₁ N M₀ M₁ M : ModuleCat.{u} A.toBunPoint.algebra}
  {q₀ : N₀ ⟶ N} {q₁ : N₁ ⟶ N} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {ι₀ : N₀ →ₗ[A.toBunPoint.algebra] (bundleTerm A V).obj.obj (op (chartPreimage A U₀))}
  {ι₁ : N₁ →ₗ[A.toBunPoint.algebra] (bundleTerm A V).obj.obj (op (chartPreimage A U₁))}
  {ι : N →ₗ[A.toBunPoint.algebra]
    (bundleTerm A V).obj.obj (op (chartPreimage A U₀ ⊓ chartPreimage A U₁))}
  {π₀ : (formsTerm A V).obj.obj (op (chartPreimage A U₀)) →ₗ[A.toBunPoint.algebra] M₀}
  {π₁ : (formsTerm A V).obj.obj (op (chartPreimage A U₁)) →ₗ[A.toBunPoint.algebra] M₁}
  {π : (formsTerm A V).obj.obj (op (chartPreimage A U₀ ⊓ chartPreimage A U₁))
    →ₗ[A.toBunPoint.algebra] M}
  (hA : IsField A.toBunPoint.algebra) (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
  (hcov : U₀ ⊔ U₁ = ⊤)
  (hι₀ : Function.Injective ι₀) (hι₀r : LinearMap.range ι₀ =
    LinearMap.ker ((A.covariantDerivative V).hom.app (op (chartPreimage A U₀))).hom)
  (hι₁ : Function.Injective ι₁) (hι₁r : LinearMap.range ι₁ =
    LinearMap.ker ((A.covariantDerivative V).hom.app (op (chartPreimage A U₁))).hom)
  (hι : Function.Injective ι) (hιr : LinearMap.range ι = LinearMap.ker
    ((A.covariantDerivative V).hom.app (op (chartPreimage A U₀ ⊓ chartPreimage A U₁))).hom)
  (hπ₀ : Function.Surjective π₀) (hπ₀k : LinearMap.ker π₀ =
    LinearMap.range ((A.covariantDerivative V).hom.app (op (chartPreimage A U₀))).hom)
  (hπ₁ : Function.Surjective π₁) (hπ₁k : LinearMap.ker π₁ =
    LinearMap.range ((A.covariantDerivative V).hom.app (op (chartPreimage A U₁))).hom)
  (hπ : Function.Surjective π) (hπk : LinearMap.ker π = LinearMap.range
    ((A.covariantDerivative V).hom.app (op (chartPreimage A U₀ ⊓ chartPreimage A U₁))).hom)
  (hq₀ : ∀ x, (bundleTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A U₀ ⊓ chartPreimage A U₁ ≤ _)).op (ι₀ x) = ι (q₀ x))
  (hq₁ : ∀ x, (bundleTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A U₀ ⊓ chartPreimage A U₁ ≤ _)).op (ι₁ x) = ι (q₁ x))
  (hr₀ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A U₀ ⊓ chartPreimage A U₁ ≤ _)).op y) = r₀ (π₀ y))
  (hr₁ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A U₀ ⊓ chartPreimage A U₁ ≤ _)).op y) = r₁ (π₁ y))

include hA hU₀ hU₁ hcov hι₀ hι₀r hι₁ hι₁r hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hq₀ hq₁ hr₀ hr₁

/-- **De Rham cohomology from the legs**, in degrees zero, one and two. -/
theorem nonempty_deRhamCohomology_equiv_legs :
    Nonempty (A.deRhamCohomology V 0 ≃ₗ[A.toBunPoint.algebra]
        LinearMap.ker (legsDifference q₀ q₁)) ∧
      Nonempty (A.deRhamCohomology V 1 ≃ₗ[A.toBunPoint.algebra]
        (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) × LinearMap.ker (legsDifference r₀ r₁)) ∧
      Nonempty (A.deRhamCohomology V 2 ≃ₗ[A.toBunPoint.algebra]
        M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)) := by
  obtain ⟨⟨c₀⟩, ⟨c₁⟩, ⟨c₂⟩⟩ := nonempty_chart_cohomology_of_legs hA hι₀ hι₀r hι₁ hι₁r hι hιr hπ₀
    hπ₀k hπ₁ hπ₁k hπ hπk hq₀ hq₁ hr₀ hr₁
  obtain ⟨e₀⟩ := nonempty_deRhamCohomology_zero_equiv_charts A V hA hU₀ hU₁ hcov
  obtain ⟨e₁⟩ := nonempty_deRhamCohomology_one_equiv_charts A V hA hU₀ hU₁ hcov
  obtain ⟨e₂⟩ := nonempty_deRhamCohomology_two_equiv_charts A V hA hU₀ hU₁ hcov
  exact ⟨⟨e₀.trans c₀⟩, ⟨e₁.trans c₁⟩, ⟨e₂.trans c₂⟩⟩

variable [IsAlgClosed k]

/-- **The four spaces of the legs are finite-dimensional.** -/
theorem finite_legs :
    Module.Finite A.toBunPoint.algebra (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) ∧
      Module.Finite A.toBunPoint.algebra (LinearMap.ker (legsDifference r₀ r₁)) ∧
      Module.Finite A.toBunPoint.algebra (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)) ∧
      Module.Finite A.toBunPoint.algebra (LinearMap.ker (legsDifference q₀ q₁)) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_deRhamCohomology_equiv_legs A V hA hU₀ hU₁ hcov hι₀ hι₀r
    hι₁ hι₁r hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hq₀ hq₁ hr₀ hr₁
  have := finite_deRhamCohomology A hA V
  have := Module.Finite.equiv e₁
  exact ⟨Module.Finite.of_surjective (LinearMap.fst _ _ (LinearMap.ker (legsDifference r₀ r₁)))
      LinearMap.fst_surjective,
    Module.Finite.of_surjective
      (LinearMap.snd _ (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) _) LinearMap.snd_surjective,
    Module.Finite.equiv e₂, Module.Finite.equiv e₀⟩

/-- **De Rham cohomology is the dual cohomology of the duals of the legs.** -/
theorem nonempty_deRhamCohomology_iso_dualCohomology_of_legs
    (P : ℤ → ModuleCat.{u} A.toBunPoint.algebra)
    (p₀ : P (-1) ≅ ModuleCat.of A.toBunPoint.algebra
      (Module.Dual A.toBunPoint.algebra (LinearMap.ker (legsDifference q₀ q₁))))
    (p₁ : P 0 ≅ ModuleCat.of A.toBunPoint.algebra
      (Module.Dual A.toBunPoint.algebra (N ⧸ LinearMap.range (q₀.hom.coprod q₁.hom)) ×
        Module.Dual A.toBunPoint.algebra (LinearMap.ker (legsDifference r₀ r₁))))
    (p₂ : P 1 ≅ ModuleCat.of A.toBunPoint.algebra
      (Module.Dual A.toBunPoint.algebra (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom))))
    (hP : ∀ i : ℤ, i < -1 ∨ 1 < i → IsZero (P i)) (i : ℤ) :
    Nonempty (A.deRhamCohomology V (i + 1) ≅ dualCohomology (zeroDiffComplex P) i) := by
  obtain ⟨⟨e₀⟩, ⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_deRhamCohomology_equiv_legs A V hA hU₀ hU₁ hcov hι₀ hι₀r
    hι₁ hι₁r hι hιr hπ₀ hπ₀k hπ₁ hπ₁k hπ hπk hq₀ hq₁ hr₀ hr₁
  have := finite_deRhamCohomology A hA V (i + 1)
  suffices h : Nonempty (P i ≅ ModuleCat.of A.toBunPoint.algebra
      (Module.Dual A.toBunPoint.algebra (A.deRhamCohomology V (i + 1)))) from
    h.elim fun f => nonempty_iso_dualCohomology_of_iso_dual hA P i _ f
  obtain hi | rfl | rfl | rfl : (i < -1 ∨ 1 < i) ∨ i = -1 ∨ i = 0 ∨ i = 1 := by omega
  · have := subsingleton_deRhamCohomology A V hA hU₀ hU₁ hcov (n := i + 1) (by omega)
    have : Subsingleton (Module.Dual A.toBunPoint.algebra (A.deRhamCohomology V (i + 1))) :=
      ⟨fun f g => LinearMap.ext fun x => by simp [Subsingleton.elim x 0]⟩
    exact ⟨(hP i hi).iso (ModuleCat.isZero_of_subsingleton _)⟩
  · exact ⟨p₀ ≪≫ e₀.dualMap.toModuleIso⟩
  · exact ⟨p₁ ≪≫ ((Module.dualProdDualEquivDual _ _ _).trans e₁.dualMap).toModuleIso⟩
  · exact ⟨p₂ ≪≫ e₂.dualMap.toModuleIso⟩

end LanglandsSpectral

end
