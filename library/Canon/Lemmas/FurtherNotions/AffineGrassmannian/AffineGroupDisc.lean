import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.CompletionSquare
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.GluingTorsors
import Canon.Lemmas.FurtherNotions.AffineGrassmannian.OpenPairGluing
import Canon.Lemmas.SatakeTheory.PointFibre.Completion

/-!
# Gluing torsors from the complement of a point and the disc

Let `X` be separated and locally of finite type over a field, `x` a rational point and `t` a
uniformiser at `x`.  Torsors on `X × Spec R` under a flat affine group scheme are glued from torsors
away from `x × Spec R` and torsors on the disc `Spec R⟦t⟧`.  The group scheme may be one over the
field, or over any scheme to which the family maps, such as `X`.

## Main results

* `FurtherNotions.TorsorGluing.glues_disc`
* `FurtherNotions.TorsorGluing.glues_disc_over`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld (chartMap)
open BeilinsonDrinfeldGrassmannian (IsPowerCompletion IsOpenPair)
open SatakeTheory.PointFibre (isPowerCompletion_of_isParameter)
open scoped TensorProduct PowerSeries

namespace FurtherNotions.TorsorGluing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The spectra of `S` and of a completion `T` of it along `f` form a gluing square with those where
`f` is inverted. -/
theorem isGluingSquare_algHomEquivSpec {S T S' T' : Type u} [CommRing S] [CommRing T]
    [CommRing S'] [CommRing T'] [Algebra k S] [Algebra k T] [Algebra k S'] [Algebra k T']
    [Algebra S S'] [IsScalarTower k S S'] [Algebra T T'] [IsScalarTower k T T']
    {φ : S →ₐ[k] T} {ψ : S' →ₐ[k] T'} {f : S} [IsLocalization.Away f S']
    [IsLocalization.Away (φ f) T'] (hf : IsSMulRegular S f)
    (hT : letI := φ.toRingHom.toAlgebra; IsPowerCompletion f T)
    (w : ψ.comp (IsScalarTower.toAlgHom k S S') = (IsScalarTower.toAlgHom k T T').comp φ) :
    IsGluingSquare (algHomEquivSpec ψ).left (algHomEquivSpec (IsScalarTower.toAlgHom k T T')).left
      (algHomEquivSpec (IsScalarTower.toAlgHom k S S')).left (algHomEquivSpec φ).left := by
  let _ := φ.toRingHom.toAlgebra
  let _ := ψ.toRingHom.toAlgebra
  let _ := ((IsScalarTower.toAlgHom k T T').comp φ).toRingHom.toAlgebra
  have : IsScalarTower S T T' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S S' T' := .of_algebraMap_eq fun s => (DFunLike.congr_fun w s).symm
  have : IsLocalization.Away (algebraMap S T f) T' := ‹IsLocalization.Away (φ f) T'›
  exact isGluingSquare_of_isPowerCompletion (S' := S') (T' := T') hT hf

/-- **Near the point the curve is glued from its complement and the disc**: an affine open `W` of
`X × Spec R` contains `x × Spec R`, and there the complement and the disc form a gluing square. -/
theorem exists_isGluingSquare_disc [LocallyOfFiniteType X.hom] (ht : IsUniformizerAt x t)
    (R : CommAlgCat.{u} k) :
    ∃ (W D₀ : Over (Spec (CommRingCat.of k)))
      (jW : W ⟶ X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))) (iW : D₀ ⟶ W)
      (iO : D₀ ⟶ Over.mk
        ((punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι ≫ (X ⊗ _).hom))
      (v : puncturedDiscOver k R ⟶ D₀) (i : discOver k R ⟶ W), IsAffine W.left ∧
      IsPullback iW iO jW (openInclusion (punctureAt x _)) ∧
      IsOpenPair jW (openInclusion (punctureAt x _)) ∧
      IsGluingSquare v.left (puncturedDiscInclusion k R).left iW.left i.left ∧
      v ≫ iW = puncturedDiscInclusion k R ≫ i ∧ i ≫ jW = discMapOver ht R ∧
      v ≫ iO = puncturedDiscMapOver R ht := by
  obtain ⟨A, _, _, w, e, t₀, hw, hpar, he, hdisc, hxw, hzero⟩ := ht.exists_parameterChart
  obtain ⟨iO, hD, hpair⟩ := IsUniformizerAt.exists_isPullback_chartMap hw hxw hzero R
  let f : R ⊗[k] A := (1 : R) ⊗ₜ[k] t₀
  let φ := IsUniformizerAt.expansionWith e R
  have hφ : φ f = PowerSeries.X := IsUniformizerAt.expansionWith_one_tmul R he
  let b := IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)
  have hunit : IsUnit (b.comp φ f) := by
    rw [AlgHom.comp_apply, hφ]
    exact IsLocalization.map_units (LaurentSeries R)
      (⟨PowerSeries.X, 1, pow_one _⟩ : Submonoid.powers (PowerSeries.X : R⟦X⟧))
  obtain ⟨ψ, hψ⟩ := exists_algHom_away (K := Localization.Away f) (b.comp φ) hunit
  have w' : algHomEquivSpec ψ ≫
      algHomEquivSpec (IsScalarTower.toAlgHom k (R ⊗[k] A) (Localization.Away f)) =
      algHomEquivSpec b ≫ algHomEquivSpec φ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, hψ]
  have hcomp := IsUniformizerAt.algHomEquivSpec_expansionWith_comp ht hdisc R
  have hcomp' : algHomEquivSpec ψ ≫ iO = puncturedDiscMapOver R ht := by
    refine hom_ext_openInclusion ?_
    rw [Category.assoc, ← hD.w, reassoc_of% w', hcomp]
    exact (puncturedDiscMapOver_comp ht R).symm
  have : IsLocalization.Away (φ f) (LaurentSeries R) := by
    rw [hφ]
    exact LaurentSeries.of_powerSeries_localization
  refine ⟨_, _, _, _, iO, algHomEquivSpec ψ, algHomEquivSpec φ, isAffine_Spec _, hD, hpair,
    isGluingSquare_algHomEquivSpec (f := f) ?_ ?_ hψ, w', hcomp, hcomp'⟩
  · exact fun a b hab => sub_eq_zero.1 ((hpar.one_tmul R).regular _
      (by rw [mul_sub]; exact sub_eq_zero.2 hab))
  · let _ := φ.toRingHom.toAlgebra
    have : IsScalarTower R (R ⊗[k] A) R⟦X⟧ :=
      .of_algebraMap_eq fun r => (IsUniformizerAt.expansionWith_algebraMap R e r).symm
    refine isPowerCompletion_of_isParameter (hpar.one_tmul R) ?_
    rw [show algebraMap (R ⊗[k] A) R⟦X⟧ f = PowerSeries.X from hφ]
    exact PowerSeries.isParameter_X

variable [LocallyOfFiniteType X.hom] (ht : IsUniformizerAt x t) (R : CommAlgCat.{u} k)

/-- **Torsors on the curve are glued from the complement of the point and the disc.** -/
theorem glues_disc (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    Glues G (puncturedDiscMapOver R ht) (puncturedDiscInclusion k R)
      (openInclusion (punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))))
      (discMapOver ht R) := by
  obtain ⟨W, D₀, jW, iW, iO, v, i, _, hD, hV, h, w, hi, hv⟩ := exists_isGluingSquare_disc ht R
  exact hi ▸ hv ▸ h.glues.of_isOpenPair w hD hV

/-- The same for a group scheme over any scheme to which the family of curves maps, as over the
curve itself. -/
theorem glues_disc_over {B : Scheme.{u}}
    (γ : (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).left ⟶ B) (G : Over B)
    [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    Glues G (Y := Over.mk γ) (U := Over.mk ((punctureAt x _).ι ≫ γ))
      (D := Over.mk ((discMapOver ht R).left ≫ γ))
      (D' := Over.mk ((puncturedDiscInclusion k R).left ≫ (discMapOver ht R).left ≫ γ))
      (Over.homMk (puncturedDiscMapOver R ht).left (by
        simpa using congr(($(puncturedDiscMapOver_comp ht R)).left ≫ γ)))
      (Over.homMk (puncturedDiscInclusion k R).left) (Over.homMk (punctureAt x _).ι)
      (Over.homMk (discMapOver ht R).left) := by
  obtain ⟨W, D₀, jW, iW, iO, v, i, _, hD, hV, h, w, hi, hv⟩ := exists_isGluingSquare_disc ht R
  let jO' : Over.mk ((punctureAt x _).ι ≫ γ) ⟶ Over.mk γ := Over.homMk (punctureAt x _).ι
  let jW' : Over.mk (jW.left ≫ γ) ⟶ Over.mk γ := Over.homMk jW.left
  let iW' : Over.mk (iW.left ≫ jW.left ≫ γ) ⟶ Over.mk (jW.left ≫ γ) := Over.homMk iW.left
  let iO' : Over.mk (iW.left ≫ jW.left ≫ γ) ⟶ Over.mk ((punctureAt x _).ι ≫ γ) :=
    Over.homMk iO.left (by simpa using congr(($(hD.w)).left ≫ γ).symm)
  let i' : Over.mk ((discMapOver ht R).left ≫ γ) ⟶ Over.mk (jW.left ≫ γ) :=
    Over.homMk i.left (by simpa using congr(($hi).left ≫ γ))
  let l' : Over.mk ((puncturedDiscInclusion k R).left ≫ (discMapOver ht R).left ≫ γ) ⟶
    Over.mk ((discMapOver ht R).left ≫ γ) := Over.homMk (puncturedDiscInclusion k R).left
  let v' : Over.mk ((puncturedDiscInclusion k R).left ≫ (discMapOver ht R).left ≫ γ) ⟶
    Over.mk (iW.left ≫ jW.left ≫ γ) := Over.homMk v.left (by
      have h₁ : v ≫ iW ≫ jW = puncturedDiscInclusion k R ≫ discMapOver ht R := by
        rw [reassoc_of% w, hi]
      simpa using congr(($h₁).left ≫ γ))
  have hD' : IsPullback iW' iO' jW' jO' := .of_map (Over.forget B)
    (Over.OverMorphism.ext congr(($(hD.w)).left)) (hD.map (Over.forget _))
  have hV' : IsOpenPair jW' jO' := ⟨hV.left, hV.right, hV.covers⟩
  have w' : v' ≫ iW' = l' ≫ i' := Over.OverMorphism.ext congr(($w).left)
  have : IsAffine (Over.mk (jW.left ≫ γ)).left := ‹IsAffine W.left›
  convert (IsGluingSquare.glues (G := G) (v := v') (l := l') (j := iW') (i := i') h).of_isOpenPair
    w' hD' hV'
  · exact Over.OverMorphism.ext congr(($hv).left).symm
  · exact Over.OverMorphism.ext congr(($hi).left).symm

end FurtherNotions.TorsorGluing
