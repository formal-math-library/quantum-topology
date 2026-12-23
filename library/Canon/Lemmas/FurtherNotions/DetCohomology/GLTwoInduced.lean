import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.FurtherNotions.DetCohomology.BunProjectiveLine
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant
import Canon.Lemmas.FurtherNotions.TwistedBundle.Radical

/-!
# The determinant bundle of `GL₂` on the projective line at torus bundles

On the projective line let `F` be a family of torus bundles of `GL₂` over `S` with root line bundle
`N ⊠ O(n)`, where `O(-1)` is the ideal of a point. At the induced `GL₂`-bundle the determinant
bundle `det_G` is the power `2n` of `N`.

## Main results

* `FurtherNotions.mk_adjoint_glTwo`: the value.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.DetCohomology (isInvertible_idealModule_point)

namespace FurtherNotions

open Scheme (LineClass)

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : Over (Spec (.of k))} {y : Spec (.of k) ⟶ (projectiveLine k).left}
  (hy : y ≫ (projectiveLine k).hom = 𝟙 _)
  {F : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (projectiveLine k ⊗ S)}
  {V : FDComod.{u, u} k H}

/-- On the projective line the normalised determinant at a bundle `P` for which `V_P ⊗ L` is the
line bundle `N ⊠ O(-n)` is `N ^ (1 - n)`. -/
theorem mk_normalisedDet_projectiveLine {L : (projectiveLine k).left.Modules} (hL : L.IsInvertible)
    {M : (DetCohomology.Total (projectiveLine k).hom S).Modules} {hM : M.IsInvertible}
    (e : F.associatedBundle V ≅ M) {c : S.left.LineClass} {n : ℤ}
    (h : LineClass.mk M hM * LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom)
        (LineClass.mk L hL) =
      LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c *
        LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom)
          (LineClass.mk _ (isInvertible_idealModule_point hy)) ^ n) :
    ∃ hD, LineClass.mk ((Bun.normalisedDet V L).obj ⟨S, F⟩) hD = c ^ (1 - n) := by
  obtain ⟨i⟩ := NormalisedDet.nonempty_iso_detCohomologyModule (C := projectiveLine k)
    hL.isVectorBundle V
  have hE := hM.tensorObj (hL.pullback (pullback.fst (projectiveLine k).hom S.hom))
  have h' := mk_detCohomology_projectiveLine hy c n hE h
  have i' := StackModule.isoApp i ⟨S, F⟩
  rw [(Bun.isPerfectTwist_curve (C := projectiveLine k) hL.isVectorBundle).detCohomologyModule_obj
    V ⟨S, F⟩] at i'
  let j := DetCohomology.detCohomologyIso (f := (projectiveLine k).hom) (S := S)
    (Scheme.Modules.tensorMapIso e (Iso.refl
      ((Scheme.Modules.pullback (pullback.fst (projectiveLine k).hom S.hom)).obj L)))
  exact ⟨(DetCohomology.isInvertible_detCohomology_curve hE.isVectorBundle).of_iso (i' ≪≫ j).symm,
    (LineClass.mk_eq_mk_iff.2 ⟨i' ≪≫ j⟩).trans h'⟩

omit [IsAlgClosed k] in
/-- The bundle of the dual of a representation is the dual of its bundle. -/
theorem nonempty_associatedBundle_dual_iso {C : Over (Spec (.of k))}
    {F : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (C ⊗ S)}
    {M : (DetCohomology.Total C.hom S).Modules} (e : F.associatedBundle V ≅ M) :
    Nonempty (F.associatedBundle (FDComod.dual V) ≅ Scheme.Modules.dual M) := by
  have := Bun.isIso_toDualMap (C := C) _ V.pairTensor_dual V.bijective_dualEvalPairing ⟨S, F⟩
  exact ⟨asIso (Bun.toDualMap _ V.pairTensor_dual ⟨S, F⟩) ≪≫ Scheme.Modules.dualMapIso e.symm⟩

end Values

section GLTwo

open HopfAlgebra HopfAlgebra.GLTwoBorelTorus

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Over (Spec (.of k))}

/-- There is a family of torus bundles with root line bundle `N ⊠ θ⁻ⁿ`. -/
theorem exists_rootLine {θ : (projectiveLine k).left.Modules} {hθ : θ.IsInvertible}
    (c : S.left.LineClass) (n : ℤ) :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)) (hM : _),
      LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
        LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c * LineClass.pullback
          (pullback.fst (projectiveLine k).hom S.hom) (LineClass.mk θ hθ) ^ (-n) := by
  obtain ⟨M, hM, hc⟩ := LineClass.mk_surjective
    (LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c *
      LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom) (LineClass.mk θ hθ) ^ (-n))
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (k := k) (Y := projectiveLine k ⊗ S)
    (AddMonoidHom.fst ℤ ℤ) (θ := M) (StatementNotions.isLocallyFreeOfRank_one hM)
  obtain ⟨a⟩ := TwistedBundle.nonempty_character_iso_radicalComodule (k := k)
  obtain ⟨b⟩ := hF (1, -1)
  let e : F.associatedBundle (glTwo k).radicalComodule ≅ M :=
    ((associatedBundleFunctor _ F.proj.left F.schemeAct F.schemeAct_proj).mapIso a).symm ≪≫
      b ≪≫ Scheme.Modules.tensorUnitIso M
  exact ⟨F, hM.of_iso e.symm, (LineClass.mk_eq_mk_iff (hM := hM).2 ⟨e⟩).trans hc⟩

omit [CharZero k] in
/-- Every family of torus bundles of `GL₂` induces a family of `GL₂`-bundles. -/
theorem exists_induced_glTwo {Y : Over (Spec (.of k))} (F : SchemeTorsor (glTwo k).torusGroup Y) :
    ∃ (E : SchemeTorsor (glTwo k).ambientGroup Y) (h : F.tot ⟶ E.tot), h ≫ E.proj = F.proj ∧
      F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
        ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act := by
  have : IsMonHom (algHomEquivSpec ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) :=
    BorelTorus.isMonHom_algHomEquivSpec (glTwo k).torus
  have : LocallyOfFinitePresentation (glTwo k).ambientGroup.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  have : IsAffineHom (glTwo k).ambientGroup.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (G k)))))
  exact SchemeTorsor.exists_induced_of_monHom (G' := (glTwo k).ambientGroup)
    (algHomEquivSpec ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) F

/-- **The determinant bundle of `GL₂` on the projective line.** If the root line bundle of a family
`F` of torus bundles is `N ⊠ O(n)`, where `O(-1)` is the ideal of a point, then `det_G` is `N²ⁿ` at
the induced bundle. -/
theorem mk_adjoint_glTwo {y : Spec (.of k) ⟶ (projectiveLine k).left}
    (hy : y ≫ (projectiveLine k).hom = 𝟙 _) {c : S.left.LineClass} {n : ℤ}
    {F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)}
    (hF : ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
      LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c * LineClass.pullback
        (pullback.fst (projectiveLine k).hom S.hom)
          (LineClass.mk _ (isInvertible_idealModule_point hy)) ^ (-n))
    {E : SchemeTorsor (glTwo k).ambientGroup (projectiveLine k ⊗ S)} {h : F.tot ⟶ E.tot}
    (hp : h ≫ E.proj = F.proj)
    (ha : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act) :
    ∃ hD, LineClass.mk ((Bun.normalisedDet (adjointComodule k (G k))
      (Scheme.Modules.structureModule (projectiveLine k).left)).obj ⟨S, E⟩) hD = c ^ (2 * n) := by
  obtain ⟨hM, hF⟩ := hF
  have hO := Scheme.Modules.isInvertible_unit (projectiveLine k).left
  obtain ⟨i⟩ := nonempty_normalisedDet_borel_iso (C := projectiveLine k) (glTwo k)
    (LanglandsSatake.isReductive_glTwo k) hO.isVectorBundle hp ha
  have h1 : LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom)
      (LineClass.mk _ hO) = 1 := map_one _
  obtain ⟨e'⟩ := nonempty_associatedBundle_dual_iso
    (Iso.refl (F.associatedBundle (glTwo k).radicalComodule))
  obtain ⟨h₁, e₁⟩ := mk_normalisedDet_projectiveLine hy hO (hM := hM) (Iso.refl _) (c := c)
    (n := -n) (by rw [h1, mul_one, hF])
  obtain ⟨h₂, e₂⟩ := mk_normalisedDet_projectiveLine hy hO (hM := hM.dual) e' (c := c⁻¹) (n := n)
    (by rw [h1, mul_one, ← LineClass.inv_mk hM, hF, mul_inv, ← zpow_neg, neg_neg, ← map_inv])
  refine ⟨(h₁.tensorObj h₂).of_iso i.symm,
    (LineClass.mk_eq_mk_iff (hM := h₁.tensorObj h₂).2 ⟨i⟩).trans ?_⟩
  have hn : c ^ (1 - -n) * c⁻¹ ^ (1 - n) = c ^ (2 * n) := by
    rw [inv_zpow', ← zpow_add]
    congr 1
    ring
  exact (LineClass.mk_mul_mk h₁ h₂).symm.trans ((congrArg₂ (· * ·) e₁ e₂).trans hn)

end GLTwo

end FurtherNotions
