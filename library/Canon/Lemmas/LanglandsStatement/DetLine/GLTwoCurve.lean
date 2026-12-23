import Canon.Lemmas.LanglandsStatement.DetLine.CurvePoint
import Canon.Lemmas.LanglandsStatement.DetLine.GLTwo

/-!
# The determinant line of `GL₂` on a smooth projective curve

Let the torus bundles of a family of `GL₂`-bundles on a smooth projective curve have the root line
bundle `M`.  The determinant line there is the determinant of the cohomology of `M` times that of
the dual of `M`.  When `M` is twisted by a point of the curve, this changes by the square of the
value of `M` at the point.  So on no smooth projective curve is the determinant line of `GL₂`
trivial.

## Main results

* `LanglandsStatement.IsDetLine.mk_module_glTwo_curve`
* `LanglandsStatement.not_isDetLine_trivial_glTwo_curve`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.GLTwoBorelTorus Limits
open Scheme (LineClass)
open AlgebraicGeometry.DetCohomology (Total isInvertible_idealModule_section)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}

/-- Every line bundle on a family of curves is the root line bundle of a family of torus bundles
of `GL₂`. -/
theorem exists_rootLine_glTwo {S : Over (Spec (CommRingCat.of k))} (c : (Total C.hom S).LineClass) :
    ∃ (F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S)) (hM : _),
      LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM = c := by
  obtain ⟨M, hM, rfl⟩ := LineClass.mk_surjective c
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (k := k) (Y := C ⊗ S)
    (AddMonoidHom.fst ℤ ℤ) (θ := M) (StatementNotions.isLocallyFreeOfRank_one hM)
  obtain ⟨a⟩ := FurtherNotions.TwistedBundle.nonempty_character_iso_radicalComodule (k := k)
  obtain ⟨b⟩ := hF (1, -1)
  let e : F.associatedBundle (glTwo k).radicalComodule ≅ M :=
    ((associatedBundleFunctor _ F.proj.left F.schemeAct F.schemeAct_proj).mapIso a).symm ≪≫
      b ≪≫ Scheme.Modules.tensorUnitIso M
  exact ⟨F, hM.of_iso e.symm, LineClass.mk_eq_mk_iff.2 ⟨e⟩⟩

variable [IsSmoothProjectiveCurve C.hom]

/-- The determinant bundle of `GL₂` at the bundle that a torus bundle with root line bundle `M`
induces is the determinant of the cohomology of `M` times that of the dual of `M`. -/
theorem mk_adjoint_glTwo_curve {S : Over (Spec (CommRingCat.of k))}
    {F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S)} {c : (Total C.hom S).LineClass}
    (hF : ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM = c)
    {E : SchemeTorsor (glTwo k).ambientGroup (C ⊗ S)} {h : F.tot ⟶ E.tot}
    (hp : h ≫ E.proj = F.proj)
    (ha : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act) :
    ∃ hD, LineClass.mk ((Bun.normalisedDet (adjointComodule k (G k))
      (Scheme.Modules.structureModule C.left)).obj ⟨S, E⟩) hD = detClass c * detClass c⁻¹ := by
  obtain ⟨hM, rfl⟩ := hF
  have hO := (Scheme.Modules.isInvertible_unit C.left).isVectorBundle
  obtain ⟨i⟩ := FurtherNotions.nonempty_normalisedDet_borel_iso (C := C) (glTwo k)
    (LanglandsSatake.isReductive_glTwo k) hO hp ha
  obtain ⟨e'⟩ := FurtherNotions.nonempty_associatedBundle_dual_iso
    (Iso.refl (F.associatedBundle (glTwo k).radicalComodule))
  have hM' := hM.dual.of_iso e'.symm
  have h₁ := (Bun.isLineBundle_normalisedDet (C := C) (glTwo k).radicalComodule hO).isInvertible
    ⟨S, F⟩
  have h₂ := (Bun.isLineBundle_normalisedDet (C := C)
    (FDComod.dual (glTwo k).radicalComodule) hO).isInvertible ⟨S, F⟩
  refine ⟨(h₁.tensorObj h₂).of_iso i.symm,
    (LineClass.mk_eq_mk_iff (hM := h₁.tensorObj h₂).2 ⟨i⟩).trans ?_⟩
  refine (LineClass.mk_mul_mk h₁ h₂).symm.trans (congrArg₂ (· * ·) (mk_normalisedDet hM)
    ((mk_normalisedDet hM').trans (congrArg detClass ?_)))
  exact (LineClass.mk_eq_mk_iff.2 ⟨e'⟩).trans (LineClass.inv_mk hM).symm

variable {R : CommAlgCat.{0} k}

/-- **The determinant line of `GL₂` on a curve.**  At the bundle that a torus bundle with root line
bundle `M` induces it is the determinant of the cohomology of `M` times that of the dual of `M`. -/
theorem IsDetLine.mk_module_glTwo_curve
    {F : SchemeTorsor (glTwo k).torusGroup (C ⊗ (algSpec (.of k)).obj (.op R))}
    {c : (Total C.hom ((algSpec (CommRingCat.of k)).obj (.op R))).LineClass}
    (hF : ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM = c)
    {E : SchemeTorsor (glTwo k).ambientGroup (C ⊗ (algSpec (.of k)).obj (.op R))}
    {h : F.tot ⟶ E.tot} (hp : h ≫ E.proj = F.proj)
    (ha : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act)
    {L : StackLine (bunStack C (glTwo k).ambientGroup)} (hL : IsDetLine (H := G k) L) :
    CommRing.Pic.mk ((bunStack C (glTwo k).ambientGroup).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) =
      LineClass.picEquiv (R := .of R) (detClass c * detClass c⁻¹) := by
  obtain ⟨hD, e⟩ := mk_adjoint_glTwo_curve hF hp ha
  exact (hL.mk_module_eq hD).trans (congrArg LineClass.picEquiv e)

/-- **The trivial line is not the determinant line of `GL₂`** on any smooth projective curve. -/
theorem not_isDetLine_trivial_glTwo_curve (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] :
    ¬ IsDetLine (H := G k) (StackLine.trivial (bunStack C (glTwo k).ambientGroup)) := fun hL ↦ by
  obtain ⟨R, c, hc, hc'⟩ := exists_pic_pow_three k
  let S := (algSpec (CommRingCat.of k)).obj (.op R)
  -- the determinant is trivial for every root line bundle
  have key (d : (Total C.hom S).LineClass) : detClass d * detClass d⁻¹ = 1 := by
    obtain ⟨F, hF⟩ := exists_rootLine_glTwo d
    obtain ⟨E, h, hp, ha⟩ := FurtherNotions.exists_induced_glTwo F
    have h₁ := (hL.mk_module_glTwo_curve hF hp ha).symm.trans
      (CommRing.Pic.mk_eq_one_iff.2 ⟨.refl _ _⟩)
    exact (LineClass.picEquiv (R := .of R)).injective (h₁.trans (map_one _).symm)
  -- a constant section
  have := IsSmoothProjectiveCurve.connectedSpace (f := C.hom)
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := C.left) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  let y := pointOfClosedPoint C.hom x hx
  have hy : y ≫ C.hom = 𝟙 _ := pointOfClosedPoint_comp C.hom x hx
  let i : S.left ⟶ Total C.hom S := pullback.lift (S.hom ≫ y) (𝟙 _)
    (by rw [Category.assoc, hy, Category.comp_id, Category.id_comp])
  have hi : i ≫ pullback.snd C.hom S.hom = 𝟙 _ := pullback.lift_snd _ _ _
  have hi' : i ≫ pullback.fst C.hom S.hom = S.hom ≫ y := pullback.lift_fst _ _ _
  set ι := LineClass.mk _ (isInvertible_idealModule_section hi)
  have hι : LineClass.pullback i ι = 1 := by
    rw [pullback_idealModule hi, hi', ← LineClass.pullback_pullback]
    have : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [LineClass.eq_one_of_subsingleton (LineClass.pullback y _), map_one]
  let N := LineClass.pullback (pullback.snd C.hom S.hom)
    ((LineClass.picEquiv (R := .of R)).symm c)
  have hN : LineClass.pullback i N = (LineClass.picEquiv (R := .of R)).symm c := by
    rw [LineClass.pullback_pullback, hi, LineClass.pullback_id]
  have h₁ := detClass_mul hi (N * ι⁻¹)
  have h₂ := detClass_mul hi N⁻¹
  rw [inv_mul_cancel_right, map_mul, map_inv, hι, inv_one, mul_one, hN] at h₁
  rw [map_inv, hN, mul_inv_eq_iff_eq_mul] at h₂
  have h₃ := key (N * ι⁻¹)
  rw [mul_inv, inv_inv, ← h₁, h₂, mul_mul_mul_comm, key, one_mul] at h₃
  have h₄ : c * c = 1 := (LineClass.picEquiv (R := .of R)).symm.injective
    ((map_mul _ c c).trans (h₃.trans (map_one _).symm))
  exact hc' (by rw [← hc, pow_succ, sq, h₄, one_mul])

end LanglandsStatement

end
