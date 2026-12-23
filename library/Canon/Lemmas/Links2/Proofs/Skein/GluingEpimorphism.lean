/-
The map from the skein algebra of the torus to the skein module of the solid torus, in the two
parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Links2.Proofs.Skein.ModuleMap
import Canon.Lemmas.Links2.Proofs.Skein.TorusOrientation
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Torus.Automorphism
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.HeegaardTorus
import Canon.Skein.GluingEpimorphism

/-!
# The gluing epimorphism of a solid torus

`Canon.LensSpace.leftShellMap G` sends a skein of the Heegaard torus of a lens space to its skein
in the first solid torus.  `Skein.gluingEpimorphism` is the map from the skein algebra of the torus
to the skein module of the solid torus in which `(0, 1)` is the meridian and `(1, 0)` the core.
The first is the second after the automorphism of the torus given by the matrix of `G`, with rows
`(-q, p)` and `(-b, a)`.  For the gluing whose matrix is the identity the two maps agree.

## Main definitions

* `Published2.Links.GluingEpimorphism.solidTorusSkeinEquiv`: the skein modules of the solid torus.
* `Published2.Links.GluingEpimorphism.torusSkeinEquiv`: the skein algebras of the torus.

## Main results

* `Published2.Links.GluingEpimorphism.leftShellMap_eq_gluingEpimorphism`
* `Published2.Links.GluingEpimorphism.leftShellMap_standard`
-/

open Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.GluingEpimorphism

open Skein Skein.OtherBridge SkeinModule TorusOrientation

/-! ### The solid torus -/

/-- The linear coordinates of the universal cover of the solid torus: angle, real part and
imaginary part. -/
def coverSpace : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Canon.SolidTorus.coverBasis.equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm

/-- The coordinates of a point of the cover. -/
theorem coverSpace_apply (x : ℝ × ℂ) : coverSpace x = !₂[x.1, x.2.re, x.2.im] := by
  rw [coverSpace, Canon.SolidTorus.coverBasis, Basis.equivFun_ofEquivFun]
  rfl

/-- The coordinates of the cover preserve the standard orientations. -/
theorem preservesOrientation_coverSpace :
    Canon.PreservesOrientation coverSpace.toLinearMap Canon.SolidTorus.coverOrientation
      (Canon.euclideanOrientation 3) := by
  have h := Canon.preservesOrientation_push coverSpace Canon.SolidTorus.coverOrientation
  have e : Canon.pushOrientation coverSpace Canon.SolidTorus.coverOrientation =
      Canon.euclideanOrientation 3 := by
    rw [Canon.pushOrientation, Canon.SolidTorus.coverOrientation, Canon.euclideanOrientation,
      ← Basis.orientation_map, ← Basis.orientation_reindex]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp only [coverSpace, Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply,
      LinearEquiv.trans_apply, Basis.equivFun_apply, Basis.repr_self,
      Finsupp.single_eq_pi_single, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rwa [e] at h

/-- The open solid torus `Circle × ℂ` in the coordinates `(Circle × ℝ) × ℝ`: the plane is read by
its real and imaginary parts. -/
def solidTorusDiffeomorph :
    (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯
      ((Circle × ℝ) × ℝ) where
  toFun x := ((x.1, x.2.re), x.2.im)
  invFun y := (y.1.1, ⟨y.1.2, y.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    (contMDiff_fst.prodMk (Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd)).prodMk
      (Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.contDiff
    exact (contMDiff_fst.comp contMDiff_fst).prodMk
      (h.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd))

/-- The coordinates of a point of the solid torus. -/
theorem solidTorusDiffeomorph_apply (x : Circle × ℂ) :
    solidTorusDiffeomorph x = ((x.1, x.2.re), x.2.im) :=
  rfl

/-- The coordinates of the solid torus preserve the orientations of the two parts of the library. -/
theorem preserves_solidTorusDiffeomorph :
    (Manifold.Orientation.ofOther Canon.SolidTorus.orientation).Preserves
      (thickenedOrientation annulusOrientation) solidTorusDiffeomorph := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofOther]
  intro y
  obtain ⟨x, rfl⟩ := Canon.SolidTorus.surjective_cover y
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coverSpace x
      (coverSpace.toContinuousLinearEquiv : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    coverSpace.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  refine Canon.PreservesOrientationAt.of_comp_right (o := Canon.SolidTorus.coverManifoldOrientation)
    (Canon.SolidTorus.preserves_orientation_cover x) ?_
    (solidTorusDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (Canon.SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  have e : solidTorusDiffeomorph ∘ Canon.SolidTorus.cover = Lens.solidCover 1 ∘ coverSpace := by
    funext x
    rw [comp_apply, comp_apply, Lens.solidCover_apply, coverSpace_apply, one_mul]
    rfl
  rw [e]
  refine Canon.PreservesOrientationAt.comp (o' := Canon.standardOrientation 3)
    ?_ ?_ ((Lens.contMDiff_solidCover 1).mdifferentiableAt (by simp)) hd.mdifferentiableAt
  · have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (Lens.preserves_solidCover one_pos)
    rw [Manifold.Orientation.toOther_euclidean] at h
    exact h _
  · show Canon.PreservesOrientation (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) coverSpace x).toLinearMap _ _
    rw [hd.mfderiv]
    exact preservesOrientation_coverSpace

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein modules of the open solid torus in the two parts of the library: links are thickened and read
in the coordinates `(Circle × ℝ) × ℝ`. -/
def solidTorusSkeinEquiv : Canon.SkeinModule Canon.SolidTorus.orientation R A ≃ₗ[R]
    SkeinModule (thickenedOrientation annulusOrientation) R A :=
  (skeinModuleEquiv (Manifold.Orientation.ofOther Canon.SolidTorus.orientation)
      Canon.SolidTorus.finrank_torus R A).trans
    (SkeinModule.mapEquiv solidTorusDiffeomorph preserves_solidTorusDiffeomorph)

/-! ### The torus -/

/-- The orientation of the torus of the second construction, read in the first. -/
theorem ofOther_torusOrientation :
    Manifold.Orientation.ofOther Canon.Skein.Torus.orientation = Surface.torusOrientation := by
  rw [← toOther_torusOrientation, Manifold.Orientation.ofOther_toOther]

/-- The identity of the torus preserves the orientations of the two parts of the library. -/
theorem preserves_torus_refl :
    (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation).Preserves Surface.torusOrientation
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞) := by
  rw [ofOther_torusOrientation]
  exact Manifold.Orientation.Preserves.id _

/-- The skein algebras of the torus in the two parts of the library: links are thickened. -/
def torusSkeinEquiv : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R]
    SkeinAlgebra Surface.torusOrientation R A :=
  (skeinAlgebraEquiv R A (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation)
      (by simp)).trans (SkeinAlgebra.mapAlgEquiv (Diffeomorph.refl _ _ _) preserves_torus_refl)

/-- The determinant of the matrix with rows `(-q, p)` and `(-b, a)` of a gluing. -/
theorem det_gluing (G : Canon.LensGluing) : -G.q * G.a - G.p * -G.b = 1 := by
  linarith [G.det_eq]

/-- The automorphism of the skein algebra of the torus given by the matrix of a gluing `G`, with
rows `(-q, p)` and `(-b, a)`. -/
def gluingAutomorphism (G : Canon.LensGluing) :
    SkeinAlgebra Surface.torusOrientation R A ≃ₐ[R] SkeinAlgebra Surface.torusOrientation R A :=
  SkeinAlgebra.mapAlgEquiv (Torus.linDiffeomorph (det_gluing G))
    (Surface.preserves_torusOrientation_linMap (by rw [det_gluing G]; exact one_pos))

/-- The thickened torus, its heights multiplied by a positive number, in the solid torus. -/
def scaledShell (G : Canon.LensGluing) (c : ℝ) (p : Canon.Torus × Canon.openUnitInterval) :
    (Circle × ℝ) × ℝ :=
  Lens.shell (Torus.linMap (-G.q) G.p (-G.b) G.a p.1, c * lineHeight p.2)

theorem scaledShell_half (G : Canon.LensGluing) :
    scaledShell G (1 / 2) = solidTorusDiffeomorph ∘ Canon.LensSpace.leftShell G := by
  funext p
  obtain ⟨⟨l, m⟩, s⟩ := p
  have hr : (Canon.SolidTorus.shellRadius s)⁻¹ = Real.exp (1 / 2 * lineHeight s) := by
    rw [Canon.SolidTorus.shellRadius_eq_exp s.2, ← Real.exp_neg, lineHeight,
      Real.log_div s.2.1.ne' (sub_pos.2 s.2.2).ne']
    congr 1
    ring
  have hm : (l ^ G.b * m ^ (-G.a) : Circle) = (l ^ (-G.b) * m ^ G.a)⁻¹ := by
    rw [mul_inv, zpow_neg, zpow_neg, inv_inv]
  rw [comp_apply, Canon.LensSpace.leftShell_eq]
  dsimp only
  rw [hr, hm, Circle.coe_inv_eq_conj]
  rw [solidTorusDiffeomorph_apply]
  simp only [scaledShell, Lens.shell, Torus.linMap, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.conj_re, Complex.conj_im, mul_neg]

/-- Multiplication by a positive number preserves the orientation of the line. -/
theorem preserves_const_mul {c : ℝ} (hc : 0 < c) :
    Manifold3.realLine.Preserves Manifold3.realLine (c * ·) := fun t => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : fderiv ℝ (c * ·) t = c • ContinuousLinearMap.id ℝ ℝ :=
    ((hasDerivAt_id t).const_mul c).hasFDerivAt.fderiv.trans (by ext; simp)
  rw [h]
  simpa [ContinuousLinearMap.det] using hc

/-- The thickened torus with stretched heights is smoothly mapped. -/
theorem contMDiff_scaledShell (G : Canon.LensGluing) :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × Canon.Torus × Canon.openUnitInterval => scaledShell G p.1 p.2 :=
  Lens.contMDiff_shell.comp <| ((Torus.contMDiff_linMap _ _ _ _).comp
    (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_fst.mul (contMDiff_lineHeight.comp (contMDiff_snd.comp contMDiff_snd)))

/-- The thickened torus with stretched heights is embedded. -/
theorem scaledShell_injective (G : Canon.LensGluing) {c : ℝ} (hc : 0 < c) :
    Injective (scaledShell G c) := fun p q h => by
  have h' := Prod.ext_iff.1 (Lens.injective_shell h)
  refine Prod.ext ((Torus.linDiffeomorph (det_gluing G)).injective h'.1) ?_
  rw [← unitHeight_lineHeight p.2, ← unitHeight_lineHeight q.2, mul_left_cancel₀ hc.ne' h'.2]

/-- The change of heights from the interval to the line preserves the orientations of the
thickened torus. -/
theorem preserves_fromThickening :
    (Manifold.Orientation.ofOther
      (Canon.Skein.thickeningOrientation Canon.Skein.Torus.orientation)).Preserves
        (thickenedOrientation Surface.torusOrientation) fromThickening := by
  have h := isOrientationPreserving_fromThickening Surface.torusOrientation
  rw [toOther_torusOrientation] at h
  exact (Manifold.Orientation.preserves_toOther_iff (Manifold.Orientation.ofOther
    (Canon.Skein.thickeningOrientation Canon.Skein.Torus.orientation)) _ _).1 h

/-- The thickened torus with stretched heights is mapped with its orientation. -/
theorem preserves_scaledShell (G : Canon.LensGluing) {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.ofOther
      (Canon.Skein.thickeningOrientation Canon.Skein.Torus.orientation)).Preserves
        (thickenedOrientation annulusOrientation) (scaledShell G c) := by
  have hl := (Torus.contMDiff_linMap (-G.q) G.p (-G.b) G.a).mdifferentiable (by simp)
  have hm : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c * ·) :=
    (contDiff_const.mul contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp)
  have h2 := (Surface.preserves_torusOrientation_linMap
    (show 0 < -G.q * G.a - G.p * -G.b by rw [det_gluing G]; exact one_pos)).prodMap
      (preserves_const_mul hc) hl hm
  have hf := contMDiff_fromThickening (I := (𝓡 1).prod (𝓡 1)) (F := Circle × Circle)
  intro p
  have hlm := (hl (fromThickening p).1).prodMap' (hm (fromThickening p).2)
  have hs := Lens.contMDiff_shell.mdifferentiableAt (by simp)
    (x := Prod.map (Torus.linMap (-G.q) G.p (-G.b) G.a) (c * ·) (fromThickening p))
  exact ((Lens.preserves_shell _).comp (h2 (fromThickening p)) hs hlm).comp
    (preserves_fromThickening p) (hs.comp _ hlm) (hf.mdifferentiableAt (by simp))

/-- The thickened torus of the second construction with its orientation, read in the first. -/
abbrev intervalOrientation : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
    (Canon.Torus × Canon.openUnitInterval) :=
  Manifold.Orientation.ofOther (Canon.Skein.thickeningOrientation Canon.Skein.Torus.orientation)

/-- The dimension of the thickened torus. -/
theorem finrank_thickTorus :
    finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
  simp

/-- The comparison of the skein algebras of the torus thickens links and changes heights. -/
theorem torusSkeinEquiv_apply (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    torusSkeinEquiv R A x = SkeinModule.map intervalOrientation
      (thickenedOrientation Surface.torusOrientation) R A fromThickening
        (skeinModuleEquiv intervalOrientation finrank_thickTorus R A x) := by
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (fromThickening : Canon.Torus × Canon.openUnitInterval → Canon.Torus × ℝ) :=
    contMDiff_fromThickening
  have ho := isOrientationPreserving_fromThickening
    (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation)
  have h := skeinModuleEquiv_map (o := intervalOrientation) (o' := thickenedOrientation
    (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation)) (A := A) finrank_thickTorus
    finrank_thickTorus hf fromThickening_injective ho x
  refine (congrArg (SkeinModule.map (thickenedOrientation
    (Manifold.Orientation.ofOther Canon.Skein.Torus.orientation))
    (thickenedOrientation Surface.torusOrientation) R A
    (Prod.map (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞) id)) h).trans ?_
  refine (LinearMap.congr_fun (SkeinModule.map_comp
    (contMDiff_prodMap_id (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).contMDiff)
    ((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).injective.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff (Diffeomorph.refl _ _ _).contMDiff preserves_torus_refl)
    hf fromThickening_injective ((Manifold.Orientation.preserves_toOther_iff
      intervalOrientation _ _).1 ho)) _).symm.trans ?_
  rfl

/-- Skeins of the first solid torus, in terms of skeins of the thickened torus. -/
theorem solidTorusSkeinEquiv_leftShellMap (G : Canon.LensGluing)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    solidTorusSkeinEquiv R A (Canon.LensSpace.leftShellMap G R A x) =
      SkeinModule.map intervalOrientation (thickenedOrientation annulusOrientation) R A
        (scaledShell G (1 / 2))
          (skeinModuleEquiv intervalOrientation finrank_thickTorus R A x) := by
  rw [scaledShell_half, SkeinModule.map_comp solidTorusDiffeomorph.contMDiff
    solidTorusDiffeomorph.injective preserves_solidTorusDiffeomorph
    Canon.LensSpace.contMDiff_leftShell Canon.LensSpace.leftShell_injective
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      Canon.LensSpace.isOrientationPreserving_leftShell)]
  exact congrArg (SkeinModule.map _ _ R A solidTorusDiffeomorph)
    (skeinModuleEquiv_map (o := intervalOrientation) finrank_thickTorus
      Canon.SolidTorus.finrank_torus _ _ _ x)

/-- The gluing epimorphism after the automorphism of a gluing, in terms of skeins of the thickened
torus. -/
theorem gluingEpimorphism_gluingAutomorphism (G : Canon.LensGluing)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    gluingEpimorphism R A (gluingAutomorphism R A G (torusSkeinEquiv R A x)) =
      SkeinModule.map intervalOrientation (thickenedOrientation annulusOrientation) R A
        (scaledShell G 1) (skeinModuleEquiv intervalOrientation finrank_thickTorus R A x) := by
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (fromThickening : Canon.Torus × Canon.openUnitInterval → Canon.Torus × ℝ) :=
    contMDiff_fromThickening
  have e : scaledShell G 1 = Lens.shell ∘ (Prod.map (Torus.linDiffeomorph (det_gluing G)) id ∘
      fromThickening) := by
    funext p
    rw [scaledShell, one_mul]
    rfl
  have hφ := Surface.preserves_torusOrientation_linMap
    (show 0 < -G.q * G.a - G.p * -G.b by rw [det_gluing G]; exact one_pos)
  have hc := contMDiff_prodMap_id (Torus.linDiffeomorph (det_gluing G)).contMDiff
  have ho := preserves_prodMap_id_of_contMDiff
    (Torus.linDiffeomorph (det_gluing G)).contMDiff hφ
  have hi := (Torus.linDiffeomorph (det_gluing G)).injective.prodMap (injective_id (α := ℝ))
  rw [torusSkeinEquiv_apply, e, SkeinModule.map_comp Lens.contMDiff_shell Lens.injective_shell
    Lens.preserves_shell (hc.comp hf) (hi.comp fromThickening_injective) (fun p => (ho _).comp
      (preserves_fromThickening p) (hc.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))),
    SkeinModule.map_comp hc hi ho hf fromThickening_injective preserves_fromThickening]
  rfl

/-- **Skeins of the Heegaard torus of a lens space in its first solid torus** are given by the
gluing epimorphism, after the automorphism of the torus by the matrix of the gluing. -/
theorem leftShellMap_eq_gluingEpimorphism (G : Canon.LensGluing)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    solidTorusSkeinEquiv R A (Canon.LensSpace.leftShellMap G R A x) =
      gluingEpimorphism R A (gluingAutomorphism R A G (torusSkeinEquiv R A x)) := by
  rw [solidTorusSkeinEquiv_leftShellMap, gluingEpimorphism_gluingAutomorphism]
  have hG := (contMDiff_scaledShell G).comp (((contMDiff_const (c := (1 : ℝ))).sub
    (contMDiff_fst.div_const 2)).prodMk contMDiff_snd)
  have h := SkeinModule.map_eq_of_family (R := R) (A := A) (o := intervalOrientation)
    (o' := thickenedOrientation annulusOrientation) (G := fun u => scaledShell G (1 - u / 2)) hG
    (fun u hu => scaledShell_injective G (by linarith [hu.2]))
    (fun u hu => preserves_scaledShell G (by linarith [hu.2]))
  rw [show (1 : ℝ) - 0 / 2 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  rw [h]

/-- The automorphism of a gluing with the identity matrix is the identity. -/
theorem gluingAutomorphism_standard (x : SkeinAlgebra Surface.torusOrientation R A) :
    gluingAutomorphism R A ⟨1, 0, 0, -1, by norm_num⟩ x = x := by
  have h : Prod.map (Torus.linMap 1 0 0 1) (id : ℝ → ℝ) = id := by
    rw [Torus.linMap_one, Prod.map_id]
  exact (LinearMap.congr_fun (congrArg (SkeinModule.map _ _ R A) h) x).trans
    (LinearMap.congr_fun SkeinModule.map_id x)

/-- For the gluing with `a = 1`, `p = b = 0` and `q = -1` the map is the gluing epimorphism. -/
theorem leftShellMap_standard (x : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A) :
    solidTorusSkeinEquiv R A (Canon.LensSpace.leftShellMap ⟨1, 0, 0, -1, by norm_num⟩ R A x) =
      gluingEpimorphism R A (torusSkeinEquiv R A x) := by
  rw [leftShellMap_eq_gluingEpimorphism, gluingAutomorphism_standard]

end Published2.Links.GluingEpimorphism
