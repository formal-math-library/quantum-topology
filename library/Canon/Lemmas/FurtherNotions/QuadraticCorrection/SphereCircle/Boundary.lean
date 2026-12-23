/-
The boundary of the product of the 2-sphere and the disc.
-/
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.OrientedBoundaryGerms
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Filling
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The boundary of `S² × D²`

With the orientation of `ℝ⁴` the product `S² × D²` has the oriented boundary `S² × S¹`, with the
product orientation.

## Main definitions

* `FurtherNotions.SphereDisc.boundaryIncl`: the inclusion of `S² × S¹`.

## Main results

* `FurtherNotions.SphereDisc.isBoundary`: it is the oriented boundary.
-/

open Metric Set Function Module BordismB Kirby Kirby.UnknotZeroTrace
open FloerAnalysis.FlatHalfSpace (imagPart)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The points of the circle lie in the closed disc. -/
theorem norm_toPlane_circle (z : Circle) : ‖toPlane z‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_toPlane_sq, Circle.norm_coe,
    one_pow]

/-- The inclusion of the circle in the disc is smooth. -/
theorem contMDiff_circle_toDisc :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ fun z : Circle => toDisc (toPlane z) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine Manifold.contMDiffAt_of_eventually_comp_eq (Manifold.isLocalDiffeomorph_circleExp t)
    (b := fun s => toDisc (toPlane (Circle.exp s))) ?_ (.of_forall fun _ => rfl)
  rw [← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_toDisc_comp (ContDiff.contDiffAt ?_)
    (fun s _ => (norm_toPlane_circle _).le) (mem_univ _)
  refine contDiff_toPlane.comp ?_
  simp only [Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The product of the 2-sphere and the circle, the boundary of `S² × D²`. -/
def boundaryIncl : C(SphereCircle.Carrier, Filling) where
  toFun p := toFilling ((SphereCircle.prod p).1, toDisc (toPlane (SphereCircle.prod p).2))
  continuous_toFun := toFilling.continuous.comp
    ((continuous_fst.prodMk (contMDiff_circle_toDisc.continuous.comp continuous_snd)).comp
      SphereCircle.prod.continuous)

/-- The inclusion is smooth. -/
theorem contMDiff_boundaryIncl : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ boundaryIncl :=
  toFilling.contMDiff.comp ((contMDiff_fst.prodMk (contMDiff_circle_toDisc.comp contMDiff_snd)).comp
    SphereCircle.prod.contMDiff)

/-- The place of a boundary point. -/
theorem place_boundaryIncl (p : SphereCircle.Carrier) :
    place (boundaryIncl p) =
      placeVec ((SphereCircle.prod p).1.1, toPlane (SphereCircle.prod p).2) := by
  show placeVec (coords (toFilling.symm (toFilling _))) = _
  rw [toFilling.symm_apply_apply, coords, val_toDisc (norm_toPlane_circle _).le]

/-- The inclusion is injective. -/
theorem boundaryIncl_injective : Injective boundaryIncl := by
  intro p q h
  have h1 := toFilling.injective h
  have h2 := congrArg (fun x : Space => x.2.val) h1
  simp only [val_toDisc (norm_toPlane_circle _).le] at h2
  have h3 : (SphereCircle.prod p).2 = (SphereCircle.prod q).2 :=
    Circle.ext (Complex.ext (congrArg (fun v : R2 => v 0) h2) (congrArg (fun v : R2 => v 1) h2))
  have h4 : (SphereCircle.prod p).1 = (SphereCircle.prod q).1 :=
    congrArg (fun x : Space => x.1) h1
  exact SphereCircle.prod.injective (Prod.ext h4 h3)

/-- Its image is the boundary. -/
theorem range_boundaryIncl : range boundaryIncl = (𝓡∂ 4).boundary Filling := by
  rw [← toFilling.image_boundary (by simp), ModelWithCorners.boundary_of_boundaryless_left]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨_, ⟨mem_univ _, (Disc.norm_val_eq_one_iff _).1 ?_⟩, rfl⟩
    rw [val_toDisc (norm_toPlane_circle _).le, norm_toPlane_circle]
  · rintro ⟨⟨y, d⟩, ⟨-, hd⟩, rfl⟩
    have h : toPlane ⟨d.val 0, d.val 1⟩ = d.val := by
      ext i
      fin_cases i <;> rfl
    have hz : ‖(⟨d.val 0, d.val 1⟩ : ℂ)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_toPlane_sq, h,
        (Disc.norm_val_eq_one_iff _).2 hd, one_pow]
    refine ⟨SphereCircle.prod.symm (y, ⟨_, mem_sphere_zero_iff_norm.2 hz⟩), ?_⟩
    show toFilling _ = _
    rw [SphereCircle.prod.apply_symm_apply]
    refine congrArg toFilling (Prod.ext rfl (Disc.ext ?_))
    show (toDisc (toPlane ⟨d.val 0, d.val 1⟩)).val = _
    rw [h, val_toDisc d.norm_val_le]

/-! ### The product across the boundary -/

/-- A function on `ℝ⁴` that is zero on the boundary and positive inside. -/
def depth (x : R4) : ℝ :=
  16 * ‖imagPart x‖ ^ 2 - ((x 0 - 2) ^ 2 + ‖imagPart x‖ ^ 2 + 3) ^ 2

/-- The function is differentiable. -/
theorem differentiable_depth : Differentiable ℝ depth := by
  have h1 : Differentiable ℝ fun x : R4 => ‖imagPart x‖ ^ 2 := imagPart.differentiable.norm_sq ℝ
  have h2 : Differentiable ℝ fun x : R4 => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiable
  exact (h1.const_mul 16).sub ((((h2.sub_const 2).pow 2).add h1).add_const 3 |>.pow 2)

/-- Its value at a point of `S² × ℝ²`. -/
theorem depth_placeVec {y : R3} (hy : ‖y‖ = 1) (v : R2) : depth (placeVec (y, v)) =
    (1 - ‖v‖ ^ 2) * (4 * (2 + v 1) + v 0 ^ 2 + (2 + v 1) ^ 2 + 3) := by
  rw [depth, imagPart_placeVec, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    show placeVec (y, v) 0 = 2 + v 0 from rfl]
  ring

/-- It is not negative on `S² × D²`. -/
theorem depth_place_nonneg (x : Filling) : 0 ≤ depth (place x) := by
  let p := toFilling.symm x
  have h1 := pow_le_one₀ (n := 2) (norm_nonneg _) (Disc.norm_val_le p.2)
  have h2 := (norm_imagPart_place p).2
  show 0 ≤ depth (placeVec (p.1.1, p.2.val))
  rw [depth_placeVec (mem_sphere_zero_iff_norm.1 p.1.2)]
  exact mul_nonneg (by linarith) (by positivity)

/-- It is zero on the boundary. -/
theorem depth_place_boundaryIncl (p : SphereCircle.Carrier) :
    depth (place (boundaryIncl p)) = 0 := by
  rw [place_boundaryIncl, depth_placeVec (mem_sphere_zero_iff_norm.1 (SphereCircle.prod p).1.2),
    norm_toPlane_circle, one_pow, sub_self, zero_mul]

/-- The function decreases along the outward radii of the disc. -/
theorem exists_hasDerivAt_depth {y : R3} (hy : ‖y‖ = 1) {v : R2} (hv : ‖v‖ = 1) :
    ∃ d < 0, HasDerivAt (fun t : ℝ => depth (placeVec (y, (1 + t) • v))) d 0 := by
  let K : ℝ → ℝ := fun t =>
    4 * (2 + (1 + t) * v 1) + ((1 + t) * v 0) ^ 2 + (2 + (1 + t) * v 1) ^ 2 + 3
  have hK : DifferentiableAt ℝ K 0 := by fun_prop
  have hfun : ∀ t : ℝ, depth (placeVec (y, (1 + t) • v)) = (1 - (1 + t) ^ 2) * K t := fun t => by
    rw [depth_placeVec hy, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hd : HasDerivAt (fun t : ℝ => 1 - (1 + t) ^ 2) (-2) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_sub 1).congr_deriv ?_
    norm_num
  have h1 : -1 ≤ v 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [sq_nonneg (v 0)]
  have h0 : 0 < K 0 := by
    simp only [K]
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 + v 1)]
  refine ⟨-2 * K 0, by linarith, ?_⟩
  simp only [hfun]
  refine (hd.mul hK.hasDerivAt).congr_deriv ?_
  norm_num

/-- The product of the line and `S² × S¹` as a map of vector spaces. -/
def germVec (q : ℝ × R3 × ℂ) : R4 :=
  placeVec (q.2.1, (1 + q.1) • toPlane q.2.2)

/-- It is smooth. -/
theorem contDiff_germVec : ContDiff ℝ ∞ germVec :=
  contDiff_placeVec.comp ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_const.add contDiff_fst).smul
      (contDiff_toPlane.comp (contDiff_snd.comp contDiff_snd))))

/-- Its derivative at the boundary. -/
theorem fderiv_germVec (y : R3) (z : ℂ) (r : ℝ) (u : R3) (c : ℂ) :
    fderiv ℝ germVec (0, y, z) (r, u, c) =
      !₂[r * z.re + c.re, (r * z.im + c.im) * y 0 + (2 + z.im) * u 0,
        (r * z.im + c.im) * y 1 + (2 + z.im) * u 1,
        (r * z.im + c.im) * y 2 + (2 + z.im) * u 2] := by
  have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), y, z) + s • (r, u, c)) (r, u, c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r, u, c)).const_add ((0 : ℝ), y, z)
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
    simpa using (contDiff_germVec.differentiable (by simp) ((0 : ℝ), y, z)).hasFDerivAt) hline
  have hi : ∀ i, HasDerivAt (fun s : ℝ => germVec (((0 : ℝ), y, z) + s • (r, u, c)) i)
      (fderiv ℝ germVec (0, y, z) (r, u, c) i) 0 := fun i =>
    (EuclideanSpace.proj i : R4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have aff : ∀ p q : ℝ, HasDerivAt (fun s : ℝ => p + s * q) q 0 := fun p q => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have hk : ∀ k : Fin 3, fderiv ℝ germVec (0, y, z) (r, u, c) k.succ =
      (r * z.im + c.im) * y k + (2 + z.im) * u k := fun k => by
    refine (hi k.succ).unique ((((((aff 1 r).mul (aff z.im c.im)).const_add 2).mul
      (aff (y k) (u k))).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by simp))
    fin_cases k <;> simp [germVec, placeVec, toPlane]
  ext i
  fin_cases i
  · refine (hi 0).unique (((((aff 1 r).mul (aff z.re c.re)).const_add 2).congr_of_eventuallyEq
      (.of_forall fun s => ?_)).congr_deriv (by simp))
    simp [germVec, placeVec, toPlane]
  · exact hk 0
  · exact hk 1
  · exact hk 2

/-- The determinant of its derivative on a frame. -/
theorem det_germVec (y : R3) (z : ℂ) (u : Fin 2 → R3) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun j => fderiv ℝ germVec (0, y, z)
      ((![(1, 0, 0), (0, u 0, 0), (0, u 1, 0), (0, 0, Complex.I * z)] : Fin 4 → ℝ × R3 × ℂ) j)) =
      ‖z‖ ^ 2 * (2 + z.im) ^ 2 *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Fin.cons y u) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Basis.det_apply, Basis.det_apply,
    Matrix.det_fin_three, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, fderiv_germVec,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
    show (Fin.cons y u : Fin 3 → R3) 2 = u 1 from rfl]
  ring

/-- The product of the line and `S² × S¹`, near the boundary. -/
def germ (p : ℝ × (sphere (0 : R3) 1 × Circle)) : R4 := germVec (p.1, p.2.1.1, p.2.2)

/-- Its differential. -/
theorem hasMFDerivAt_germ (q : sphere (0 : R3) 1 × Circle) :
    ∃ D : TangentSpace (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) ((0 : ℝ), q) →L[ℝ] R4,
      HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓡 4) germ (0, q) D ∧
      ∀ (r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c : EuclideanSpace ℝ (Fin 1)),
        D (r, u, c) = fderiv ℝ germVec (0, q.1.1, q.2)
          (r, mfderiv (𝓡 2) 𝓘(ℝ, R3) (Subtype.val : sphere (0 : R3) 1 → R3) q.1 u,
            mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) q.2 c) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let P := ℝ × (sphere (0 : R3) 1 × Circle)
  let I := 𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))
  let p₀ : P := (0, q)
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun p : P => p.1) p₀ _ := hasMFDerivAt_fst p₀
  have h2 : HasMFDerivAt I 𝓘(ℝ, R3) (fun p : P => p.2.1.1) p₀ _ :=
    ((contMDiff_coe_sphere (E := R3) (n := 2) (m := ∞)).mdifferentiableAt (x := q.1)
      (by simp)).hasMFDerivAt.comp p₀ ((hasMFDerivAt_fst q).comp p₀ (hasMFDerivAt_snd p₀))
  have h3 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun p : P => (p.2.2 : ℂ)) p₀ _ :=
    ((Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt (x := q.2)
      one_ne_zero).hasMFDerivAt.comp p₀ ((hasMFDerivAt_snd q).comp p₀ (hasMFDerivAt_snd p₀))
  have h4 : HasMFDerivAt I 𝓘(ℝ, ℝ × R3 × ℂ) (fun p : P => (p.1, p.2.1.1, (p.2.2 : ℂ))) p₀ _ :=
    ⟨h1.1.prodMk (h2.1.prodMk h3.1), h1.2.prodMk (h2.2.prodMk h3.2)⟩
  have h5 := (contDiff_germVec.differentiable (by simp)
    ((0 : ℝ), q.1.1, (q.2 : ℂ))).hasFDerivAt.hasMFDerivAt.comp p₀ h4
  exact ⟨_, h5, fun r u c => rfl⟩

/-- The product preserves orientation at the boundary. -/
theorem preservesAt_germ (q : sphere (0 : R3) 1 × Circle) :
    (Manifold.lineOrientation.prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)).PreservesAt
        (Manifold.Orientation.euclidean 4) germ (0, q) := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by omega⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) q.1) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation
      ((Manifold.sphereOrientation 2).toFun q.1)
  have hb : b.orientation = (Manifold.sphereOrientation 2).toFun q.1 :=
    Basis.orientation_adjustToOrientation _ _
  let c := (Surface.circleFrame q.2).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  obtain ⟨B₂, hB₂, hb1, hb2⟩ := Manifold.Orientation.exists_basis_prod
    (Manifold.sphereOrientation 2) Surface.circleOrientation q.1 q.2 b hb c rfl
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  obtain ⟨B, hB, hB1, hB2⟩ := Manifold.Orientation.exists_basis_prod Manifold.lineOrientation
    ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (0 : ℝ) q e rfl B₂ hB₂
  have hdim : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
  rw [Manifold.Orientation.preservesAt_euclidean_iff_det_pos hdim B hB]
  obtain ⟨D, hD, hDv⟩ := hasMFDerivAt_germ q
  have hpos := (Manifold.basis_orientation_eq_sphereOrientation_iff 2 q.1 b).1 hb
  let u : Fin 2 → R3 := fun j => mvfderiv (𝓡 2) (Subtype.val : sphere (0 : R3) 1 → R3) q.1
    (b (finCongr finrank_euclideanSpace_fin.symm j))
  let v : Fin 4 → ℝ × R3 × ℂ := ![(1, 0, 0), (0, u 0, 0), (0, u 1, 0), (0, 0, Complex.I * q.2)]
  have hv : ∀ j : Fin 4, (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓡 4) germ (0, q)
      (B (Fin.cast hdim.symm j)) : R4) = fderiv ℝ germVec (0, q.1.1, q.2) (v j) := by
    intro j
    rw [hD.mfderiv]
    have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have e1 : ∀ i, e i = 1 := fun i => by simp [e]
    have hc : ∀ i, c i = Surface.circleTangent q.2 := fun i =>
      (Basis.reindex_apply _ _ _).trans (Surface.circleFrame_apply _ _)
    have hu : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (j : Fin 4), (j : ℕ) = 1 + i →
        B (Fin.cast hdim.symm j) = (0, b i, 0) := fun i j hj =>
      (hB2 ⟨i, by simp; omega⟩ _ (by simp [hj])).trans (Prod.ext rfl (hb1 i _ rfl))
    fin_cases j
    · exact (congrArg D (hB1 ⟨0, by simp⟩ _ rfl)).trans ((hDv _ 0 0).trans
        (congrArg _ (Prod.ext (e1 _) (Prod.ext (map_zero _) (map_zero _)))))
    · exact (congrArg D (hu ⟨0, by omega⟩ 1 rfl)).trans ((hDv 0 _ 0).trans
        (congrArg _ (Prod.ext rfl (Prod.ext rfl (map_zero _)))))
    · exact (congrArg D (hu ⟨1, by omega⟩ 2 rfl)).trans ((hDv 0 _ 0).trans
        (congrArg _ (Prod.ext rfl (Prod.ext rfl (map_zero _)))))
    · have h3 : B (Fin.cast hdim.symm 3) = (0, 0, Surface.circleTangent q.2) :=
        (hB2 ⟨2, by simp⟩ _ (by simp)).trans
          (Prod.ext rfl ((hb2 ⟨0, by omega⟩ _ (by simp)).trans (Prod.ext rfl (hc _))))
      exact (congrArg D h3).trans ((hDv 0 0 _).trans (congrArg _
        (Prod.ext rfl (Prod.ext (map_zero _) (Surface.mfderiv_coe_circleTangent _)))))
  have h0 : 0 < 2 + (q.2 : ℂ).im := by
    have h := (abs_le.1 (Complex.abs_im_le_norm (q.2 : ℂ))).1
    rw [Circle.norm_coe] at h
    linarith
  rw [show (fun j : Fin 4 => (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓡 4) germ (0, q)
    (B (Fin.cast hdim.symm j)) : R4)) = _ from funext hv, det_germVec]
  exact mul_pos (mul_pos (by simp) (pow_pos h0 2)) hpos

/-- **The product of the 2-sphere and the circle is the oriented boundary** of `S² × D²`. -/
theorem isBoundary :
    SphereCircle.manifold.orientation.IsBoundary boundaryIncl orientation := by
  let M := SphereCircle.manifold
  let E : ℝ × M.carrier → R4 := germ ∘ Prod.map id SphereCircle.prod
  have : IsManifold (𝓡∂ (3 + 1)) ∞ Filling := inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Filling)
  have hn : ∀ x : M.carrier, ‖(SphereCircle.prod x).1.1‖ = 1 := fun x =>
    mem_sphere_zero_iff_norm.1 (SphereCircle.prod x).1.2
  have hg : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (𝓡 4) germ (0, q) := fun q =>
    (hasMFDerivAt_germ q).choose_spec.1.mdifferentiableAt
  have hp : ∀ x : M.carrier,
      MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) SphereCircle.prod x := fun x =>
    SphereCircle.prod.contMDiff.mdifferentiableAt (by simp)
  have hm : ∀ x : M.carrier, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (Prod.map (id : ℝ → ℝ) SphereCircle.prod)
        ((0 : ℝ), x) := fun x => mdifferentiableAt_id.prodMap (hp x)
  have ho : ∀ x : M.carrier, (Manifold.lineOrientation.prod M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 4) E (0, x) := fun x =>
    Manifold.Orientation.PreservesAt.comp (x := ((0 : ℝ), x)) (preservesAt_germ _)
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (SphereCircle.preserves_prod x) mdifferentiableAt_id (hp x)) (hg _) (hm x)
  refine Manifold.Orientation.IsBoundary.of_productGerms (H := depth) _ mfderiv_place_bijective
    differentiable_depth.mdifferentiable depth_place_nonneg (contMDiff_boundaryIncl.of_le (by simp))
    (boundaryIncl.continuous.isClosedEmbedding boundaryIncl_injective).isEmbedding
    range_boundaryIncl depth_place_boundaryIncl (oN := M.orientation) fun x =>
      ⟨x, id, E, rfl, mdifferentiableAt_id,
        Manifold.Orientation.preservesAt_id _ _, MDifferentiableAt.comp (0, x) (hg _) (hm x),
        .of_forall fun p => ?_, ho x, ?_⟩
  · show placeVec (_, (1 + (0 : ℝ)) • _) = place (boundaryIncl p)
    rw [place_boundaryIncl, add_zero, one_smul]
    rfl
  · exact exists_hasDerivAt_depth (y := (SphereCircle.prod x).1.1)
      (v := toPlane (SphereCircle.prod x).2) (hn x) (norm_toPlane_circle _)

end FurtherNotions.SphereDisc

end
