/-
A positively oriented copy of Euclidean 3-space in the 3-sphere that carries a knot to an
isotopic one.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.Sphere
import Canon.Knot.TripleProduct
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeCone

/-!
# A positive chart of the 3-sphere around a knot

If a link `K` of the 3-sphere is isotopic to the image of a link `k` of `ℝ³`, there is an open
embedding `ι` of `ℝ³` into the sphere with `ι ∘ k = K`, smooth into `ℝ⁴`, whose frames
`(ι x, ∂₁ι, ∂₂ι, ∂₃ι)` are positive, and which carries linking numbers in `ℝ³` to linking numbers
in the sphere: the inverse stereographic projection followed by the end of an isotopy of the
sphere.

## Main results

* `Knot.det_frame_ne_zero`, `Knot.det_frame_eq_mul_tripleProduct`: frames of maps to the sphere.
* `Knot.injective_fderiv_coe_diffeomorph_stereoInv`: a diffeomorphism after the inverse
  stereographic projection is an immersion.
* `Knot.exists_positive_chart_of_isotopicB_toSphere`: the chart.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set

namespace Knot

variable {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} {x : EuclideanSpace ℝ (Fin 3)}

/-- The frame of an immersion into the unit sphere, with the position first, is independent. -/
theorem det_frame_ne_zero (hsph : ∀ y, ‖f y‖ = 1) (hd : DifferentiableAt ℝ f x)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    (Matrix.of ![(f x).ofLp, (fderiv ℝ f x (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ f x (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ f x (EuclideanSpace.single 2 1)).ofLp]).det ≠ 0 := by
  intro hdet
  rw [← Matrix.exists_vecMul_eq_zero_iff] at hdet
  obtain ⟨c, hc, hcM⟩ := hdet
  set D := fderiv ℝ f x with hD
  have hsum : c 0 • f x + D (!₂[c 1, c 2, c 3]) = 0 := by
    have hv : (!₂[c 1, c 2, c 3] : EuclideanSpace ℝ (Fin 3)) =
        c 1 • EuclideanSpace.single 0 1 + c 2 • EuclideanSpace.single 1 1 +
          c 3 • EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
    ext j
    have hj := congrFun hcM j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply] at hj
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    simpa [add_assoc] using hj
  have horth : ∀ v, ⟪f x, D v⟫ = 0 := fun v => by
    have h1 : (fun y => ⟪f y, f y⟫) = fun _ => (1 : ℝ) := by
      funext y
      rw [real_inner_self_eq_norm_sq, hsph, one_pow]
    have h2 := fderiv_inner_apply ℝ hd hd v
    rw [h1, fderiv_const_apply, real_inner_comm] at h2
    simp only [zero_apply] at h2
    rw [hD]
    linarith [real_inner_comm (f x) (fderiv ℝ f x v)]
  have h0 : c 0 = 0 := by
    have h := congrArg (fun u => ⟪f x, u⟫) hsum
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at h
    rw [horth, real_inner_self_eq_norm_sq, hsph] at h
    simpa using h
  rw [h0, zero_smul, zero_add] at hsum
  have hz := hinj (hsum.trans (map_zero D).symm)
  refine hc (funext fun i => ?_)
  fin_cases i
  · exact h0
  · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hz
  · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) hz
  · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hz

/-- The frame of three vectors carried by the derivative is the frame of the coordinate vectors
times their triple product. -/
theorem det_frame_eq_mul_tripleProduct (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x u v w : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![(f x).ofLp, (fderiv ℝ f x u).ofLp, (fderiv ℝ f x v).ofLp,
      (fderiv ℝ f x w).ofLp]).det =
      (Matrix.of ![(f x).ofLp, (fderiv ℝ f x (EuclideanSpace.single 0 1)).ofLp,
        (fderiv ℝ f x (EuclideanSpace.single 1 1)).ofLp,
        (fderiv ℝ f x (EuclideanSpace.single 2 1)).ofLp]).det * tripleProduct u v w := by
  have hdec : ∀ z : EuclideanSpace ℝ (Fin 3), fderiv ℝ f x z =
      z 0 • fderiv ℝ f x (EuclideanSpace.single 0 1) +
        z 1 • fderiv ℝ f x (EuclideanSpace.single 1 1) +
        z 2 • fderiv ℝ f x (EuclideanSpace.single 2 1) := fun z => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 0, u 0, u 1, u 2; 0, v 0, v 1, v 2; 0, w 0, w 1, w 2]
  have hA : Matrix.of ![(f x).ofLp, (fderiv ℝ f x u).ofLp, (fderiv ℝ f x v).ofLp,
      (fderiv ℝ f x w).ofLp] = A * Matrix.of ![(f x).ofLp,
        (fderiv ℝ f x (EuclideanSpace.single 0 1)).ofLp,
        (fderiv ℝ f x (EuclideanSpace.single 1 1)).ofLp,
        (fderiv ℝ f x (EuclideanSpace.single 2 1)).ofLp] := by
    ext i j
    rw [hdec u, hdec v, hdec w]
    fin_cases i <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : A.det = tripleProduct u v w := by
    rw [Matrix.det_succ_row_zero]
    simp [A, Fin.sum_univ_four, Matrix.det_fin_three, tripleProduct]
  rw [hA, Matrix.det_mul, hdet, mul_comm]

/-- A diffeomorphism of the sphere after the inverse stereographic projection is an immersion
into `ℝ⁴`. -/
theorem injective_fderiv_coe_diffeomorph_stereoInv
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective
      (fderiv ℝ (fun y => (Φ (stereoInv y) : EuclideanSpace ℝ (Fin 4))) x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) stereoInv x :=
    contMDiff_stereoInv.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) Φ (stereoInv x) :=
    Φ.contMDiff.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (Φ (stereoInv x)) := (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  intro v w hvw
  refine mfderiv_stereoInv_injective x
    ((Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
      (injective_mvfderiv_subtypeVal_sphere (Φ (stereoInv x)) ?_))
  have h4 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val ∘ (Φ ∘ stereoInv)) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (Φ (stereoInv x))).comp
        ((mfderiv (𝓡 3) (𝓡 3) Φ (stereoInv x)).comp
          (mfderiv (𝓡 3) (𝓡 3) stereoInv x)) := by
    rw [mfderiv_comp x h3 (h2.comp x h1), mfderiv_comp x h2 h1]
    rfl
  have h5 : fderiv ℝ (Subtype.val ∘ (Φ ∘ stereoInv)) x v =
      fderiv ℝ (Subtype.val ∘ (Φ ∘ stereoInv)) x w := hvw
  rw [← mfderiv_eq_fderiv, h4] at h5
  exact h5

/-- The frame of the inverse stereographic projection at the origin is positive. -/
theorem det_frame_stereoInv_zero :
    0 < (Matrix.of ![(stereoInv (0 : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) 0
        (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) 0
        (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) 0
        (EuclideanSpace.single 2 1)).ofLp]).det := by
  have hder : ∀ i : Fin 3, fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) 0
      (EuclideanSpace.single i 1) = EuclideanSpace.single i.castSucc 2 := fun i => by
    have hd : DifferentiableAt ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        ((0 : ℝ) • EuclideanSpace.single i 1) :=
      (contDiff_coe_stereoInv.differentiable (by simp)) _
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).deriv
    simp only [zero_smul, one_smul] at h1
    rw [← h1]
    refine HasDerivAt.deriv ?_
    have hnum : HasDerivAt (fun t : ℝ => stereoVec (t • EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i.castSucc (2 : ℝ)) 0 := by
      have hform : (fun t : ℝ => stereoVec (t • EuclideanSpace.single i (1 : ℝ))) = fun t : ℝ =>
          (2 * t) • EuclideanSpace.single i.castSucc (1 : ℝ) +
            (t ^ 2 - 1) • EuclideanSpace.single 3 (1 : ℝ) := by
        funext t
        ext j
        fin_cases i <;> fin_cases j <;> simp [stereoVec, norm_smul]
      rw [hform]
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const
        (EuclideanSpace.single i.castSucc (1 : ℝ))).add
        ((((hasDerivAt_id (0 : ℝ)).pow 2).sub_const 1).smul_const
          (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
      refine h2.congr_deriv ?_
      ext j
      simp
    have hinv : HasDerivAt (fun t : ℝ => (t ^ 2 + 1)⁻¹) 0 0 := by
      have h2 := (((hasDerivAt_id (0 : ℝ)).pow 2).add_const 1).inv (by norm_num)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq, mul_zero, mul_one,
        neg_zero, zero_div] at h2
      exact h2
    have h3 := hinv.smul hnum
    simp only [zero_smul, add_zero] at h3
    refine (h3.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [Function.comp_apply, stereoInv_coe, norm_smul]
  rw [hder, hder, hder, stereoInv_zero, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- **A positive chart around a knot.**  If the link `K` of the 3-sphere is isotopic to the image
of the link `k` of `ℝ³`, an open embedding `ι` of `ℝ³` into the sphere, smooth into `ℝ⁴` and with
positive frames, carries `k` to `K`, and linking numbers of `ℝ³` to those of the sphere. -/
theorem exists_positive_chart_of_isotopicB_toSphere {n : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : K.IsotopicB k.toSphere) :
    ∃ ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsOpenEmbedding ι ∧
      ContDiff ℝ ∞ (fun x => (ι x : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ x, Function.Injective (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x)) ∧
      (∀ i t, ι (k i t) = K i t) ∧
      (∀ x, 0 < (Matrix.of ![(ι x : EuclideanSpace ℝ (Fin 4)).ofLp,
        (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 0 1)).ofLp,
        (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 1 1)).ofLp,
        (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x
          (EuclideanSpace.single 2 1)).ofLp]).det) ∧
      ∀ {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m), (∀ i t, L i t = ι (k' i t)) →
          ∀ i j, L.sphereLinkingNumber i j = k'.linkingNumber i j := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.symm.exists_diffeomorph_family_sphere
  have hc : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (ψ q.1 (stereoInv q.2) : EuclideanSpace ℝ (Fin 4))) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (ψ q.1 (stereoInv q.2) : EuclideanSpace ℝ (Fin 4))) :=
      contMDiff_coe_sphere.comp (hψ.comp
        (contMDiff_fst.prodMk (contMDiff_stereoInv.comp contMDiff_snd)))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact contMDiff_iff_contDiff.mp h1
  let c : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun s x => (ψ s (stereoInv x) : EuclideanSpace ℝ (Fin 4))
  have hcs : ∀ s, ContDiff ℝ ∞ (c s) := fun s => hc.comp (contDiff_const.prodMk contDiff_id)
  have hinj : ∀ s x, Function.Injective (fderiv ℝ (c s) x) := fun s =>
    injective_fderiv_coe_diffeomorph_stereoInv (ψ s)
  let δ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun q =>
    (Matrix.of ![(c q.1 q.2).ofLp, (fderiv ℝ (c q.1) q.2 (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (c q.1) q.2 (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (c q.1) q.2 (EuclideanSpace.single 2 1)).ofLp]).det
  have hne : ∀ q, δ q ≠ 0 := fun q => det_frame_ne_zero (fun y => norm_eq_of_mem_sphere _)
    ((hcs q.1).differentiable (by simp) _) (hinj _ _)
  have hD : ∀ v, Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (c q.1) q.2 v := by
    intro v
    have h1 : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (c q.1) q.2 v) = fun q =>
        fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => c q.1 q.2) q (0, v) := by
      funext q
      have h0 : HasFDerivAt (fun y => (q.1, y))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) q.2 :=
        hasFDerivAt_prodMk_right q.1 q.2
      have h2 := ((hc.differentiable (by simp) q).hasFDerivAt.comp q.2 h0).fderiv
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A v) h2
    rw [h1]
    exact (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hδ : Continuous δ := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ j).comp hc.continuous
    all_goals exact (PiLp.continuous_apply 2 _ j).comp (hD _)
  have h00 : 0 < δ (0, 0) := by
    have h0 : c 0 = fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4)) := by
      funext y
      simp [c, hψ0]
    show 0 < (Matrix.of ![_, _, _, _]).det
    rw [h0]
    exact det_frame_stereoInv_zero
  have hpos : ∀ q, 0 < δ q := fun q => by
    by_contra hq
    obtain ⟨q', hq'⟩ := intermediate_value_univ q (0, 0) hδ ⟨not_lt.1 hq, h00.le⟩
    exact hne q' hq'
  refine ⟨fun x => ψ 1 (stereoInv x), (ψ 1).toHomeomorph.isOpenEmbedding.comp
    isOpenEmbedding_stereoInv, hcs 1, hinj 1, fun i t => hψ1 i t, fun x => hpos (1, x), ?_⟩
  intro m L k' hL i j
  have hL' : L = k'.toSphere.mapDiffeo (ψ 1) := Link.ext fun i t => hL i t
  rw [hL', Link.sphereLinkingNumber_mapDiffeo _ _
    (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1),
    Link.sphereLinkingNumber_toSphere]

end Knot
