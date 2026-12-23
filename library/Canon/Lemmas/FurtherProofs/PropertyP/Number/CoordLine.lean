/-
The equation of Cauchy and Riemann for the coefficients of forms along the lines.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoordPullback
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField

/-!
# The coefficients of forms along the lines

On the product of the plane and the covering of the curve of genus two let the self-dual form `w`
solve the adjoint equation for a connection.  Over an ordinary point of the curve `w` is the real
part of `F dx`, where the coefficient `F` is a function on the plane.  With covariant derivatives it
satisfies the equation of Cauchy and Riemann.

## Main results

* `FurtherProofs.PropertyP.exists_coord_eq`: the coefficient in the frame.
* `FurtherProofs.PropertyP.IsCoverField.fderiv_coordRe_add`: the equation of Cauchy and Riemann.
-/

open scoped ContDiff Manifold Quaternion
open Manifold
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The coefficient** is a combination of the components in the frame: the numbers `α m` are the
components of the vector `1` of the coordinate `x` and the numbers `-β m` those of `i`. -/
theorem exists_coord_eq (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) :
    ∃ α β : Fin 3 → ℝ, (∀ A : Fin 3 → ℍ[ℝ], (∀ m, (A m).re = 0) →
      coordRe u A p = ∑ m, α m • A m ∧ coordIm u A p = ∑ m, β m • A m) ∧
        (∀ i, β i = n (i + 2) (curveRoots.proj p) * α (i + 1) -
            n (i + 1) (curveRoots.proj p) * α (i + 2) ∧
          -α i = n (i + 2) (curveRoots.proj p) * β (i + 1) -
            n (i + 1) (curveRoots.proj p) * β (i + 2)) ∧
        ∑ m, α m • frameDeriv (curveRoots.liftFrame u) m coverCoord p = 1 ∧
        ∑ m, β m • frameDeriv (curveRoots.liftFrame u) m coverCoord p = -I := by
  have hX := isQuarterTurn_frameDeriv_coverCoord hu hp
  have hX0 := frameDeriv_coverCoord_ne_zero hn hp
  set X : Fin 3 → ℂ := fun m => frameDeriv (curveRoots.liftFrame u) m coverCoord p
  have h1 : ∀ k, perpCoeff X (-1) k = -perpCoeff X 1 k := fun k => by simp [perpCoeff]
  refine ⟨perpCoeff X 1, fun k => -perpCoeff X I k, fun A hA => ⟨coordRe_eq_sum hA p, ?_⟩,
    fun i => ⟨?_, ?_⟩, hX.sum_perpCoeff_smul hX0 1, ?_⟩
  · simpa using congrArg Neg.neg (neg_coordIm_eq_sum (u := u) hA p)
  · have h2 := hX.perpCoeff_I_mul 1 i
    rw [mul_one] at h2
    linear_combination -h2
  · have h2 := hX.perpCoeff_I_mul I i
    rw [Complex.I_mul_I, h1] at h2
    linear_combination h2
  · simpa using congrArg Neg.neg (hX.sum_perpCoeff_smul hX0 I)

variable {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace}

/-- The bracket is linear in its first argument. -/
private theorem sum_smul_lie (c : Fin 3 → ℝ) (b : Fin 3 → ℍ[ℝ]) (v : ℍ[ℝ]) :
    ∑ k, c k • ⁅b k, v⁆ = ⁅∑ k, c k • b k, v⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub]

/-- The components of the form are differentiable in the plane. -/
private theorem IsCoverField.differentiableAt_apply (h : IsCoverField hn a A w) (z : ℂ)
    (p : curveRoots.Cover) (k : Fin 4) : DifferentiableAt ℝ (fun z => w (z, p) k) z :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).differentiableAt.comp z
    ((h.contMDiff_form.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp) z)

/-- The equation of Cauchy and Riemann for the components in the frame. -/
private theorem IsCoverField.fderiv_apply_add (h : IsCoverField hn a A w) (z : ℂ)
    (p : curveRoots.Cover) (i : Fin 3) :
    let W := fun (m : Fin 3) z => w (z, p) m.succ
    let D := fun m => fderiv ℝ (W m) z I + ⁅lineConnection n A (z, p), W m z⁆
    fderiv ℝ (W i) z 1 + ⁅A 0 (z, p), W i z⁆ =
      n (i + 1) (curveRoots.proj p) • D (i + 2) - n (i + 2) (curveRoots.proj p) • D (i + 1) := by
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := curveRoots.Cover)
  have hφ (z : ℂ) : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z) := by
    rw [mfderiv_id]
    exact Function.injective_id
  have h1 := (h.contMDiff_form (z, p)).mdifferentiableAt (by simp)
  let T : ℂ × ℂ →L[ℝ] FormSpace := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, FormSpace) w (z, p)
  have h2 (m : Fin 3) (v : ℂ) : fderiv ℝ (fun z => w (z, p) m.succ) z v = T (v, 0) m.succ := by
    have h2 : HasFDerivAt (fun z => w (z, p)) (T.comp (.inl ℝ ℂ ℂ)) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp z
        ((hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) z).prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) p z)))
    exact congrArg (· v)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) m.succ).hasFDerivAt.comp z h2).fderiv
  let e : Fin 4 → ℂ × ℂ := fun k => coverFrame n u k (z, p)
  have he : ∑ k : Fin 3, n k (curveRoots.proj p) • e k.succ = (I, 0) := by
    let v : Fin 3 → ℂ := fun k => curveRoots.liftFrame u k p
    have hv : ∑ k, n k (curveRoots.proj p) • v k = 0 := (hn.liftFrame curveRoots).sum_smul p
    have h3 (k : Fin 3) : n k (curveRoots.proj p) • e k.succ =
        ((n k (curveRoots.proj p) * n k (curveRoots.proj p)) • I, n k (curveRoots.proj p) • v k) :=
      Prod.ext (smul_smul _ _ I) rfl
    rw [Finset.sum_congr rfl fun k _ => h3 k, ← prod_mk_sum, ← Finset.sum_smul, hn.sum_mul_self,
      one_smul, hv]
  have h3 (k j) : formCovDeriv (coverFrame n u) A w k (z, p) j =
      T (e k) j + ⁅A k (z, p), w (z, p) j⁆ := rfl
  have h4 (j : Fin 3) : ∑ k : Fin 3, n k (curveRoots.proj p) •
      formCovDeriv (coverFrame n u) A w k.succ (z, p) j.succ =
        fderiv ℝ (fun z => w (z, p) j.succ) z I + ⁅lineConnection n A (z, p), w (z, p) j.succ⁆ := by
    simp only [h3, smul_add, Finset.sum_add_distrib, sum_smul_lie]
    rw [h2, ← he, map_sum]
    simp [lineConnection]
  have h5 := h.isNormalFree.formCovDeriv_zero_eq contMDiff_id hφ hψ hψ' isLocalFrameOn_planeFrame
    (hn.liftFrame curveRoots) (structureFunction_planeFrame 0 1) (fun k => h.re_eq k (z, p)) h1
      (h.deformationAdjointAt_eq (z, p)) i
  refine Eq.trans ?_ (h5.trans (congrArg₂ (fun a b => n (i + 1) (curveRoots.proj p) • a -
    n (i + 2) (curveRoots.proj p) • b) (h4 _) (h4 _)))
  exact congrArg (· + ⁅A 0 (z, p), w (z, p) i.succ⁆) (h2 i 1)

/-- **The equation of Cauchy and Riemann** for the coefficient of the form over an ordinary
point. -/
theorem IsCoverField.fderiv_coordRe_add (h : IsCoverField hn a A w)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (z : ℂ) {p : curveRoots.Cover}
    (hp : curveRoots.proj p ∈ ordinary 2) :
    let x := fun z => coordRe u (fun k => w (z, p) k.succ) p
    let y := fun z => coordIm u (fun k => w (z, p) k.succ) p
    fderiv ℝ x z 1 + ⁅A 0 (z, p), x z⁆ = fderiv ℝ y z I + ⁅lineConnection n A (z, p), y z⁆ ∧
      fderiv ℝ y z 1 + ⁅A 0 (z, p), y z⁆ =
        -(fderiv ℝ x z I + ⁅lineConnection n A (z, p), x z⁆) := by
  obtain ⟨α, β, hαβ, hn', -⟩ := exists_coord_eq hn hu hp
  have hw (z : ℂ) (m : Fin 3) : (w (z, p) m.succ).re = 0 := mem_imaginaryForms.1 (h.mem (z, p)) _
  have h1 (γ : Fin 3 → ℝ) (b : ℍ[ℝ]) (v : ℂ) :
      fderiv ℝ (fun z => ∑ m, γ m • w (z, p) m.succ) z v + ⁅b, ∑ m, γ m • w (z, p) m.succ⁆ =
        ∑ m, γ m • (fderiv ℝ (fun z => w (z, p) m.succ) z v + ⁅b, w (z, p) m.succ⁆) := by
    rw [(HasFDerivAt.fun_sum fun m _ =>
      (h.differentiableAt_apply z p m.succ).hasFDerivAt.fun_const_smul (γ m)).fderiv]
    simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_sub, smul_add, Finset.sum_add_distrib]
  have h2 := h.fderiv_apply_add z p
  simp only [(hαβ _ (hw _)).1, (hαβ _ (hw _)).2, h1]
  simp only at h2
  simp only [h2, Fin.sum_univ_three, Fin.reduceAdd, zero_add]
  have e0 := hn' 0
  have e1 := hn' 1
  have e2 := hn' 2
  simp only [Fin.reduceAdd, zero_add] at e0 e1 e2
  constructor
  · rw [e0.1, e1.1, e2.1]
    module
  · have f0 := neg_eq_iff_eq_neg.1 e0.2
    have f1 := neg_eq_iff_eq_neg.1 e1.2
    have f2 := neg_eq_iff_eq_neg.1 e2.2
    rw [f0, f1, f2]
    module

end FurtherProofs.PropertyP
