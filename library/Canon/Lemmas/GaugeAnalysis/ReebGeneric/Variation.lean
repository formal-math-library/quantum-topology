/-
The first variation of a Reeb flow.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Flow

/-!
# The first variation of a Reeb flow

Changing `G` in the direction of a function `H` moves the time `T` map by the image of the
variation field of the integral of `H` along flow segments of length `T`.  Where this integral
vanishes to first order, the derivative of that field is given by its Hessian.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.fderiv_sliceFlow_param`.
* `GaugeAnalysis.ReebGeneric.ContactModel.fderiv_fderiv_returnMap`.
* `GaugeAnalysis.ReebGeneric.ContactModel.formDeriv_fderiv_variation`.
-/

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace NNReal

noncomputable section

namespace GaugeAnalysis.ReebGeneric.ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) (G : SmoothFun E) {z : E}

/-- The integral of `K` along the flow segment of length `t` that starts at a point. -/
def orbitIntegral (K : E → ℝ) (t : ℝ) (y : E) : ℝ :=
  ∫ s in (0 : ℝ)..1, t * K (C.flow G (t * s) y)

theorem contDiff_orbitIntegral {K : E → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun p : ℝ × E => C.orbitIntegral G K p.1 p.2 :=
  contDiff_intervalIntegral_of_contDiff
    (ψ := fun (p : ℝ × E) s => p.1 * K (C.flow G (p.1 * s) p.2))
    ((contDiff_fst.comp contDiff_fst).mul (hK.comp ((C.contDiff_flow G).comp
      (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst)))))

theorem orbitIntegral_eq (K : E → ℝ) (t : ℝ) (y : E) :
    C.orbitIntegral G K t y = ∫ u in (0 : ℝ)..t, K (C.flow G u y) := by
  rw [orbitIntegral, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun u => K (C.flow G u y))]
  simp

theorem hasDerivAt_orbitIntegral {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (t : ℝ) (y : E) :
    HasDerivAt (fun s => C.orbitIntegral G K s y) (K (C.flow G t y)) t := by
  simp only [C.orbitIntegral_eq]
  exact (hK.continuous.comp (C.continuous_flow_orbit G y)).integral_hasStrictDerivAt 0 t
    |>.hasDerivAt

theorem orbitIntegral_zero (K : E → ℝ) (y : E) : C.orbitIntegral G K 0 y = 0 := by
  simp [orbitIntegral]

variable {m : ℕ} (H : Fin m → SmoothFun E)

/-- The combination of the directions of a slice. -/
def combination (c : Fin m → ℝ) (y : E) : ℝ := ∑ i, c i * H i y

omit [FiniteDimensional ℝ E] in
theorem contDiff_combination (c : Fin m → ℝ) : ContDiff ℝ ∞ (combination H c) :=
  ContDiff.sum fun i _ => contDiff_const.mul (H i).smooth

theorem sliceFlow_param_zero (y : E) (t : ℝ) : C.sliceFlow H G (y, 0, t) = C.flow G t y := by
  rw [sliceFlow, SmoothFun.slice_zero]

theorem hasDerivAt_sliceFlow (y : E) (c : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s => C.sliceFlow H G (y, c, s))
      (C.field (G.slice H c) (C.sliceFlow H G (y, c, t))) t :=
  C.hasDerivAt_flow (G.slice H c) t y

theorem contDiff_field_slice :
    ContDiff ℝ ∞ fun p : E × (Fin m → ℝ) => C.field (G.slice H p.2) p.1 := by
  have hΨ := (C.hasJets_sliceFlow H (G := G) 0).2
  have e : (fun p : E × (Fin m → ℝ) => C.field (G.slice H p.2) p.1) =
      fun p => fderiv ℝ (C.sliceFlow H G) (p.1, p.2, (0 : ℝ)) (0, 0, 1) := by
    funext p
    have h := (hΨ.differentiable (by simp) (p.1, p.2, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) p.1).prodMk
        ((hasDerivAt_const (0 : ℝ) p.2).prodMk (hasDerivAt_id (0 : ℝ))))
    have h' := C.hasDerivAt_sliceFlow G H p.1 p.2 0
    simp only [sliceFlow, C.flow_zero] at h'
    exact (h.unique h').symm
  rw [e]
  exact ((hΨ.fderiv_right (by simp)).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).clm_apply contDiff_const

/-- The derivative of the field in the parameters. -/
theorem fderiv_field_slice (y : E) (c : Fin m → ℝ) :
    fderiv ℝ (fun p : E × (Fin m → ℝ) => C.field (G.slice H p.2) p.1) (y, 0) (0, c) =
      C.variation G (combination H c) y := by
  have h := ((C.contDiff_field_slice G H).differentiable (by simp) (y, 0)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (y, s • c)) ((0 : E), c) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const c)
  have e : (y, (0 : ℝ) • c) = (y, (0 : Fin m → ℝ)) := by rw [zero_smul]
  rw [← e] at h
  have h1 := h.comp_hasDerivAt (0 : ℝ) hline
  rw [e] at h1
  refine h1.unique ?_
  set K := combination H c
  set dK := fderiv ℝ K y
  set dG := fderiv ℝ (G : E → ℝ) y
  have hfun : (fun s : ℝ => C.field (G.slice H (s • c)) y) = fun s =>
      Real.exp (-(G y + s * K y)) •
        (C.base y + C.sharp y (dG + s • dK) - (dG + s • dK) (C.base y) • C.base y) := by
    funext s
    have hval : (G.slice H (s • c)) y = G y + s * K y := by
      simp [K, combination, Finset.mul_sum, mul_assoc]
    have hd : fderiv ℝ (G.slice H (s • c) : E → ℝ) y = dG + s • dK := by
      have e' : (G.slice H (s • c) : E → ℝ) = fun x => G x + s • K x := funext fun x => by
        simp [K, combination, Finset.mul_sum, mul_assoc]
      rw [e']
      exact ((G.smooth.differentiable (by simp) y).hasFDerivAt.add
        (((contDiff_combination H c).differentiable (by simp) y).hasFDerivAt.const_smul s)).fderiv
    rw [field, hval, hd]
  show HasDerivAt (fun s : ℝ => C.field (G.slice H (s • c)) y) _ 0
  rw [hfun]
  have hl : HasDerivAt (fun s : ℝ => dG + s • dK) dK 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dK).const_add dG
  have hsharp := ((C.sharp y).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  have happ := ((ContinuousLinearMap.apply ℝ ℝ (C.base y)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  have hex : HasDerivAt (fun s : ℝ => Real.exp (-(G y + s * K y)))
      (Real.exp (-G y) * -K y) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (G y)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (K y))).neg.exp
  refine (hex.smul (((hasDerivAt_const (0 : ℝ) (C.base y)).add hsharp).sub
    (happ.smul_const (C.base y)))).congr_deriv ?_
  simp only [variation, field, comp_apply, ContinuousLinearMap.apply_apply, zero_smul, add_zero,
    zero_mul, Pi.add_apply, Pi.sub_apply, zero_add, K, dK, dG]
  module

/-- The variation field of a changing function changes by that of the change. -/
theorem hasDerivAt_variation {Θ Θ' : ℝ → E → ℝ} {t : ℝ} {y : E}
    (h0 : HasDerivAt (fun s => Θ s y) (Θ' t y) t)
    (h1 : HasDerivAt (fun s => fderiv ℝ (Θ s) y) (fderiv ℝ (Θ' t) y) t) :
    HasDerivAt (fun s => C.variation G (Θ s) y) (C.variation G (Θ' t) y) t := by
  have hs := ((C.sharp y).hasFDerivAt).comp_hasDerivAt t h1
  have happ := ((ContinuousLinearMap.apply ℝ ℝ (C.base y)).hasFDerivAt).comp_hasDerivAt t h1
  exact (h0.neg.smul_const (C.field G y)).add
    ((hs.sub (happ.smul_const (C.base y))).const_smul (Real.exp (-G y)))

theorem hasDerivAt_fderiv_orbitIntegral {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (t : ℝ) (y : E) :
    HasDerivAt (fun s => fderiv ℝ (C.orbitIntegral G K s) y)
      (fderiv ℝ (K ∘ C.flow G t) y) t := by
  have hd : DifferentiableAt ℝ (fun s => fderiv ℝ (C.orbitIntegral G K s) y) t := by
    have h : ContDiff ℝ ∞ fun p : ℝ × E => fderiv ℝ (C.orbitIntegral G K p.1) p.2 := by
      refine ContDiff.fderiv (n := ∞) (m := ∞) (f := fun p : ℝ × E => C.orbitIntegral G K p.1) ?_
        contDiff_snd (by simp)
      exact (C.contDiff_orbitIntegral G hK).comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
  refine hd.hasDerivAt.congr_deriv ?_
  ext v
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
    (hasDerivAt_fderiv_time (F' := fun s x => K (C.flow G s x)) (C.contDiff_orbitIntegral G hK)
      (C.hasDerivAt_orbitIntegral G hK) t y v)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hasFDerivAt_insertParam [NormedSpace ℝ E] (y : E) (s : ℝ) :
    HasFDerivAt (fun d : Fin m → ℝ => (y, d, s))
      ((ContinuousLinearMap.inr ℝ E ((Fin m → ℝ) × ℝ)).comp
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ)) (0 : Fin m → ℝ) := by
  refine ((hasFDerivAt_const y (0 : Fin m → ℝ)).prodMk
    ((hasFDerivAt_id (0 : Fin m → ℝ)).prodMk (hasFDerivAt_const s (0 : Fin m → ℝ)))).congr_fderiv ?_
  ext d <;> simp

/-- **First variation.**  The derivative of the sliced flow in the parameters. -/
theorem fderiv_sliceFlow_param (hz : z ∈ C.carrier) (T : ℝ) (c : Fin m → ℝ) :
    fderiv ℝ (C.sliceFlow H G) (z, 0, T) (0, c, 0) =
      C.flowDeriv G T z (C.variation G (C.orbitIntegral G (combination H c) T) z) := by
  have hΨ := (C.hasJets_sliceFlow H (G := G) 0).2
  set Ψ := C.sliceFlow H G
  set K := combination H c with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_combination H c
  set J := fun p : E × (Fin m → ℝ) => C.field (G.slice H p.2) p.1
  have hJ : Differentiable ℝ J := (C.contDiff_field_slice G H).differentiable (by simp)
  -- the derivative solves the inhomogeneous linearised equation
  have hu : ∀ t, HasDerivAt (fun s => fderiv ℝ Ψ (z, 0, s) (0, c, 0))
      (fderiv ℝ (C.field G) (C.flow G t z) (fderiv ℝ Ψ (z, 0, t) (0, c, 0)) +
        C.variation G K (C.flow G t z)) t := by
    intro t
    have hΦ : ContDiff ℝ ∞ fun p : ℝ × (Fin m → ℝ) => Ψ (z, p.2, p.1) :=
      hΨ.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
    have h := hasDerivAt_fderiv_time (Φ := fun s d => Ψ (z, d, s))
      (F' := fun s d => J (Ψ (z, d, s), d)) hΦ (fun s d => C.hasDerivAt_sliceFlow G H z d s) t 0 c
    have hsl : ∀ s, HasFDerivAt (fun d => Ψ (z, d, s))
        ((fderiv ℝ Ψ (z, 0, s)).comp ((ContinuousLinearMap.inr ℝ E _).comp
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ))) 0 := fun s => by
      have hd : DifferentiableAt ℝ Ψ (z, 0, s) := hΨ.differentiable (by simp) _
      exact hd.hasFDerivAt.comp (0 : Fin m → ℝ) (hasFDerivAt_insertParam z s)
    have hJd : HasFDerivAt (fun d => J (Ψ (z, d, t), d))
        ((fderiv ℝ J (C.flow G t z, 0)).comp (((fderiv ℝ Ψ (z, 0, t)).comp
          ((ContinuousLinearMap.inr ℝ E _).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ))).prod
            (ContinuousLinearMap.id ℝ (Fin m → ℝ)))) 0 := by
      refine HasFDerivAt.comp (g := J) 0 ?_ ((hsl t).prodMk (hasFDerivAt_id 0))
      simp only [Ψ, C.sliceFlow_param_zero]
      exact (hJ _).hasFDerivAt
    have hs1 : ∀ s, fderiv ℝ (fun d => Ψ (z, d, s)) 0 c = fderiv ℝ Ψ (z, 0, s) (0, c, 0) :=
      fun s => by rw [(hsl s).fderiv]; rfl
    simp only [hs1] at h
    refine h.congr_deriv ?_
    rw [hJd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply]
    have hsplit : ∀ w : E, (w, c) = (w, (0 : Fin m → ℝ)) + ((0 : E), c) := fun w => by simp
    rw [hsplit, map_add, C.fderiv_field_slice G H _ c]
    congr 1
    have h2 := ((hJ (C.flow G t z, 0)).hasFDerivAt.comp (C.flow G t z)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (C.flow G t z) (0 : Fin m → ℝ))).fderiv
    have e : J ∘ (fun y => (y, (0 : Fin m → ℝ))) = C.field G := funext fun y => by
      simp [J, SmoothFun.slice_zero]
    rw [e] at h2
    rw [h2]
    rfl
  -- so does the proposed value
  have hw : ∀ t, HasDerivAt (fun s => C.flowDeriv G s z (C.variation G (C.orbitIntegral G K s) z))
      (fderiv ℝ (C.field G) (C.flow G t z)
          (C.flowDeriv G t z (C.variation G (C.orbitIntegral G K t) z)) +
        C.variation G K (C.flow G t z)) t := by
    intro t
    have hD : DifferentiableAt ℝ (fun s => C.flowDeriv G s z) t := by
      have h : ContDiff ℝ ∞ fun p : ℝ × E => fderiv ℝ (C.flow G p.1) p.2 := by
        refine ContDiff.fderiv (n := ∞) (m := ∞) (f := fun p : ℝ × E => C.flow G p.1) ?_
          contDiff_snd
          (by simp)
        exact (C.contDiff_flow G).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      exact (h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
    have hx := C.hasDerivAt_variation G (Θ' := fun s x => K (C.flow G s x))
      (C.hasDerivAt_orbitIntegral G hK t z) (C.hasDerivAt_fderiv_orbitIntegral G hK t z)
    refine (hD.hasDerivAt.clm_apply hx).congr_deriv ?_
    congr 1
    · exact ((ContinuousLinearMap.apply ℝ E _).hasFDerivAt.comp_hasDerivAt t hD.hasDerivAt).unique
        (C.hasDerivAt_flowDeriv G t z _)
    · exact (C.variation_flow G hz (hK.differentiable (by simp)) t).symm
  obtain ⟨L, -, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound
    ((C.contDiff_field G.smooth).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) (C.hasCompactSupport_field G)
  have hlip : ∀ t, LipschitzOnWith L
      (fun u => fderiv ℝ (C.field G) (C.flow G t z) u + C.variation G K (C.flow G t z)) univ := by
    intro t
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun a b => ?_)
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((fderiv ℝ (C.field G) _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  have h0 : fderiv ℝ Ψ (z, 0, (0 : ℝ)) (0, c, 0) =
      C.flowDeriv G 0 z (C.variation G (C.orbitIntegral G K 0) z) := by
    have hl : HasFDerivAt (fun d : Fin m → ℝ => Ψ (z, d, (0 : ℝ)))
        ((fderiv ℝ Ψ (z, 0, 0)).comp ((ContinuousLinearMap.inr ℝ E _).comp
          (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ))) 0 := by
      have hd : DifferentiableAt ℝ Ψ (z, 0, (0 : ℝ)) := hΨ.differentiable (by simp) _
      exact hd.hasFDerivAt.comp (0 : Fin m → ℝ) (hasFDerivAt_insertParam z 0)
    have e : (fun d : Fin m → ℝ => Ψ (z, d, (0 : ℝ))) = fun _ => z :=
      funext fun d => C.flow_zero _ z
    rw [e] at hl
    have h1 := DFunLike.congr_fun (hl.unique (hasFDerivAt_const z 0)) c
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, zero_apply] at h1
    rw [h1, show C.orbitIntegral G K 0 = fun _ => 0 from funext (C.orbitIntegral_zero G K)]
    simp [variation]
  exact congrFun (ODE_solution_unique_univ (s := fun _ => univ) hlip
    (fun t => ⟨hu t, mem_univ _⟩) (fun t => ⟨hw t, mem_univ _⟩) (t₀ := 0) h0) T

/-- The sliced flow after the retraction. -/
def returnMap (q : E × (Fin m → ℝ) × ℝ) : E := C.sliceFlow H G (C.proj q.1, q.2)

theorem contDiff_returnMap : ContDiff ℝ ∞ (C.returnMap G H) :=
  (C.hasJets_sliceFlow H (G := G) 0).2.comp
    ((C.contDiff_proj.comp contDiff_fst).prodMk contDiff_snd)

theorem fderiv_returnMap_param (hz : z ∈ C.nhd) (T : ℝ) (c : Fin m → ℝ) :
    fderiv ℝ (C.returnMap G H) (z, 0, T) (0, c, 0) = C.flowDeriv G T (C.proj z)
      (C.variation G (C.orbitIntegral G (combination H c) T) (C.proj z)) := by
  have h : HasFDerivAt (C.returnMap G H) ((fderiv ℝ (C.sliceFlow H G) (C.proj z, 0, T)).comp
      (((C.P z).comp (ContinuousLinearMap.fst ℝ E _)).prod (ContinuousLinearMap.snd ℝ E _)))
      (z, 0, T) :=
    ((C.hasJets_sliceFlow H (G := G) 0).2.differentiable (by simp) _).hasFDerivAt.comp _
      (((C.hasFDerivAt_proj z).comp (z, (0 : Fin m → ℝ), T) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  rw [h.fderiv, ← C.fderiv_sliceFlow_param G H (C.proj_mem z hz)]
  simp

/-- The derivative in the parameters of the linearised return map. -/
theorem fderiv_fderiv_returnMap (hz : z ∈ C.carrier) (T : ℝ) (c : Fin m → ℝ)
    (h0 : C.variation G (C.orbitIntegral G (combination H c) T) z = 0) (v : E) :
    fderiv ℝ (fderiv ℝ (C.returnMap G H)) (z, 0, T) (0, c, 0) (v, 0, 0) =
      C.flowDeriv G T z (fderiv ℝ
        (fun y => C.variation G (C.orbitIntegral G (combination H c) T) (C.proj y)) z v) := by
  set K := combination H c
  have hR := C.contDiff_returnMap G H
  have hR2 : Differentiable ℝ (fderiv ℝ (C.returnMap G H)) :=
    (hR.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsym : IsSymmSndFDerivAt ℝ (C.returnMap G H) (z, (0 : Fin m → ℝ), T) :=
    hR.contDiffAt.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.trans_le two_le_infty)
  rw [hsym _ _]
  set A : E → E →L[ℝ] E := fun y => C.flowDeriv G T (C.proj y)
  set X : E → E := fun y => C.variation G (C.orbitIntegral G K T) (C.proj y)
  have hA : DifferentiableAt ℝ A z :=
    ((((C.contDiff_flow_time G T).fderiv_right (m := ∞) (by simp)).comp
      C.contDiff_proj).differentiable (by simp) z :)
  have hO : ContDiff ℝ ∞ (C.orbitIntegral G K T) :=
    (C.contDiff_orbitIntegral G (contDiff_combination H c)).comp
      (contDiff_const.prodMk contDiff_id)
  have hX : DifferentiableAt ℝ X z := by
    have hvar : ContDiff ℝ ∞ (C.variation G (C.orbitIntegral G K T)) := by
      have hd : ContDiff ℝ ∞ (fderiv ℝ (C.orbitIntegral G K T)) := hO.fderiv_right (by simp)
      exact (hO.neg.smul (C.contDiff_field G.smooth)).add (G.smooth.neg.exp.smul
        ((C.contDiff_sharp.clm_apply hd).sub ((hd.clm_apply C.contDiff_base).smul C.contDiff_base)))
    exact ((hvar.comp C.contDiff_proj).differentiable (by simp) z :)
  have h1 : HasFDerivAt (fun y => fderiv ℝ (C.returnMap G H) (y, 0, T) (0, c, 0))
      ((ContinuousLinearMap.apply ℝ E ((0 : E), c, (0 : ℝ))).comp
        ((fderiv ℝ (fderiv ℝ (C.returnMap G H)) (z, 0, T)).comp
          (ContinuousLinearMap.inl ℝ E _))) z :=
    (ContinuousLinearMap.apply ℝ E ((0 : E), c, (0 : ℝ))).hasFDerivAt.comp z
      ((hR2 _).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z ((0 : Fin m → ℝ), T)))
  have h2 : HasFDerivAt (fun y => fderiv ℝ (C.returnMap G H) (y, 0, T) (0, c, 0))
      ((A z).comp (fderiv ℝ X z) + (fderiv ℝ A z).flip (X z)) z :=
    (hA.hasFDerivAt.clm_apply hX.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (C.mem_nhd_nhds hz) fun y hy => C.fderiv_returnMap_param G H hy T c)
  have h3 := DFunLike.congr_fun (h1.unique h2) v
  have hXz : X z = 0 := by simp only [X, C.proj_eq z hz]; exact h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inl_apply, hXz, map_zero, add_zero, A,
    C.proj_eq z hz] at h3
  rw [← h3]
  simp [Prod.mk_zero_zero]

/-- Where a function invariant under the flow vanishes to first order on the submanifold, the
derivative of its variation field is its Hessian read through `d(exp G • form)`. -/
theorem formDeriv_fderiv_variation (hz : z ∈ C.carrier) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (h0 : h z = 0) (h1 : fderiv ℝ (h ∘ C.proj) z = 0)
    (hinv : ∀ᶠ y in 𝓝 z, fderiv ℝ h (C.proj y) (C.field G (C.proj y)) = 0) (v : E) :
    C.variation G h z = 0 ∧
    C.Tangent z (fderiv ℝ (fun y => C.variation G h (C.proj y)) z v) ∧
    C.scaled G z (fderiv ℝ (fun y => C.variation G h (C.proj y)) z v) = 0 ∧
    ∀ w, C.Tangent z w →
      formDeriv (C.scaled G) z (fderiv ℝ (fun y => C.variation G h (C.proj y)) z v) w =
        fderiv ℝ (fderiv ℝ (h ∘ C.proj)) z v w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  have hvar : ContDiff ℝ ∞ (C.variation G h) :=
    (hh.neg.smul (C.contDiff_field G.smooth)).add (G.smooth.neg.exp.smul
      ((C.contDiff_sharp.clm_apply hd).sub ((hd.clm_apply C.contDiff_base).smul C.contDiff_base)))
  set X : E → E := fun y => C.variation G h (C.proj y)
  have hX : HasFDerivAt X (fderiv ℝ X z) z :=
    (((hvar.comp C.contDiff_proj).differentiable (by simp) z :)).hasFDerivAt
  have hdh : fderiv ℝ (h ∘ C.proj) z = (fderiv ℝ h z).comp (C.P z) := by
    rw [((hh.differentiable (by simp) _).hasFDerivAt.comp z (C.hasFDerivAt_proj z)).fderiv,
      C.proj_eq z hz]
  have hX0 : C.variation G h z = 0 := by
    refine C.eq_zero_of_annihilates (c := -fderiv ℝ h z (C.field G z)) G.smooth hz
      (C.tangent_variation G h hz) ?_ fun w hw => ?_
    · rw [C.scaled_variation G h hz, h0, neg_zero]
    · rw [C.formDeriv_scaled_variation G.smooth hz hw]
      have := DFunLike.congr_fun (hdh.symm.trans h1) w
      rw [ContinuousLinearMap.comp_apply, show C.P z w = w from hw, zero_apply] at this
      rw [this]
      ring
  have hXz : X z = 0 := by simp only [X, C.proj_eq z hz]; exact hX0
  have hmem := C.mem_nhd_nhds hz
  refine ⟨hX0, ?_, ?_, fun w hw => ?_⟩
  · have hl : HasFDerivAt (fun y => C.P (C.proj y) (X y))
        ((C.P z).comp (fderiv ℝ X z)) z := by
      have hP : HasFDerivAt (fun y => C.P (C.proj y)) (fderiv ℝ (fun y => C.P (C.proj y)) z) z :=
        (((C.contDiff_P.comp C.contDiff_proj).differentiable (by simp) z :)).hasFDerivAt
      refine (hP.clm_apply hX).congr_fderiv ?_
      rw [hXz, map_zero, add_zero, C.proj_eq z hz]
    exact DFunLike.congr_fun (hl.unique (hX.congr_of_eventuallyEq
      (eventually_of_mem hmem fun y hy => C.tangent_variation G h (C.proj_mem y hy)))) v
  · have hs : HasFDerivAt (fun y => C.scaled G (C.proj y))
        (fderiv ℝ (fun y => C.scaled G (C.proj y)) z) z :=
      ((((C.contDiff_scaled G).comp C.contDiff_proj).differentiable (by simp) z :)).hasFDerivAt
    have hl := hs.clm_apply hX
    have hr : HasFDerivAt (fun y => -(h ∘ C.proj) y) (-(0 : E →L[ℝ] ℝ)) z := by
      rw [← h1]
      exact ((hh.comp C.contDiff_proj).differentiable (by simp) z).hasFDerivAt.neg
    have h2 := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq
      (eventually_of_mem hmem fun y hy => C.scaled_variation G h (C.proj_mem y hy)))) v
    simpa [hXz, C.proj_eq z hz] using h2
  · -- differentiate the defining equation of the variation field
    set B : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
      fderiv ℝ (C.scaled G) y - (fderiv ℝ (C.scaled G) y).flip
    have hB : ∀ y a b, B y a b = formDeriv (C.scaled G) y a b := fun y a b => by
      simp [B, formDeriv]
    have hBd : DifferentiableAt ℝ (fun y => B (C.proj y)) z := by
      have hS : ContDiff ℝ ∞ (fderiv ℝ (C.scaled G)) :=
        (C.contDiff_scaled G).fderiv_right (by simp)
      have hfl : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) :=
        LinearIsometryEquiv.contDiff _
      have hflip : ContDiff ℝ ∞ fun y => (fderiv ℝ (C.scaled G) y).flip := hfl.comp hS
      have hB' : ContDiff ℝ ∞ B := hS.sub hflip
      exact ((hB'.comp C.contDiff_proj).differentiable (by simp) z :)
    have hPw : DifferentiableAt ℝ (fun y => C.P y w) z :=
      ((C.contDiff_P.clm_apply contDiff_const).differentiable (by simp) z :)
    have hl := (hBd.hasFDerivAt.clm_apply hX).clm_apply hPw.hasFDerivAt
    have he : (fun y => B (C.proj y) (X y) (C.P y w)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (h ∘ C.proj) y w := by
      filter_upwards [hinv, C.isOpen_nhd.mem_nhds (C.subset_nhd hz)] with y hy hyn
      have ht : C.Tangent (C.proj y) (C.P y w) := by
        have h1' : C.proj ∘ C.proj =ᶠ[𝓝 y] C.proj :=
          eventually_of_mem (C.isOpen_nhd.mem_nhds hyn) fun x hx => C.proj_eq _ (C.proj_mem x hx)
        exact DFunLike.congr_fun ((((C.hasFDerivAt_proj (C.proj y)).comp y
          (C.hasFDerivAt_proj y)).congr_of_eventuallyEq h1'.symm).unique (C.hasFDerivAt_proj y)) w
      rw [hB, C.formDeriv_scaled_variation G.smooth (C.proj_mem y hyn) ht, hy, zero_mul, sub_zero,
        ((hh.differentiable (by simp) _).hasFDerivAt.comp y (C.hasFDerivAt_proj y)).fderiv]
      rfl
    have hd2 : HasFDerivAt (fun y => fderiv ℝ (h ∘ C.proj) y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (h ∘ C.proj)) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
        ((((hh.comp C.contDiff_proj).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          z).hasFDerivAt)
    have h2 := DFunLike.congr_fun (hl.unique (hd2.congr_of_eventuallyEq he)) v
    simpa [hXz, hB, C.proj_eq z hz, show C.P z w = w from hw] using h2

end GaugeAnalysis.ReebGeneric.ContactModel
