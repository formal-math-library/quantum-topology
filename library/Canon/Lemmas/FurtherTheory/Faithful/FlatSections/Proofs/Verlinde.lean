/-
Hitchin's operators as a connection in the Verlinde bundle over a smooth two-parameter family.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Deformation
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Plane
import Canon.Lemmas.LowDimensionalTopology.Boman.Theorem
import Canon.Lemmas.QuantisationTheory.HitchinCurvature

/-!
# The connection in the Verlinde bundle over a two-parameter family

Over a smooth two-parameter family of markings the fibres of the Verlinde bundle are a family of
finite dimensional function spaces over the plane, and Hitchin's operators give the covariant
derivatives of a connection in it.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A function on the plane that is smooth along smooth curves is smooth. -/
theorem contDiff_plane_of_curves {f : ℝ × ℝ → ℂ}
    (h : ∀ c : ℝ → ℝ × ℝ, ContDiff ℝ ∞ c → ContDiff ℝ ∞ (f ∘ c)) : ContDiff ℝ ∞ f := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have key : ∀ r : ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ fun z => r (f z) := fun r => by
    have h1 := LowDimensionalTopology.Boman.contDiffOn_of_curves (f := fun y => r (f (e.symm y)))
      isOpen_univ fun c hc _ => r.contDiff.comp (h _ (e.symm.contDiff.comp hc))
    have h2 := (contDiffOn_univ.1 h1).comp e.contDiff
    simpa [Function.comp_def] using h2
  have h3 := (Complex.ofRealCLM.contDiff.comp (key Complex.reCLM)).add
    ((Complex.ofRealCLM.contDiff.comp (key Complex.imCLM)).mul (contDiff_const (c := Complex.I)))
  convert h3 using 1
  funext z
  exact (Complex.re_add_im (f z)).symm

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
  {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The operators at the velocities of the first parameter, applied to a smooth family of
sections, give smooth functions of the two parameters. -/
theorem contDiff_operator₁ (hu : Q.IsConnectionForm k u) (hΓ : IsSmoothMarkingFamily Γ)
    {S : ℝ × ℝ → IrrTotal Q → ℂ}
    (hS : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => S q.1 q.2) (hSk : ∀ z, S z ∈ Q.smoothSections k)
    (p : IrrTotal Q) : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1) (S z) p := by
  refine contDiff_plane_of_curves fun c hc => ?_
  have hc1 : ContDiff ℝ ∞ fun t => (c t).1 := contDiff_fst.comp hc
  have hc2 : ContDiff ℝ ∞ fun t => (c t).2 := contDiff_snd.comp hc
  have h := hu.smooth_velocity (fun t s => Γ ((c t).1 + s) (c t).2)
    (fun t => ⟨fun s => (hΓ.1 _).1 _, fun x i j => (hΓ.2.2 x i j).comp
      ((contDiff_const.add contDiff_id).prodMk contDiff_const)⟩)
    (fun x i j => (hΓ.2.2 x i j).comp
      (((hc1.comp contDiff_fst).add contDiff_snd).prodMk (hc2.comp contDiff_fst)))
    (fun t => S (c t)) (fun t => hSk _)
    (hS.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have h' := contMDiff_iff_contDiff.1 (h.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))
  have hv : ∀ t, markingVelocity (fun s => Γ ((c t).1 + s) (c t).2) 0 =
      markingVelocity (fun σ => Γ σ (c t).2) (c t).1 := fun t => by
    funext x
    ext i j
    have := deriv_comp_const_add (f := fun σ => (markedGenerator (Γ σ (c t).2) x).1 i j) (c t).1 0
    simpa [markingVelocity] using this
  simpa [Function.comp_def, hv] using h'

/-- The operators at the velocities of the second parameter. -/
theorem contDiff_operator₂ (hu : Q.IsConnectionForm k u) (hΓ : IsSmoothMarkingFamily Γ)
    {S : ℝ × ℝ → IrrTotal Q → ℂ}
    (hS : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => S q.1 q.2) (hSk : ∀ z, S z ∈ Q.smoothSections k)
    (p : IrrTotal Q) : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2) (S z) p := by
  have hsw : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.2, z.1) := contDiff_snd.prodMk contDiff_fst
  exact (contDiff_operator₁ hu (QuantisationTheory.isSmoothMarkingFamily_swap hΓ)
    (S := fun z => S (z.2, z.1))
    (hS.comp ((hsw.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (fun _ => hSk _) p).comp hsw

/-- Smooth families of sections over the plane whose derivatives in the parameters extend
continuously to the whole moduli space. -/
def IsSmoothPlaneFamily (Q : QuantumModuli g n d) (S : ℝ × ℝ → IrrTotal Q → ℂ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : (ℝ × ℝ) × IrrTotal Q => S q.1 q.2) ∧
    ∀ z v, HasContinuousExtension (fun p : IrrTotal Q => p.1)
      fun p => fderiv ℝ (fun z' => S z' p) z v

/-- The value at a point of a smooth family is smooth. -/
theorem IsSmoothPlaneFamily.contDiff {S : ℝ × ℝ → IrrTotal Q → ℂ} (hS : IsSmoothPlaneFamily Q S)
    (p : IrrTotal Q) : ContDiff ℝ ∞ fun z => S z p :=
  contMDiff_iff_contDiff.1 (hS.1.comp (contMDiff_id.prodMk contMDiff_const))

/-- The covariant derivative along a path of a smooth family of holomorphic sections is
holomorphic. -/
theorem sub_operator_mem_verlindeFibre (hu : Q.IsConnectionForm k u)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {s : ℝ → IrrTotal Q → ℂ} (hs : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => s q.1 q.2) (hsV : ∀ τ, s τ ∈ Q.verlindeFibre k (c τ) (hc.1 τ))
    (t : ℝ) (hext : HasContinuousExtension (fun p : IrrTotal Q => p.1)
      fun p => deriv (fun τ => s τ p) t) :
    (fun p => deriv (fun τ => s τ p) t - u (c t) (markingVelocity c t) (s t) p) ∈
      Q.verlindeFibre k (c t) (hc.1 t) := by
  have hd : ∀ p, HasDerivAt (fun τ => s τ p) (deriv (fun τ => s τ p) t) t := fun p =>
    ((contMDiff_iff_contDiff.1 (hs.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))))
      |>.differentiable (by simp) t).hasDerivAt
  refine deriv_sub_operator_mem_verlindeFibre hc t hsV hu
    ⟨(contMDiff_fderiv_param hs (1 : ℝ)).comp (contMDiff_const.prodMk contMDiff_id),
      fun a p q e => ?_⟩ hext
    (fun p v => (hasDerivAt_mfderiv_param (hs (t, p)) v).add ((hd p).const_mul _))
    (hJ c hc t)
  exact (((hd q).mul_const _).congr_of_eventuallyEq (.of_forall fun τ =>
    ((hsV τ).1.2 a p q e).symm)).unique (hd p)

/-- **Hitchin's operators as a connection over the plane.**  Over a smooth two-parameter family of
markings the Verlinde bundle, where it has smooth frames, is a family of function spaces with the
connection given by the operators. -/
theorem isPlaneConnection (hu : Q.IsConnectionForm k u)
    (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
      DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
    (hfr : HasSmoothFrames Q k) (hΓ : IsSmoothMarkingFamily Γ) :
    IsPlaneConnection (IsSmoothPlaneFamily Q)
      (fun z => Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2))
      (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
      (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) where
  contDiff S hS p := hS.contDiff p
  sum_smul ι _ w f hw hf hfV := by
    have hsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        fun q : (ℝ × ℝ) × IrrTotal Q => w i q.1 * f i q.1 q.2 := fun i =>
      contDiff_mul.contMDiff.comp (((hw i).contMDiff.comp contMDiff_fst).prodMk_space (hf i).1)
    refine ⟨?_, fun z v => ?_⟩
    · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        contMDiff_finsetSum fun i (_ : i ∈ Finset.univ) => hsm i
    · choose G hG hGf using fun i => (hfV i z).2.2
      choose H hH hHf using fun i => (hf i).2 z v
      refine ⟨fun x => ∑ i, (fderiv ℝ (w i) z v * G i x + w i z * H i x),
        continuous_finsetSum _ fun i _ => (continuous_const.mul (hG i)).add
          (continuous_const.mul (hH i)), fun p => ?_⟩
      have hd := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (((hw i).differentiable (by simp) z).hasFDerivAt.mul
          (((hf i).contDiff p).differentiable (by simp) z).hasFDerivAt)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Eq.trans ?_ (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) hd.fderiv.symm)
      simp [hGf, hHf, add_comm, mul_comm]
  frames z₀ := by
    obtain ⟨N, e, he, heV, hext, hb⟩ := hfr Γ hΓ z₀
    exact ⟨N, e, fun i => ⟨he i, hext i⟩, heV, hb⟩
  contDiff₁ S hS hSV p := contDiff_operator₁ hu hΓ hS.1 (fun z => (hSV z).1) p
  contDiff₂ S hS hSV p := contDiff_operator₂ hu hΓ hS.1 (fun z => (hSV z).1) p
  mem₁ S hS hSV z := by
    have e : ∀ p, fderiv ℝ (fun z => S z p) z (1, 0) = deriv (fun σ => S (σ, z.2) p) z.1 := fun p =>
      (hasDerivAt_slice₁ ((hS.contDiff p).differentiable (by simp)) z.1 z.2).deriv.symm
    have h := sub_operator_mem_verlindeFibre hu hJ (hΓ.2.1 z.2) (s := fun σ => S (σ, z.2))
      (hS.1.comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (fun σ => hSV (σ, z.2)) z.1 (by simpa only [e] using hS.2 z (1, 0))
    rw [show planeDeriv _ (1, 0) S z = _ from funext fun p => by rw [planeDeriv, e]]
    exact h
  mem₂ S hS hSV z := by
    have e : ∀ p, fderiv ℝ (fun z => S z p) z (0, 1) = deriv (fun τ => S (z.1, τ) p) z.2 := fun p =>
      (hasDerivAt_slice₂ ((hS.contDiff p).differentiable (by simp)) z.1 z.2).deriv.symm
    have h := sub_operator_mem_verlindeFibre hu hJ (hΓ.1 z.1) (s := fun τ => S (z.1, τ))
      (hS.1.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) (fun τ => hSV (z.1, τ)) z.2 (by simpa only [e] using hS.2 z (0, 1))
    rw [show planeDeriv _ (0, 1) S z = _ from funext fun p => by rw [planeDeriv, e]]
    exact h

end FurtherTheory.Faithful

end
