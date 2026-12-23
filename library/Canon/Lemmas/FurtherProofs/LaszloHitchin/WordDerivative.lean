/-
The derivatives of the values of vacua along words with holomorphic coefficients.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Jet
import Canon.Lemmas.FurtherProofs.LaszloHitchin.NonzeroVacua
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordMap
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordValues
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Derivatives of the values of vacua

The values of a vacuum at words with holomorphic coefficients are a function of the coordinates of
the bundles that the words glue.  By the chain rule their derivatives in the coefficients are
derivatives of this function.

## Main definition

* `LaszloHitchin.IsFibrewiseHolomorphic`: families of holomorphic maps.

## Main results

* `LaszloHitchin.IsWordLift.dHol_apply`, `LaszloHitchin.IsWordLift.dHol_dHol_apply`: the first and
  the second derivatives.
* `LaszloHitchin.IsWordLift.eq_one_prod`: the coordinates of the words of the chart.
-/

noncomputable section

open Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

section Fibrewise

variable {T E F : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On the set `U` the map `f` is smooth in the parameter and the point together and holomorphic in
the point. -/
structure IsFibrewiseHolomorphic (U : Set (T × E)) (f : T × E → F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f U
  differentiableAt : ∀ q ∈ U, DifferentiableAt ℂ (fun x => f (q.1, x)) q.2

variable {U : Set (T × E)} {f : T × E → F}

/-- Families of holomorphic maps on a smaller set. -/
theorem IsFibrewiseHolomorphic.mono (hf : IsFibrewiseHolomorphic U f) {U' : Set (T × E)}
    (h : U' ⊆ U) : IsFibrewiseHolomorphic U' f :=
  ⟨hf.contDiffOn.mono h, fun q hq => hf.differentiableAt q (h hq)⟩

/-- The derivatives in the point. -/
theorem IsFibrewiseHolomorphic.fderiv_apply (hf : IsFibrewiseHolomorphic U f) (hU : IsOpen U)
    (e : E) : IsFibrewiseHolomorphic U fun q => fderiv ℂ (fun x => f (q.1, x)) q.2 e := by
  have h1 : ∀ q ∈ U, fderiv ℂ (fun x => f (q.1, x)) q.2 e = fderiv ℝ f q (0, e) := fun q hq => by
    have h2 := ((hf.contDiffOn.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun x => f (q.1, x)) _ q.2 :=
      HasFDerivAt.comp (g := f) (f := fun x => (q.1, x)) q.2 h2 (hasFDerivAt_prodMk_right q.1 q.2)
    have h4 := (hf.differentiableAt q hq).fderiv_restrictScalars ℝ
    rw [h3.fderiv] at h4
    exact (congrArg (fun L : E →L[ℝ] F => L e) h4).symm
  refine ⟨ContDiffOn.congr ((hf.contDiffOn.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    contDiffOn_const) h1, fun q hq => ?_⟩
  have hc : ContinuousAt (fun x => (q.1, x)) q.2 := by fun_prop
  have h2 : ∀ᶠ x in 𝓝 q.2, (q.1, x) ∈ U := hc.eventually (hU.mem_nhds hq)
  have h3 : ContDiffAt ℝ 2 (fun x => f (q.1, x)) q.2 :=
    ((hf.contDiffOn.contDiffAt (hU.mem_nhds hq)).comp q.2
      (f := fun x => (q.1, x)) (by fun_prop)).of_le (by norm_cast)
  have h4 := differentiableAt_fderiv_apply h3 (h2.mono fun x hx => hf.differentiableAt _ hx) e
  refine (DifferentiableAt.comp (𝕜 := ℂ) q.2 (f := fun x => (x, e)) h4
    (by fun_prop)).congr_of_eventuallyEq (h2.mono fun x hx => ?_)
  rw [Function.comp_apply, (hf.differentiableAt _ hx).fderiv_restrictScalars ℝ]
  rfl

/-- Composition with a linear map of the points. -/
theorem IsFibrewiseHolomorphic.comp_clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (hf : IsFibrewiseHolomorphic U f) (ι : E' →L[ℂ] E) {V : Set (T × E')}
    (hV : ∀ q ∈ V, (q.1, ι q.2) ∈ U) : IsFibrewiseHolomorphic V fun q => f (q.1, ι q.2) :=
  ⟨hf.contDiffOn.comp (f := fun q : T × E' => (q.1, ι q.2)) (contDiff_fst.prodMk
    ((ι.restrictScalars ℝ).contDiff.comp contDiff_snd)).contDiffOn hV, fun q hq =>
      DifferentiableAt.comp (g := fun x => f (q.1, x)) q.2 (hf.differentiableAt _ (hV q hq))
        ι.differentiableAt⟩

end Fibrewise

section Values

variable {g N : ℕ} {hN : 2 ≤ N} {E : Type} {E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {K : ℕ}
  {φ : Module.Dual ℂ (vacuumModule hN K)}

/-- The values of a linear form as a function of the homogeneous coordinates are holomorphic. -/
theorem differentiableAt_wordFunction (hL : ∀ f ∈ L, Differentiable ℂ f.2.2) {z : ℂ × E}
    (hz : z.1 ≠ 0) : DifferentiableAt ℂ (wordFunction hN L K φ) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ × E => z.1⁻¹ • z.2) z :=
    (differentiableAt_fst.inv hz).smul differentiableAt_snd
  exact (differentiableAt_fst.pow K).mul
    (DifferentiableAt.comp (g := fun x => φ (loopOrbitVector hN K (wordAt L x))) z
      (differentiableAt_apply_loopOrbitVector hN (fun f hf => hL f hf _) φ) h1)

/-- They are smooth. -/
theorem contDiffAt_wordFunction [FiniteDimensional ℂ E] (hL : ∀ f ∈ L, Differentiable ℂ f.2.2)
    {z : ℂ × E} (hz : z.1 ≠ 0) : ContDiffAt ℝ ∞ (wordFunction hN L K φ) z :=
  (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn (isOpen_ne.preimage continuous_fst)
    (fun _ hw => (differentiableAt_wordFunction hL hw).differentiableWithinAt) z
      hz).contDiffAt.restrict_scalars ℝ

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {B : Set E}
  {L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E' → ℂ))} {U : Set (T × E')}
  {m : T → E → irreducibleModuli g N 0} {m' : T → E' → irreducibleModuli g N 0}
  {σ : T × E' → ℂ × E} {q : T × E'}

/-- The coordinates of words are a family of holomorphic maps. -/
theorem IsWordLift.isFibrewiseHolomorphic (hσ : IsWordLift hN h B L m U L' m' σ) :
    IsFibrewiseHolomorphic U σ :=
  ⟨hσ.contDiffOn, hσ.differentiableAt⟩

/-- **The second derivatives of the values of a vacuum along words** are those of the function of
the homogeneous coordinates, along the derivatives of the coordinates. -/
theorem IsWordLift.dHol_dHol_apply [FiniteDimensional ℂ E] (hσ : IsWordLift hN h B L m U L' m' σ)
    (hL : ∀ f ∈ L, Differentiable ℂ f.2.2) (hq : q ∈ U)
    (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h q.1))) (e e' : E') :
    dHol e (dHol e' fun x => φ (loopOrbitVector hN K (wordAt L' x))) q.2 =
      dHol (fderiv ℂ (fun x => σ (q.1, x)) q.2 e)
          (dHol (fderiv ℂ (fun x => σ (q.1, x)) q.2 e') (wordFunction hN L K φ)) (σ q) +
        dHol (fderiv ℂ (fun x => fderiv ℂ (fun x => σ (q.1, x)) x e') q.2 e)
          (wordFunction hN L K φ) (σ q) := by
  have hc : ContinuousAt (fun x => (q.1, x)) q.2 := by fun_prop
  have hU : ∀ᶠ x in 𝓝 q.2, (q.1, x) ∈ U := hc.eventually (hσ.isOpen.mem_nhds hq)
  have h1 : (fun x => φ (loopOrbitVector hN K (wordAt L' x))) =ᶠ[𝓝 q.2]
      fun x => wordFunction hN L K φ (σ (q.1, x)) := hU.mono fun x hx => hσ.apply_eq _ hx K φ hφ
  have hτ : ContDiffAt ℝ ∞ (fun x => σ (q.1, x)) q.2 :=
    (hσ.contDiffOn.contDiffAt (hσ.isOpen.mem_nhds hq)).comp q.2 (f := fun x => (q.1, x))
      (by fun_prop)
  have hd : ∀ᶠ x in 𝓝 q.2, DifferentiableAt ℂ (fun x => σ (q.1, x)) x :=
    hU.mono fun x hx => hσ.differentiableAt _ hx
  have h2 : dHol e' (fun x => σ (q.1, x)) =ᶠ[𝓝 q.2]
      fun x => fderiv ℂ (fun x => σ (q.1, x)) x e' := hd.mono fun x hx => dHol_eq_fderiv hx e'
  have h3 : dHol e (dHol e' fun x => σ (q.1, x)) q.2 =
      fderiv ℂ (fun x => fderiv ℂ (fun x => σ (q.1, x)) x e') q.2 e :=
    (wirtinger_congr h2).trans (dHol_eq_fderiv
      ((hσ.isFibrewiseHolomorphic.fderiv_apply hσ.isOpen e').differentiableAt q hq) e)
  rw [← h3]
  refine Eq.trans ?_ (dHol_dHol_comp (τ := fun x => σ (q.1, x))
    (contDiffAt_wordFunction hL (hσ.ne_zero q hq)) hτ hd e e')
  exact wirtinger_wirtinger_congr h1 _ _ _ _

/-- The first derivatives of the values of a vacuum along words. -/
theorem IsWordLift.dHol_apply (hσ : IsWordLift hN h B L m U L' m' σ)
    (hL : ∀ f ∈ L, Differentiable ℂ f.2.2) (hq : q ∈ U)
    (hφ : φ ∈ vacuaFibre hN K (mirrorMarking (h q.1))) (e : E') :
    dHol e (fun x => φ (loopOrbitVector hN K (wordAt L' x))) q.2 =
      dHol (fderiv ℂ (fun x => σ (q.1, x)) q.2 e) (wordFunction hN L K φ) (σ q) := by
  have hc : ContinuousAt (fun x => (q.1, x)) q.2 := by fun_prop
  have hU : ∀ᶠ x in 𝓝 q.2, (q.1, x) ∈ U := hc.eventually (hσ.isOpen.mem_nhds hq)
  have h1 : (fun x => φ (loopOrbitVector hN K (wordAt L' x))) =ᶠ[𝓝 q.2]
      fun x => wordFunction hN L K φ (σ (q.1, x)) := hU.mono fun x hx => hσ.apply_eq _ hx K φ hφ
  have h2 := differentiableAt_wordFunction (hN := hN) (K := K) (φ := φ) hL (hσ.ne_zero q hq)
  have h3 := hσ.differentiableAt q hq
  rw [dHol_eq_fderiv h2]
  refine (wirtinger_congr h1).trans ((dHol_eq_fderiv (f := fun x => wordFunction hN L K φ
    (σ (q.1, x))) (DifferentiableAt.comp (g := wordFunction hN L K φ)
      (f := fun x => σ (q.1, x)) q.2 h2 h3) e).trans ?_)
  exact congrArg (fun A : E' →L[ℂ] ℂ => A e) (fderiv_comp q.2 h2 h3)

/-- The coordinates of words with the orbit vectors of the chart. -/
theorem IsWordLift.eq_one_prod {Q : QuantumModuli g N 0} {hh : ∀ y, IsTeichmullerPoint (h y)}
    {W : Set T} (hσ : IsWordLift hN h B L m U L' m' σ) (hC : IsWordChart Q h hh W B L m)
    (hq : q ∈ U) (hy : q.1 ∈ W) {x : E} (hx : x ∈ B) (hm : m q.1 x = m' q.1 q.2)
    (hv : ∀ K, loopOrbitVector hN K (wordAt L' q.2) =
      loopOrbitVector hN K (wordAt L x)) : σ q = (1, x) := by
  have h1 : (σ q).1⁻¹ • (σ q).2 = x :=
    hC.injOn q.1 hy (hσ.mem q hq) hx ((hσ.class_eq q hq).trans hm.symm)
  obtain ⟨M, hM⟩ := exists_forall_apply_ne_zero Q.two_le_genus hN (hh q.1)
  obtain ⟨ρ, hρ, -⟩ := hC.exists_glues q.1 hy x hx
  have h2 : ∀ K, M ≤ K → (σ q).1 ^ K = 1 := fun K hK => by
    obtain ⟨φ, hφ, h0⟩ := hM K hK ρ.1 _ hρ
    have h3 := hσ.apply_eq q hq K φ hφ
    rw [wordFunction, h1, hv] at h3
    exact mul_right_cancel₀ h0 (h3.symm.trans (one_mul _).symm)
  have h3 : (σ q).1 = 1 := by
    have h4 := h2 (M + 1) M.le_succ
    rwa [pow_succ, h2 M le_rfl, one_mul] at h4
  exact Prod.ext h3 (by rwa [h3, inv_one, one_smul] at h1)

end Values

end LaszloHitchin

end
