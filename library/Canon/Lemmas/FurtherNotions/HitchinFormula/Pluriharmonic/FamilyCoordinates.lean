/-
Homogeneous coordinates along families of representations of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Disc
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Twist

/-!
# Homogeneous coordinates along families of representations

Sections of the line bundle over the moduli space for `(2, 2, 0)` without common zeros are smooth
along every smooth family of representations, up to a factor, also at the reducible ones.

## Main results

* `FurtherNotions.HitchinFormula.exists_contDiffAt_coordinates`
* `FurtherNotions.HitchinFormula.exists_rawDeriv_eq`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs Topology
open scoped ContDiff Manifold Matrix MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **Homogeneous coordinates along a smooth family of representations** are smooth up to a
factor. -/
theorem exists_contDiffAt_coordinates {Q : QuantumModuli 2 2 0}
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {W : Q.Total → Fin 4 → ℂ} (hW : Continuous W)
    (hWs : ∀ i, (fun p : IrrTotal Q => W p.1 i) ∈ Q.verlindeFibre 1 h hh) (hW0 : ∀ p, W p ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Tip.Rep} {y₀ : E} (hG : ContDiffAt ℝ ∞ (fun y => Tip.quad (G y)) y₀) :
    ∃ Z : E → Fin 4 → ℂ, ContDiffAt ℝ ∞ Z y₀ ∧ Z y₀ ≠ 0 ∧
      ∀ᶠ y in 𝓝 y₀, ∀ p, Q.proj p = Quotient.mk'' (G y) → ∃ a : ℂ, W p = a • Z y := by
  have := nonempty_irrTotal Q
  obtain ⟨U, x, β, F', hU, h0, hF, hx, hs, hβ⟩ := exists_isProjectiveFamily_szego Q
    (T := ℝ) (h := fun _ => h) (fun _ => hh) (fun _ _ _ => contDiff_const) 0
  obtain ⟨P, hP⟩ := hF.exists_eq 0 h0
  obtain ⟨m, hm⟩ := hx 0 h0
  obtain ⟨B, hB⟩ := P.exists_matrix_of_continuous hW hWs
  let Ψ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Q.BundleLift (QuantumModuli.IsTwist χ) := fun χ =>
    (nonempty_bundleLift_isTwist_genusTwo χ).some
  choose A hA using fun χ => P.exists_twistMatrix rfl (Ψ χ)
  obtain ⟨p₀, hp₀⟩ := (isOpenQuotientMap_proj Q).surjective (Quotient.mk'' (G y₀))
  obtain ⟨χ, hχ⟩ := P.exists_twist_ne_zero hA p₀ 0
  obtain ⟨σ, hσ, T, hT, hTm⟩ := exists_twistRep χ
  have key : ∀ {y p}, Q.proj p = Quotient.mk'' (G y) →
      Q.proj ((Ψ χ).toHomeomorph p) = Quotient.mk'' (T (G y)) := fun {y p} hp =>
    (hTm _ _).2 (hp ▸ (Ψ χ).rel_proj p)
  have hD : Quotient.mk'' (T (G y₀)) ∉ spinorLocus h := fun h1 => hχ (by
    rw [← hA, hP]
    exact (hs 0 h0 _).base_eq_zero _ rfl (key hp₀ ▸ h1))
  have hTG : ContDiffAt ℝ ∞ (fun y => entries (T (G y))) y₀ := Tip.contDiffAt_entries (by
    simp only [hT]
    exact (Tip.shift hσ 0).contDiff.contDiffAt.comp y₀ hG)
  have hTc : ContinuousAt (fun y => (Quotient.mk'' (T (G y)) : SpecialUnitaryModuli 2 2 0)) y₀ :=
    isOpenQuotientMap_mk.continuous.continuousAt.comp
      (isInducing_entries.continuousAt_iff.2 hTG.continuousAt)
  -- the coordinates by the determinants of the Szegő kernel at the twisted classes
  have hc : ContDiffAt ℝ ∞ (fun y => szegoCoordinates h x (Quotient.mk'' (T (G y)))) y₀ := by
    have hne : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
    have h1 : ∀ k, ContDiffAt ℝ ∞ (fun y =>
        szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (T (G y)))) y₀ := fun k =>
      (isEntrySmoothAt_szegoDet (T := ℝ) (h := fun _ => h) (t := 0) le_rfl (fun _ => hh)
        (fun _ _ _ => contDiffAt_const) hD (hm.mem _) (hm.mem _)
        fun γ => hm.moebius_ne (hne k) γ).comp (τ := fun _ => 0) (F := fun y => T (G y))
          contDiffAt_const hTG
    refine contDiffAt_pi.2 (Fin.cases contDiffAt_const fun k => ?_)
    exact Complex.conjCLE.contDiff.contDiffAt.comp (f := fun y =>
      szegoDet h (x (k + 1)) (x (k + 2)) (Quotient.mk'' (T (G y)))) y₀ (h1 k)
  have hF : ∀ {y p}, Quotient.mk'' (T (G y)) ∉ spinorLocus h → Q.proj p = Quotient.mk'' (G y) →
      ∃ a : ℂ, W p =
        a • (B * (A χ)⁻¹) *ᵥ szegoCoordinates h x (Quotient.mk'' (T (G y))) := fun {y p} hy hp => by
    have h1 := (hs 0 h0 _).eq_smul ((Ψ χ).toHomeomorph p) rfl (key hp ▸ hy)
    rw [← hP, hA, key hp] at h1
    refine ⟨(A χ *ᵥ P.toFun p) 0, ?_⟩
    rw [← Matrix.mulVec_smul, ← h1, Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (P.isUnit_twistMatrix hA χ)), mul_one, hB]
  refine ⟨fun y => (B * (A χ)⁻¹) *ᵥ szegoCoordinates h x (Quotient.mk'' (T (G y))),
    (LinearMap.toContinuousLinearMap ((B * (A χ)⁻¹).mulVecLin.restrictScalars
      ℝ)).contDiff.contDiffAt.comp y₀ hc, fun h1 => ?_,
    (hTc.eventually ((isClosed_spinorLocus le_rfl hh).isOpen_compl.mem_nhds hD)).mono
      fun y hy p hp => hF hy hp⟩
  obtain ⟨a, ha⟩ := hF hD hp₀
  exact hW0 p₀ (ha.trans ((congrArg (a • ·) h1).trans (smul_zero a)))

/-- **The differential of homogeneous coordinates** `W` on the circle bundle, by that of the
coordinates `Z` along a family `M` of irreducible classes: they agree up to the factor and up to
multiples of the coordinates. -/
theorem exists_rawDeriv_eq {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {W : IrrTotal Q → Fin m → ℂ} (hW : ∀ i, (fun p => W p i) ∈ Q.verlindeFibre 1 h hh)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → irreducibleModuli g n d} {y : E} {Z : E → Fin m → ℂ} :
    letI := Q.charted
    MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g n)) M y → DifferentiableAt ℝ Z y → Z y ≠ 0 →
      (∀ᶠ y' in 𝓝 y, ∀ p, Q.projIrr p = M y' → ∃ a : ℂ, W p = a • Z y') →
      ∀ {p}, Q.projIrr p = M y → ∃ a : ℂ, W p = a • Z y ∧
        ∀ v e, Q.dproj p v = mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) M y e →
          ∃ b : ℂ, rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) W p v =
            a • fderiv ℝ Z y e + b • Z y := by
  let := Q.charted
  have := Q.isManifold
  intro hM hZ hZ0 hWZ p hp
  have hWs : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ W :=
    contMDiff_pi_space.2 fun i => (hW i).1.1
  obtain ⟨σ, hσp, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    (f := Q.projIrr) Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  rw [hp] at hσp hσ hπσ
  subst hσp
  have hσm := (hσ.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hasMFDerivAt_unique ((((Q.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := σ (M y))).comp (M y) hσm).congr_of_eventuallyEq
      (f₁ := id) (hπσ.mono fun m hm => hm.symm)) (hasMFDerivAt_id (M y))
  let dM : E →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) M y
  let dσ : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n + 1)) σ (M y)
  let dW := rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) W (σ (M y))
  have hWd : HasFDerivAt (W ∘ σ ∘ M) (dW.comp (dσ.comp dM)) y :=
    ((hWs.mdifferentiable (by simp) (σ (M y))).hasMFDerivAt.comp y
      (hσm.comp y hM.hasMFDerivAt)).hasFDerivAt
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hZ0
  let α : E → ℂ := fun y => W (σ (M y)) j * (Z y j)⁻¹
  have hα : ∀ᶠ y' in 𝓝 y, W (σ (M y')) = α y' • Z y' := by
    filter_upwards [hWZ, hM.continuousAt.eventually hπσ,
      (continuousAt_pi.1 hZ.continuousAt j).eventually_ne hj] with y' h2 h3 h4
    obtain ⟨a, ha⟩ := h2 _ h3
    simp only [α, ha, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ h4]
  have hαd : DifferentiableAt ℝ α y := by
    have h2 : DifferentiableAt ℝ (fun y => Z y j) y := differentiableAt_pi.1 hZ j
    exact (differentiableAt_pi.1 hWd.differentiableAt j).mul (h2.inv hj)
  have h2 : fderiv ℝ (W ∘ σ ∘ M) y = α y • fderiv ℝ Z y + (fderiv ℝ α y).smulRight (Z y) :=
    ((hαd.hasFDerivAt.smul hZ.hasFDerivAt).congr_of_eventuallyEq hα).fderiv
  refine ⟨α y, hα.self_of_nhds, fun v e hv => ?_⟩
  set u := dσ (dM e)
  have hu : dW u = α y • fderiv ℝ Z y e + fderiv ℝ α y e • Z y := by
    rw [hWd.fderiv] at h2
    exact DFunLike.congr_fun h2 e
  have hvu : Q.dproj (σ (M y)) (v - u) = 0 := by
    obtain ⟨D, -, hD⟩ := exists_dprojL Q (σ (M y))
    have h3 : D v = D u := by
      rw [← hD, ← hD]
      exact hv.trans (DFunLike.congr_fun h1 (dM e)).symm
    rw [hD, map_sub, h3, sub_self]
  have h3 : dW (v - u) = (-(Q.θ (σ (M y)) (v - u) : ℝ) * Complex.I) • W (σ (M y)) :=
    funext fun i => by
      have h4 := mfderiv_of_dproj_eq_zero ((hW i).2.1 (σ (M y))) hvu
      have h5 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).hasMFDerivAt
        (x := W (σ (M y)))).comp (σ (M y))
          (hWs.mdifferentiable (by simp) (σ (M y))).hasMFDerivAt
      refine Eq.trans ?_ (h4.trans ?_)
      · exact (congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => A (v - u))
          h5.mfderiv).symm
      · simp
  refine ⟨fderiv ℝ α y e + -(Q.θ (σ (M y)) (v - u) : ℝ) * Complex.I * α y, ?_⟩
  have h4 : dW v = dW (v - u) + dW u := by rw [← map_add, sub_add_cancel]
  refine h4.trans ?_
  rw [hu, h3, hα.self_of_nhds, smul_smul, add_smul]
  abel

end FurtherNotions.HitchinFormula
