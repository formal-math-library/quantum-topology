/-
The classes of the bundles that words with holomorphic coefficients make.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.WordFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.GluingUnique
import Canon.Lemmas.FurtherProofs.LaszloRigidity.PolarVelocity
import Canon.Lemmas.FurtherProofs.LaszloRigidity.StandardLine

/-!
# Classes of modifications

Near a parameter, words with holomorphic coefficients make irreducible bundles from a given one.
The class of the new bundle is then a holomorphic function of the parameter, however the
representations are chosen.

## Main results

* `LaszloRigidity.differentiableAt_comp_toModuli`: the class is a holomorphic function.
* `LaszloRigidity.isPolarVelocity_mfderiv`: its derivative.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

/-- Proportional matrices conjugate in the same way. -/
theorem conj_smul {N : ℕ} {B B' X : Matrix (Fin N) (Fin N) ℂ} (μ : ℂ) (h : B' = μ • B)
    (hB : IsUnit B.det) (hB' : IsUnit B'.det) : B' * X * B'⁻¹ = B * X * B⁻¹ := by
  have h1 : B' * X = B * X * B⁻¹ * B' := by
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul_cancel_right _ _ hB]
  rw [h1, Matrix.mul_nonsing_inv_cancel_right _ _ hB']

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {ρ₀ : IrreducibleRep g N d}
  {ρ : E → IrreducibleRep g N d} {x₀ : E}
  (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h) (hL : ∀ f ∈ L, ContDiff ℂ ∞ f.2.2)
  (hρ : ∀ᶠ x in 𝓝 x₀, ∃ A, IsModification (mirrorMarking h) (values (tuple ρ₀))
    (values (tuple (ρ x))) (loopMatrix (wordAt L x)) A)

include Q hh hL hρ

/-- The representations can be chosen smooth at one parameter. -/
theorem exists_isModificationFamilyAt_toModuli : ∃ ρ' r A B, ρ' x₀ = ρ x₀ ∧
    IsModificationFamilyAt (fun _ => h) x₀ (values (tuple ρ₀)) L ρ' r A B ∧
      (fun x => (ρ' x).toModuli) =ᶠ[𝓝 x₀] fun x => (ρ x).toModuli := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨A₀, hA₀⟩ := hρ.self_of_nhds
  obtain ⟨r₀, hr₀, B₀, hAB₀⟩ := hA₀.exists_isModificationData Q.two_le_genus hh
  obtain ⟨ρ', r, A, B, h0, hF⟩ := exists_isModificationFamilyAt (h := fun _ => h) (t₀ := x₀)
    (L := L) Q.two_le_genus Q.rank_pos.ne' (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const)
    (fun f hf => ((hL f hf).restrict_scalars ℝ).contDiffAt) (lift_tuple ρ₀) hr₀ hAB₀
  refine ⟨ρ', r, A, B, h0, hF, ?_⟩
  filter_upwards [hF.isModificationData, hρ] with x hx ⟨A', hA'⟩
  obtain ⟨r', hr', B', hAB'⟩ := hA'.exists_isModificationData Q.two_le_genus hh
  exact LaszloHitchin.toModuli_eq_of_isModificationData Q.two_le_genus hh hF.pos hr'
    (fun _ _ => rfl) hx hAB'

/-- The class is a smooth function. -/
theorem contMDiffAt_toModuli : letI := Q.charted
    ContMDiffAt 𝓘(ℝ, E) (𝓡 (moduliDim g N)) ∞ (fun x => (ρ x).toModuli) x₀ := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨ρ', r, A, B, -, hF, e⟩ := exists_isModificationFamilyAt_toModuli Q hh hL hρ
  refine ContMDiffAt.congr_of_eventuallyEq (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) fun x i j => ?_) e.symm
  simpa only [← values_tuple] using
    (contDiffAt_matrix_iff.1 (hF.contDiffAt_value x) i j).contMDiffAt

/-- The derivative of the class, in terms of the matrices of any modification. -/
theorem isPolarVelocity_mfderiv {r : ℝ} (hr : 0 < r) {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hAB : IsModificationData (mirrorMarking h) (values (tuple ρ₀)) (values (tuple (ρ x₀)))
      (wordAt L x₀) r A B) (v : E) : letI := Q.charted
    IsPolarVelocity h (ρ x₀) (fun s => B s * ((loopMatrix (wordAt L x₀) s)⁻¹ *
      fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v) * (B s)⁻¹)
        (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨ρ', r', A', B', h0, hF, e⟩ := exists_isModificationFamilyAt_toModuli Q hh hL hρ
  have h1 := isPolarVelocity_of_isModificationFamilyAt Q.smooth_iff Q.two_le_genus hh
    (fun x => (Matrix.mem_specialUnitaryGroup_iff.1 (tuple ρ₀ x).2).2 ▸ isUnit_one) hF
    (fun f hf => (hL f hf).differentiable (by simp) x₀) v
  rw [e.mfderiv_eq, h0] at h1
  have h2 := hF.isModificationData.self_of_nhds
  rw [h0] at h2
  obtain ⟨u, -, hu, -, hB⟩ := LaszloHitchin.exists_eq_mul_of_isModificationData Q.two_le_genus hh hr
    hF.pos (fun _ _ => rfl) hAB h2
  obtain ⟨μ, rfl⟩ := exists_eq_smul_one (isIrreducible_tuple (ρ x₀)) hu
  refine h1.congr ((IsRegular.of_analyticAt (X := fun _ => 0) analyticAt_const).congr ?_)
  filter_upwards [nhdsWithin_le_nhds hB, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hF.pos)] with s hμ hs hs'
  rw [conj_smul μ (hμ.trans (by rw [Matrix.smul_mul, one_mul])) (hAB.det_disc s hs ▸ isUnit_one)
    (h2.det_disc s hs' ▸ isUnit_one), sub_self]

/-- The derivative of the class is complex linear. -/
theorem mfderiv_toModuli_I_smul (v : E) : letI := Q.charted
    mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ (I • v) =
      Q.complexStructure h hh (ρ x₀).toModuli
        (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) := by
  let := Q.charted
  have hg := Q.two_le_genus
  obtain ⟨A, hA⟩ := hρ.self_of_nhds
  obtain ⟨r, hr, B, hAB⟩ := hA.exists_isModificationData hg hh
  have h1 := isPolarVelocity_mfderiv Q hh hL hρ hr hAB (I • v)
  refine h1.unique hg hh (((isPolarVelocity_mfderiv Q hh hL hρ hr hAB v).I_smul hg hh
    (Q.complexStructureData h hh _).2).congr ((IsRegular.of_analyticAt (X := fun _ => 0)
      analyticAt_const).congr (.of_forall fun s => ?_)))
  rw [map_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, sub_self]

/-- Holomorphic functions of the class are holomorphic functions of the parameter. -/
theorem differentiableAt_comp_toModuli {f : irreducibleModuli g N d → ℂ} : letI := Q.charted
    IsHolomorphicFunctionAt (𝓡 (moduliDim g N)) (fun m v => Q.complexStructure h hh m v) f
      (ρ x₀).toModuli → DifferentiableAt ℂ (fun x => f (ρ x).toModuli) x₀ := by
  let := Q.charted
  intro hf
  have hs := contMDiffAt_toModuli Q hh hL hρ
  have hd : DifferentiableAt ℝ (fun x => f (ρ x).toModuli) x₀ :=
    (hf.1.comp x₀ hs).contDiffAt.differentiableAt (by simp)
  have h1 : ∀ v, fderiv ℝ (fun x => f (ρ x).toModuli) x₀ v = dComplex (𝓡 (moduliDim g N)) f
      (ρ x₀).toModuli (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) :=
    fun v => congrArg (fun L : E →L[ℝ] ℂ => L v) (mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp x₀ (hf.1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))))
  refine differentiableAt_of_fderiv_I_smul hd fun v => ?_
  rw [h1, h1, mfderiv_toModuli_I_smul Q hh hL hρ]
  exact hf.2 _

end LaszloRigidity
