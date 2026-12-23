/-
Classes of glued bundles as holomorphic functions of the coefficients of the words.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families

/-!
# Bundles glued by words with holomorphic coefficients

Over a fixed surface, the class of the bundle glued by a word is a holomorphic function of the
coefficients of the word, for the complex structure of the surface on the moduli space.

## Main results

* `LaszloHitchin.formInner_eq_residue_of_isWordFamilyAt`: tangent vectors of families as residues.
* `LaszloRoute.IsWordFamilyAt.mfderiv_I_smul`: the differential of the class is complex linear.
-/

open Complex Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open TopologicalRecursion (residue)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {x₀ : E}

/-- The adjugate of a meromorphic matrix function is meromorphic. -/
theorem meromorphicAt_adjugate {M : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hM : ∀ i j, MeromorphicAt (fun s => M s i j) z) (i j : Fin N) :
    MeromorphicAt (fun s => (M s).adjugate i j) z := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
  refine MeromorphicAt.fun_sum fun σ _ => (MeromorphicAt.const _ z).fun_mul
    (MeromorphicAt.fun_prod fun k _ => ?_)
  split_ifs
  · exact MeromorphicAt.const _ z
  · exact hM _ _

/-- The loops of a word with holomorphic coefficients are holomorphic functions of the parameter.
Their entries and the derivatives of these are meromorphic functions of the point. -/
theorem loopMatrix_wordAt (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) :
    (∀ s, DifferentiableAt ℂ (fun x => loopMatrix (wordAt L x) s) x₀) ∧
      (∀ i j, MeromorphicAt (fun s => loopMatrix (wordAt L x₀) s i j) 0) ∧
      ∀ v i j, MeromorphicAt
        (fun s => fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v i j) 0 := by
  induction L with
  | nil =>
    refine ⟨fun s => differentiableAt_const _, fun i j => MeromorphicAt.const _ 0, fun v i j => ?_⟩
    have h1 : ∀ s, fderiv ℂ (fun x : E => loopMatrix (wordAt (N := N) [] x) s) x₀ = 0 := fun s =>
      fderiv_const_apply _
    simp only [h1]
    exact MeromorphicAt.const _ 0
  | cons f L ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
    let S : ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℂ f.1.1.1 f.1.1.2)
    have h4 := fun s => (((S.hasFDerivAt.comp x₀ ((hL f List.mem_cons_self).hasFDerivAt.mul_const
      (s ^ f.2.1))).const_add 1).mul' (h1 s).hasFDerivAt)
    have h5 : ∀ c : ℂ, ∀ i j, MeromorphicAt (fun s : ℂ => S (c * s ^ f.2.1) i j) 0 := fun c i j => by
      change MeromorphicAt (fun s => Matrix.single f.1.1.1 f.1.1.2 (c * s ^ f.2.1) i j) 0
      simp only [Matrix.single_apply]
      split_ifs
      · exact (MeromorphicAt.const c 0).fun_mul ((MeromorphicAt.id 0).fun_zpow _)
      · exact MeromorphicAt.const 0 0
    have h6 := fun i j => (MeromorphicAt.const ((1 : Matrix (Fin N) (Fin N) ℂ) i j) 0).fun_add
      (h5 (f.2.2 x₀) i j)
    have h7 : ∀ {M M' : ℂ → Matrix (Fin N) (Fin N) ℂ}, (∀ i j, MeromorphicAt (fun s => M s i j) 0) →
        (∀ i j, MeromorphicAt (fun s => M' s i j) 0) →
          ∀ i j, MeromorphicAt (fun s => (M s * M' s) i j) 0 := fun hM hM' i j => by
      simp only [Matrix.mul_apply]
      exact MeromorphicAt.fun_sum fun k _ => (hM i k).fun_mul (hM' k j)
    refine ⟨fun s => (h4 s).differentiableAt, h7 h6 h2, fun v i j => ?_⟩
    refine ((h7 h6 (h3 v) i j).fun_add (h7 (h5 (fderiv ℂ f.2.2 x₀ v)) h2 i j)).congr
      (Eventually.of_forall fun s => ?_)
    refine Eq.trans ?_
      (congrArg (fun D : E →L[ℂ] Matrix (Fin N) (Fin N) ℂ => D v i j) (h4 s).fderiv).symm
    beta_reduce
    rw [mul_comm (fderiv ℂ f.2.2 x₀ v)]
    rfl

/-- The logarithmic derivatives of loops with holomorphic coefficients are meromorphic. -/
theorem meromorphicAt_logDeriv_loopMatrix (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) (v : E)
    (i j : Fin N) : MeromorphicAt (fun s => ((loopMatrix (wordAt L x₀) s)⁻¹ *
      fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v) i j) 0 := by
  obtain ⟨-, h2, h3⟩ := loopMatrix_wordAt hL
  simp only [Matrix.inv_def, LaszloLoops.det_loopMatrix, Ring.inverse_one, one_smul,
    Matrix.mul_apply]
  exact MeromorphicAt.fun_sum fun k _ => (meromorphicAt_adjugate h2 i k).fun_mul (h3 v k j)

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : E → IrreducibleRep g N 0} {r : ℝ}
  {A B : E → ℂ → Matrix (Fin N) (Fin N) ℂ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N 0)]
  [IsManifold (𝓡 (moduliDim g N)) ∞ (irreducibleModuli g N 0)]
  {T : (ρ x₀).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N))}
  {χ : ℂ → ℝ} {ψ b : ℂ → Matrix (Fin N) (Fin N) ℂ} {v : E}

/-- **Tangent vectors of families of glued bundles as residues.**  The inner product of the
derivative of the class with a holomorphic form is the residue of the pairing of the form with the
logarithmic derivative of the loops. -/
theorem formInner_eq_residue_of_isWordFamilyAt (hA : IsModuliAtlas g N 0) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hF : IsWordFamilyAt (fun _ => h) x₀ L ρ r A B)
    (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) (hT : IsTangentMap (ρ x₀) T)
    (hχ : IsCutoff (markingHom h) χ) (hψ : IsAdjointDifferential h (ρ x₀) ψ)
    (hb : IsTangentForm h (ρ x₀)
      (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) b) :
    formInner χ ψ b = Real.pi * residue (fun s => ((B x₀ s)⁻¹ * star (ψ (mirror (I + s))) * B x₀ s *
      ((loopMatrix (wordAt L x₀) s)⁻¹ *
        fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v)).trace) 0 := by
  obtain ⟨h1, -⟩ := loopMatrix_wordAt hL
  have hdet : ∀ s, IsUnit (loopMatrix (wordAt L x₀) s).det := fun s => by
    rw [LaszloLoops.det_loopMatrix]
    exact isUnit_one
  have hval : ∀ q x, Rep.value (ρ q).1 x = (ρ q).holonomy (FreeGroup.of x) := fun q x => by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, Rep.value]
  have hS : IsSmoothFamilyAt 𝓘(ℝ, E) ρ x₀ := fun x i j => by
    simpa only [hval] using (hF.contDiffAt_value x i j).contMDiffAt
  obtain ⟨k, hk, hkv⟩ := exists_velocityCocycle hA (by omega) hS hT v
  rw [hkv] at hb
  have hc : ContDiff ℝ ∞ fun τ : ℝ => x₀ + τ • v := by fun_prop
  have hp : x₀ + (0 : ℝ) • v = x₀ := by rw [zero_smul, add_zero]
  have hct : Tendsto (fun τ : ℝ => x₀ + τ • v) (𝓝 0) (𝓝 x₀) := by
    simpa only [hp] using hc.continuous.tendsto 0
  have hcz : ∀ z : ℂ, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => (x₀ + q.1 • v, q.2)) (0, z) := fun z => by
    fun_prop
  have key := formInner_eq_residue (ρ := ρ x₀) (t := 0) (r := r)
    (R := fun τ x => Rep.value (ρ (x₀ + τ • v)).1 x)
    (w := fun τ => wordAt L (x₀ + τ • v)) (A := fun τ => A (x₀ + τ • v))
    (B := fun τ => B (x₀ + τ • v)) (X := fun s => (loopMatrix (wordAt L x₀) s)⁻¹ *
        fderiv ℂ (fun x => loopMatrix (wordAt L x) s) x₀ v) hg hh (hct.eventually hF.isGluingData)
    (fun z hz hz' i j => ?_) hF.pos (Eventually.of_forall fun s => ?_) hχ hψ hT hb
    (fun x => by rw [hp, hval]) (fun x => ?_) (fun i j => ?_) fun i j => ?_
  · simpa only [hp] using key
  · have h4 := (hF.contDiffAt_upperHalfPlane z hz hz' i j).of_le (m := 2) ENat.LEInfty.out
    exact ContDiffAt.comp (0, z) (g := fun q : E × ℂ => A q.1 q.2 i j) (by rwa [hp]) (hcz z)
  · have h4 : HasDerivAt (fun τ : ℝ => x₀ + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    rw [hp, Matrix.mul_nonsing_inv_cancel_left _ _ (hdet s)]
    exact ((h1 s).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h4 hp.symm
  · simpa only [hp, hval] using hk x
  · have h4 := (hF.contDiffAt_disc i j).of_le (m := 2) ENat.LEInfty.out
    exact ContDiffAt.comp (0, 0) (g := fun q : E × ℂ => B q.1 q.2 i j) (by rwa [hp]) (hcz 0)
  · exact meromorphicAt_logDeriv_loopMatrix hL v i j

end LaszloHitchin

namespace LaszloRoute

open LaszloHitchin

variable {g N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))} {x₀ : E}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : E → IrreducibleRep g N 0} {r : ℝ}
  {A B : E → ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- **The class of a glued bundle is a holomorphic function of the coefficients** of the word. -/
theorem IsWordFamilyAt.mfderiv_I_smul (Q : QuantumModuli g N 0) (hh : IsTeichmullerPoint h)
    (hF : IsWordFamilyAt (fun _ => h) x₀ L ρ r A B)
    (hL : ∀ f ∈ L, DifferentiableAt ℂ f.2.2 x₀) (v : E) :
    letI := Q.charted
    (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ (I • v) :
      EuclideanSpace ℝ (Fin (moduliDim g N))) =
        Q.complexStructure h hh (ρ x₀).toModuli
          (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v) := by
  let := Q.charted
  have := Q.isManifold
  have hA : IsModuliAtlas g N 0 := Q.smooth_iff
  have hg := Q.two_le_genus
  obtain ⟨T, hT⟩ := hA.exists_isTangentMap (by omega) (ρ x₀)
  have hJ := (Q.complexStructureData h hh (ρ x₀).toModuli).2
  have hp := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  obtain ⟨f, -, hf, -⟩ := IsTangentForm.exists_holomorphic hT hg hh hJ
  refine sub_eq_zero.1 (((hf _).sub ((hf _).I_smul hg hh hJ)).eq_zero_of_formInner
    (markingHom_of hg hh) hp hχ hg hh fun ψ hψ => ?_)
  have h1 := fun v => formInner_eq_residue_of_isWordFamilyAt hA hg hh hF hL hT hχ hψ (v := v) (hf _)
  have h2 := hχ.formInner_add_smul (differentiableOn_of_isAdjointDifferential hψ).continuousOn
    (hf (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ (I • v))).continuousOn
    (hf (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (fun x => (ρ x).toModuli) x₀ v)).continuousOn (-I)
  simp only [neg_smul, ← sub_eq_add_neg] at h2
  refine h2.trans ?_
  rw [h1, h1]
  simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [TopologicalRecursion.residue_const_mul (meromorphicAt_trace_conj
    hF.isGluingData.self_of_nhds hF.pos hψ (meromorphicAt_logDeriv_loopMatrix hL v))]
  ring

end LaszloRoute

end
