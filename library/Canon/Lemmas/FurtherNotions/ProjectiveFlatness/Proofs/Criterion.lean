/-
A connection in the Verlinde bundle has scalar curvature exactly when it is flat in the
projectivised bundle.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.Formula
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.Curvature

/-!
# Scalar curvature and flatness in the projectivised Verlinde bundle

The connection `∇̂ = ∇̂ᵗ - u` preserves the Verlinde bundle exactly when the operators `u` solve the
equation that says so.  Its curvature is a scalar two-form exactly when the connection that it
induces in the projectivised bundle is flat: through every non-zero vector passes a smooth section
whose covariant derivatives are multiples of it.

## Main results

* `FurtherNotions.ProjectiveFlatness.preservesVerlindeBundle_iff`
* `FurtherNotions.ProjectiveFlatness.hasScalarCurvature_iff`
-/

open FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherNotions.ProjectiveFlatness

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)}

section

variable (hQ : HasFlatVerlindeBundles Q)

include hQ

/-- A smooth section of the Verlinde bundle passes through every vector. -/
theorem exists_smoothSection {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.verlindeFibre k h hh) :
    ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s := by
  rcases eq_or_ne s 0 with rfl | hne
  · exact ⟨0, ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl, fun _ _ => contMDiff_const⟩, rfl⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨u, hu, -⟩ := hQ.exists_isProjectivelyFlat k
  obtain ⟨S, hS, -, hSh⟩ := exists_smooth_isFlatSection hu.toIsConnectionForm
    hQ.differentiableAt (hQ.hasSmoothFrames k) C (hQ.hasSmoothFlatSections hu) hh hs hne
  exact ⟨S, hS, hSh⟩

/-- Operators that give a connection in the Verlinde bundle solve the equation of a connection
form. -/
theorem isConnectionForm (hu : Q.PreservesVerlindeBundle k u) : Q.IsConnectionForm k u := by
  obtain ⟨u₀, hu₀, -⟩ := hQ.exists_isProjectivelyFlat k
  have hc₀ := hu₀.toIsConnectionForm
  have key : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
      ∃ f ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u (c t) (markingVelocity c t) s = u₀ (c t) (markingVelocity c t) s + f :=
    fun c hc t s hs => by
      obtain ⟨S, hS, rfl⟩ := exists_smoothSection hQ (hc.1 t) hs
      refine ⟨_, sub_mem ((preservesVerlindeBundle hc₀ hQ.differentiableAt
        (hQ.hasSmoothFrames k)).2 S hS c hc t) (hu.2 S hS c hc t), funext fun p => ?_⟩
      simp [derivSubOperator]
  refine { hu.1 with
    dbar_eq := fun c hc t s hs p w w' w'' hw' hw'' => ?_
    continuous_extension := fun c hc t s hs => ?_ }
  · obtain ⟨f, hf, e⟩ := key c hc t s hs
    have h := hc₀.dbar_eq c hc t s hs p w w' w'' hw' hw''
    have hf' : Q.cov k f p w' = Complex.I * Q.cov k f p w := hf.2.1 p w w' hw'
    have hu₀s := (hc₀.mem_smoothSections c hc t s hs.1).1
    rw [e, Q.cov_add k hu₀s hf.1.1, Q.cov_add k hu₀s hf.1.1, hf']
    linear_combination h
  · obtain ⟨f, ⟨-, -, F, hF, hFf⟩, e⟩ := key c hc t s hs
    obtain ⟨G, hG, hGs⟩ := hc₀.continuous_extension c hc t s hs
    exact ⟨G + F, hG.add hF, fun p => by simp [e, hGs, hFf]⟩

/-- A connection in the Verlinde bundle with scalar curvature is projectively flat. -/
theorem isProjectivelyFlat (hu : Q.HasScalarCurvature k u) : IsProjectivelyFlat Q k u := by
  obtain ⟨α, -, -, hα⟩ := hu.2
  intro Γ hΓ S hS hSV σ τ
  obtain ⟨Φ, hΦ⟩ := exists_curvature_eq (isConnectionForm hQ hu.1) hQ.differentiableAt
    (hQ.hasSmoothFrames k) hΓ (σ, τ)
  obtain ⟨T, hT, hTs⟩ := exists_smoothSection hQ ((hΓ.1 σ).1 τ) (hSV σ τ)
  have h := (hΦ (fun z => S z.1 z.2) (fun p => contMDiff_iff_contDiff.1
    (hS.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))) fun z => hSV z.1 z.2).1
  have h' := (hΦ (fun z => T (Γ z.1 z.2)) (QuantisationTheory.contDiff_section hT hΓ)
    fun _ => hT.1 _ _).1
  refine ⟨α (Γ σ τ) (markingVelocity (fun σ' => Γ σ' τ) σ) (markingVelocity (Γ σ) τ),
    fun p => (congrFun h p).trans ?_⟩
  have e := hα Γ hΓ T hT σ τ p
  rw [hTs] at e
  exact ((congrFun h' p).trans (congrArg (fun s => Φ s p) hTs)).symm.trans e

end

variable (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0))

include hd

/-- **Which operators give a connection in the Verlinde bundle**: `∇̂ᵗ - u` preserves the Verlinde
bundle `V_k` exactly when the operators `u(v)` solve the equation
`(√-1/2) J'∇¹·⁰ s + ∇⁰·¹(u(v)s) = 0` at its vectors `s`. -/
theorem preservesVerlindeBundle_iff : Q.PreservesVerlindeBundle k u ↔ Q.IsConnectionForm k u :=
  have hQ : HasFlatVerlindeBundles Q := HitchinOperator.hasFlatVerlindeBundles hd
  ⟨isConnectionForm hQ, fun hu =>
    preservesVerlindeBundle hu hQ.differentiableAt (hQ.hasSmoothFrames k)⟩

/-- **Scalar curvature is flatness in the projectivised bundle.**  A connection `∇̂ = ∇̂ᵗ - u` in
the Verlinde bundle `V_k` has a scalar two-form as its curvature exactly when through every non-zero
vector passes a smooth section of `V_k` without zeros that is covariantly constant in `P(V_k)`: its
covariant derivative along every path is a multiple of it. -/
theorem hasScalarCurvature_iff : Q.HasScalarCurvature k u ↔ Q.PreservesVerlindeBundle k u ∧
    ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 → ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s ∧
      (∀ h', IsTeichmullerPoint h' → S h' ≠ 0) ∧ ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ,
        ∃ a : ℂ, derivSubOperator markingVelocity u S c t = a • S (c t) := by
  have hQ : HasFlatVerlindeBundles Q := HitchinOperator.hasFlatVerlindeBundles hd
  have hJ := hQ.differentiableAt
  have hfr := hQ.hasSmoothFrames k
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  refine ⟨fun hu => ⟨hu.1, fun h hh s hs hne => ?_⟩, fun ⟨hp, hT⟩ =>
    hasScalarCurvature (isConnectionForm hQ hp) hJ hfr C fun h hh s hs hne => ?_⟩
  · have hu' := isConnectionForm hQ hu.1
    have hT : HasSmoothFlatSections Q k u := fun h hh s hs hne =>
      exists_isFlatSection hu' hJ hfr (isProjectivelyFlat hQ hu) C
        (fun h h' e => complexStructure_congr Q e) hh hs hne
    obtain ⟨S, hS, hSf, hSh⟩ := exists_smooth_isFlatSection hu' hJ hfr C hT hh hs hne
    refine ⟨S, hS, hSh, fun h' hh' => (hSf.1 h' hh').2, fun c hc t => ?_⟩
    obtain ⟨a, ha⟩ := hSf.2.2 c hc t
    exact ⟨a, funext fun p => by simp [derivSubOperator, (ha p).deriv]⟩
  · obtain ⟨S, hS, hSh, hS0, hSf⟩ := hT h hh s hs hne
    have hsm : ∀ c, IsSmoothMarkingCurve c →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          fun q : ℝ × IrrTotal Q => S (c q.1) q.2 := fun c hc =>
      (hS.2.2 _ (isSmoothMarkingFamily_const hc)).comp
        (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)
    refine ⟨S, ⟨fun h' hh' => ⟨hS.1 h' hh', hS0 h' hh'⟩,
      fun h' h'' _ _ e => ⟨1, by rw [one_smul, hS.2.1 h' h'' e]⟩, fun c hc t => ?_⟩, hSh, hsm⟩
    obtain ⟨a, ha⟩ := hSf c hc t
    refine ⟨a, fun p => ?_⟩
    have hd := ((contMDiff_iff_contDiff.1 ((hsm c hc).comp
      (contMDiff_id.prodMk (contMDiff_const (c := p))))).differentiable (by simp) t).hasDerivAt
    refine hd.congr_deriv ?_
    have h := congrFun ha p
    simp only [derivSubOperator, Pi.smul_apply, smul_eq_mul] at h
    exact (sub_eq_iff_eq_add'.1 h)

end FurtherNotions.ProjectiveFlatness

end
