/-
The transport form as a field on the space of unitary representations.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameForm
import Canon.Lemmas.FurtherProofs.ThetaMetric.NearbyFrames

/-!
# The transport form near a representation

The words that glue the bundles near a flat unitary bundle have a transport form, a continuous
one-form on the values of the representations.  Along every smooth family of representations the
logarithmic differential of the value of a vacuum at the words is, up to this form, the form of the
vacuum.

## Main results

* `ThetaMetric.IsFrameField.continuousOn_transportForm`: the form is continuous.
* `ThetaMetric.IsFrameField.exists_hasFDerivAt`: the differential of the values of a vacuum.
-/

open FarTopology.ConformalBlocks FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn
open FurtherProofs.LaszloSection Filter Set Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N : ℕ}

/-- The transport form of a word in other parameters. -/
theorem transportForm_comp {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] {v : S → E} {s : S} (hv : DifferentiableAt ℝ v s)
    {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
    (hL : ∀ f ∈ L, DifferentiableAt ℝ f.2.2 (v s))
    (P : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) :
    transportForm s (L.map fun f => (f.1, f.2.1, fun s => f.2.2 (v s))) P =
      (transportForm (v s) L P).comp (fderiv ℝ v s) := by
  induction L generalizing P with
  | nil => rfl
  | cons f L ih =>
    have h1 : fderiv ℝ (fun s => f.2.2 (v s)) s = (fderiv ℝ f.2.2 (v s)).comp (fderiv ℝ v s) :=
      fderiv_comp s (hL f List.mem_cons_self) hv
    rw [List.map_cons, transportForm, transportForm,
      ih fun f hf => hL f (List.mem_cons_of_mem _ hf), h1]
    rfl

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {n : ℕ}
  {J : Set (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ ×
    ((Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → ℂ))}
  {P : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) →
    Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}

namespace IsFrameField

/-- **The transport form is continuous.** -/
theorem continuousOn_transportForm (hP : IsFrameField h n J L P) :
    ContinuousOn (fun y => transportForm y L (P y)) (J ∩ range Rep.value) :=
  (contDiffOn_transportForm hP.isOpen inter_subset_left (by simp) hP.contDiffOn
    (hP.isMatrixFamily.mono zero_le subset_rfl) (m := 0)).continuousOn

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {ρ : T → Rep g N} {t : T}

/-- The frames along a smooth family. -/
theorem exists_isFrameSeries (hP : IsFrameField h n J L P)
    (hρ : ContDiffAt ℝ ∞ (fun s => (ρ s).value) t) (ht : (ρ t).value ∈ J) :
    ∃ S, t ∈ S ∧ IsFrameSeries (fun _ => h) ρ n S
      (L.map fun f => (f.1, f.2.1, fun s => f.2.2 (ρ s).value)) fun s => P (ρ s).value := by
  have h1 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ n (fun s => (ρ s).value) s :=
    (hρ.of_le (by exact_mod_cast le_top)).eventually (by simp)
  obtain ⟨S, hS, hSo, htS⟩ := eventually_nhds_iff.1
    (h1.and (hρ.continuousAt.eventually (hP.isOpen.mem_nhds ht)))
  have h2 : ContDiffOn ℝ n (fun s => (ρ s).value) S := fun s hs => (hS s hs).1.contDiffWithinAt
  refine ⟨S, htS, hSo, ?_, hP.isMatrixFamily.comp h2 fun s hs => ⟨(hS s hs).2, mem_range_self _⟩,
    fun s hs => ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun f hf => ((hP.contDiffOn f hf).of_le le_self_add).comp h2 fun s hs => (hS s hs).2
  · have h3 := hP.isFrameExpansion (ρ s) (hS s hs).2
    rwa [wordAt, List.map_map]

/-- **The differential of the values of a vacuum** along a smooth family: the form of the vacuum and
the transport form. -/
theorem exists_hasFDerivAt [FiniteDimensional ℝ T] (hP : IsFrameField h 1 J L P) (hg : 2 ≤ g)
    {hN : 2 ≤ N} (hh : IsTeichmullerPoint h) {k : ℕ} {φ : Module.Dual ℂ (vacuumModule hN k)}
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h)) (hρ : ContDiffAt ℝ ∞ (fun s => (ρ s).value) t)
    (ht : (ρ t).value ∈ J) (h0 : φ (loopOrbitVector hN k (wordAt L (ρ t).value)) ≠ 0) :
    ∃ β : T →L[ℝ] ℂ,
      (∀ v c, (∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j)
        ((c x * (ρ t).value x) i j) t v) → β v = vacuumForm hN h φ (ρ t).value c) ∧
      HasFDerivAt (fun s => φ (loopOrbitVector hN k (wordAt L (ρ s).value)))
        (-φ (loopOrbitVector hN k (wordAt L (ρ t).value)) • (β + (k : ℂ) •
          (transportForm (ρ t).value L (P (ρ t).value)).comp
            (fderiv ℝ (fun s => (ρ s).value) t))) t := by
  obtain ⟨S, htS, hS⟩ := hP.exists_isFrameSeries hρ ht
  rw [Nat.cast_one, ← zero_add (1 : WithTop ℕ∞)] at hS
  have hw (s : T) : wordAt (L.map fun f => (f.1, f.2.1, fun s => f.2.2 (ρ s).value)) s =
      wordAt L (ρ s).value := by rw [wordAt, List.map_map]; rfl
  have hΨ : ∀ v, ContDiffOn ℝ (0 + 1) (fun _ : T => φ v) S := fun v => contDiffOn_const
  have h1 := (hS.contDiffAt_apply (hN := hN) hΨ htS).differentiableAt (by simp)
  have h2 := transportForm_comp (hρ.differentiableAt (by simp)) (fun f hf => ((hP.contDiffOn f
    hf).contDiffAt (hP.isOpen.mem_nhds ht)).differentiableAt (by simp)) (P (ρ t).value)
  refine ⟨frameForm hN (fun _ => φ) _ _ t, fun v c hc => hS.frameForm_apply hΨ htS (by rwa [hw]) hg
    (.of_forall fun _ => hh) (fun _ _ _ => contDiffAt_const) (fun x i j => ?_)
    (.of_forall fun _ => ⟨rfl, rfl⟩) hc hφ, ?_⟩
  · exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp t
      (contDiffAt_pi.1 hρ x)
  · simp only [hw] at h1
    refine h1.hasFDerivAt.congr_fderiv ?_
    simp only [frameForm, hw]
    rw [← h2, sub_add_cancel, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ h0, one_smul]

end IsFrameField

end ThetaMetric
