/-
The terms on a torus end detect the cokernel of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.BoxDetection
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndSpan
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathEquation

/-!
# Detection by the terms on a torus end

Far out on a torus end the holonomies along three translations span the imaginary quaternions, for
every solution.  So a form orthogonal to the range of the linearised equation and to all terms which
are given by these holonomies vanishes on an open set, and by unique continuation it is zero.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.eq_zero_of_terms`: detection.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A : Fin 4 → M → ℍ[ℝ]} {C C₁ : ℝ≥0} {ht : IsTwist e q} {hA : IsConnection I q A}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)} {hC : IsEmbedded he q C}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The product with the value of a perturbation. -/
theorem inner_perturbationForm (w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
    {R : Perturbation (I := I) e q} (hR : frameVolume e R.support ≠ ⊤) :
    ⟪w, perturbationForm hA hR⟫ = ∫ x, ⟪w.1 x, selfDualForm (R.toFun A) x⟫ ∂frameVolume e := by
  refine (L2.inner_def (𝕜 := ℝ) w.1 (perturbationForm hA hR).1).trans (integral_congr_ae ?_)
  filter_upwards [(memLp_perturbation hA hR).coeFn_toLp] with x hx
  exact congrArg (⟪w.1 x, ·⟫) hx

variable {κ : Type*} [Finite κ] {τ σ : M → ℝ} {Φ : κ → TorusEnd e G} {r : ℝ} {S : Slicing G he τ r}

/-- **The terms on a torus end detect the cokernel** of the linearised equation at every
solution. -/
theorem IsTorusTime.eq_zero_of_terms [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    (h : IsTorusTime τ Φ) (hq : HasNoInvariants q) (k : κ) (hσ : IsExhaustion e σ) {B : ℝ}
    (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) {K : ℝ} (hK : ∀ i x, ‖A i x‖ ≤ K)
    (hgap : HasGap (I := I) e q A C₁) (hsol : IsSolution he P A) (hP : P.IsSlicedBy S) {T₀ : ℝ}
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ J, ⟪w, sliceDeriv P ht hA hm hC hd 0 J⟫ = 0)
    (hR : ∀ R : FiniteTerm I e q, (∃ a b, T₀ ≤ a ∧ R.1.IsTorusTerm (Φ k) (Icc a b)) →
      ⟪w, perturbationForm hA R.2⟫ = 0) : w = 0 := by
  obtain ⟨g, hg, h1⟩ := h.exists_forall_linearIndependent_holonomy he ht hq k
  obtain ⟨t₀, ht₀⟩ := h1 A hA hsol.integrable (r + 1) fun x hx i => by
    have h2 := hsol.selfDualCurvature_add i x
    rwa [P.eq_zero i fun h3 => (hP.le_of_mem x h3).not_gt (by linarith), add_zero] at h2
  set s : ℝ := max (max 2 t₀) (max (r + 1) (T₀ + 1))
  have h2 : 2 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hs : t₀ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hsr : r + 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsT : T₀ + 1 ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  set γ := (Φ k).segments h2 (hg 0)
  obtain ⟨f, hf, hf'⟩ := w.2
  have hw0 := ae_apply_zero_eq_zero ht hA hm hC hd hσ hB hK hgap hsol hw
  have h3 := γ.ae_eq_zero_of_integral_term ht he
    (h := fun j => ((Φ k).segments h2 (hg j)).holonomy q A)
    (fun j => PathFamily.contDiff_holonomy hA) (ht₀ s h2 hs) hf' ((Lp.memLp w.1).ae_eq hf)
    (by filter_upwards [hw0, hf] with x hx hx' using hx' ▸ hx) fun j v hv => by
      obtain ⟨R, hR1, hR2⟩ := (Φ k).exists_isTorusTerm ht he h2 (hg j) (w := v) fun i =>
        ⟨(hv i).contDiff, (hv i).hasCompactSupport, (hv i).tsupport_subset⟩
      have h4 : Icc (s - 1) (s + 1) ⊆ Ioi 0 := fun u hu => by
        show 0 < u
        linarith [hu.1]
      have h5 := hR1.support_ne_top h he isCompact_Icc h4 subset_rfl
      rw [← hR ⟨R, h5⟩ ⟨_, _, by linarith, hR1⟩, inner_perturbationForm]
      refine integral_congr_ae ?_
      filter_upwards [hf] with x hx
      rw [hx, hR2]
      rfl
  have h4 : ∀ p ∈ γ.box, τ (γ.coord p) = p 0 := fun p hp => by
    have h5 := (Φ k).one_lt_of_mem_closure_cube h2 (subset_closure hp)
    refine (congrArg τ ((Φ k).globalCoord_of_one_le h5.le)).trans (h.apply_coord k ?_)
    exact one_pos.trans h5
  obtain ⟨Ψ, -, hΨ, -⟩ := γ.exists_partialDiffeomorph he
  have h5 : Pi.single 0 s ∈ γ.box := Metric.mem_ball_self (Φ k).radius_pos
  have h6 : r < τ (γ.coord (Pi.single 0 s)) := by
    rw [h4 _ h5, Pi.single_eq_same]
    linarith
  have h7 : IsOpen (γ.coord '' γ.box) := hΨ ▸ Ψ.open_target
  exact hP.isSliced.eq_zero S.isNeckSystem (fun l g x hx => S.time_smul l g x hx) hσ hB hw h7
    ⟨_, S.mem_free _ h6, mem_image_of_mem _ h5⟩
    (by filter_upwards [h3, hf] with x hx hx' hxO using hx'.trans (hx hxO))

end FurtherProofs.PropertyP
