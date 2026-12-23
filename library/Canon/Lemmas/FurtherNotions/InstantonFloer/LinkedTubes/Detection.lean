/-
One-forms are detected by cylinder functions that vanish near given connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.CompactClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopSeparation

/-!
# Detection away from given connections

At a connection without parallel sections, a one-form orthogonal to the gauge orbit vanishes if the
derivatives along it of all those cylinder functions do that are zero near given connections in
other classes.  For a cut-off of the connections which is zero near the given ones turns all
functions of transports into such functions.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.eq_zero_of_deriv_eval_of_vanishesNear`: the detection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis FurtherProofs.InstantonKnot
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer.Admissible (IsTransverseCurve)
open FarTopology.InstantonClosed (curveTransport curveVariation loopVariation IsFlatPath)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {θ : M → ℂ} {w : Set M}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {P : BifoldBundle A} {g : BifoldMetric A} {B b : FrameOneForm A} {Γ : Set (FrameOneForm A)}

section Frame

variable {hw : IsClosed w} {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)

/-- If the derivatives along a one-form of the cylinder functions that vanish near given connections
are zero, then so are those of the functions of transports that do. -/
theorem loopVariation_eq_zero (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ)
    (h0 : ∀ D : CylinderDatum A univ w, VanishesNear g L Γ D →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) {l : ℕ} {x₀ : offCurve hw}
    {c : Fin l → ℝ → offCurve hw} (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
    (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (q : ℍ[ℝ]) (v : Fin l → ℍ[ℝ]), ‖q‖ = 1 → h (fun j => q * v j * star q) = h v)
    (hnear : ∀ γ ∈ Γ, ∀ᶠ q in 𝓝 fun j => curveTransport (openFrame e _) (σ.form e γ) (c j) 1,
      h q = 0) : loopVariation (openFrame e _) h c (σ.form e B) (σ.read e b) = 0 := by
  obtain ⟨D, -, hD, -, hvan⟩ := exists_seq_cylinderDatum e σ hc hh hinv
  obtain ⟨K, hK, hread⟩ := exists_norm_read_le_of_gram e σ g
  obtain ⟨ε, hε, h1⟩ := hΓ.exists_eval_eq_zero (D := D) fun γ hγ => by
    obtain ⟨ε, hε, hz⟩ := hvan γ (hΓ' γ hγ) (hnear γ hγ)
    refine ⟨ε / K, div_pos hε hK, hz.mono fun n hn B' hB' hg => hn B' hB' fun a u => ?_⟩
    exact (hread (B' - γ) (isOneForm_sub hB' (hΓ' γ hγ)) (ε / K) (by positivity) hg a
      u).trans_eq (mul_div_cancel₀ _ hK.ne')
  exact tendsto_nhds_unique (hD B b hB hb) (tendsto_const_nhds.congr' (h1.mono fun n hn =>
    (h0 (D n) fun γ hγ => ⟨ε, hε, hn γ hγ⟩).symm))

/-- The real parts of the transports round all loops have derivative zero along such a one-form. -/
theorem re_mul_curveVariation_eq_zero [ConnectedSpace M] (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (hB : P.IsConnection B) (hirr : HasNoParallel P B) (hΓ : IsCompactUpToIso g L Γ)
    (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hne : ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ →
      L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B γ) (hb : P.IsOneForm b)
    (h0 : ∀ D : CylinderDatum A univ w, VanishesNear g L Γ D →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) {x₀ : offCurve hw} {c : ℝ → offCurve hw}
    (hc : IsFlatPath x₀ x₀ c) : (curveTransport (openFrame e _) (σ.form e B) c 1 *
      curveVariation (openFrame e _) (σ.form e B) (σ.read e b) c 1).re = 0 := by
  have hBc := isConnection_form e σ hB
  have hbc := isConnection_read e σ hb
  obtain ⟨n, c₁, hc₁, η, hη, hsep⟩ := hΓ.exists_loops e hw σ hwθ hΓ' hB hirr hne x₀
  obtain ⟨κ, hκ, -, hκre, hκ1, hκ0⟩ := exists_loop_cutOff (openFrame e (offCurve hw))
    (S := σ.form e '' Γ) hη (forall_mem_image.2 hsep)
  let T : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := (innerSL ℝ (1 : ℍ[ℝ])).comp (ContinuousLinearMap.proj 0)
  have hT : ∀ v, T v = (v 0).re := fun v => by simp [T, Quaternion.inner_def]
  let H : (Fin (n + 1) → ℍ[ℝ]) → ℝ := fun v => κ (fun j => v j.succ) * T fun _ => v 0
  have hH : ContDiff ℝ ∞ H := (hκ.comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] j.succ)).mul
    (T.contDiff.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ ℍ[ℝ] 0))
  let c' : Fin (n + 1) → ℝ → offCurve hw := Fin.cons c c₁
  have hc' : ∀ j, IsFlatPath x₀ x₀ (c' j) := Fin.cases hc hc₁
  have h1 := loopVariation_eq_zero e σ hB hb hΓ hΓ' h0 hc₁ hκ
    (fun q v hq => hκre _ _ fun j => re_conj_unit hq _)
    fun γ hγ => hκ0 _ (mem_image_of_mem _ hγ) _ fun _ => rfl
  have h2 := loopVariation_eq_zero e σ hB hb hΓ hΓ' h0 hc' hH
    (fun q v hq => by
      simp only [H, hT, re_conj_unit hq]
      rw [hκre _ _ fun j => re_conj_unit hq _]) fun γ hγ => by
        have h3 : Continuous fun (v : Fin (n + 1) → ℍ[ℝ]) (j : Fin n) => v j.succ := by fun_prop
        refine (h3.continuousAt.eventually
          (hκ0 _ (mem_image_of_mem _ hγ) _ fun _ => rfl)).mono fun v hv => ?_
        simp only [H, hv, zero_mul]
  have h3 := (hasDerivAt_loop_line (openFrame e _) (fun j => (hc₁ j).1) hκ hBc hbc).mul
    (hasDerivAt_loop_line (openFrame e _) (c := fun _ : Fin 1 => c) (fun _ => hc.1) T.contDiff
      hBc hbc)
  have h4 := (hasDerivAt_loop_line (openFrame e _) (fun j => (hc' j).1) hH hBc hbc).unique h3
  rw [h2, h1, zero_mul, zero_add, zero_smul, add_zero, hκ1, one_mul, loopVariation, T.fderiv, hT,
    Quaternion.re_neg] at h4
  exact neg_eq_zero.1 h4.symm

include e σ in
/-- The detection for a lift with a frame. -/
theorem eq_zero_of_deriv_eval_of_liftFrame [ConnectedSpace M] (hA : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (hB : P.IsConnection B) (hirr : HasNoParallel P B)
    (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) (hne : ∀ γ ∈ Γ, ∀ τ,
      P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B γ)
    (hb : P.IsOneForm b) (hslice : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (h0 : ∀ D : CylinderDatum A univ w, VanishesNear g L Γ D →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) : b = 0 := by
  have := preconnectedSpace_offCurve hw hwθ
  obtain ⟨ξ, hξ, hξre, hξb⟩ := FarTopology.InstantonClosed.exists_covDeriv_eq_of_re_mul_eq_zero
    (openFrame e _) (isConnection_form e σ hB) (isIrreducible_form e hw σ hwθ hB hirr)
    (isConnection_read e σ hb) fun _ _ =>
      re_mul_curveVariation_eq_zero e σ hwθ hB hirr hΓ hΓ' hne hb h0
  obtain ⟨γ, hγ, hγb, -⟩ := exists_isZeroForm_of_covDeriv e hw σ hwθ hB hb hξ hξre hξb
  exact eq_zero_of_covAdjoint_covDeriv g hA hB hγ hb
    (fun i x hx => funext fun μ => (hγb i x hx μ).symm) hslice

end Frame

include e in
/-- **Detection**: a form orthogonal to the gauge orbit of a connection without parallel sections is
zero if the derivatives along it of all cylinder functions are that vanish near the members of a
compact set of connections in other classes. -/
theorem eq_zero_of_deriv_eval_of_vanishesNear [ConnectedSpace M] (hA : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) {L : SpinLift P (univ \ (∅ ∪ w))} (hB : P.IsConnection B)
    (hirr : HasNoParallel P B) (hΓ : IsCompactUpToIso g L Γ) (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ)
    (hne : ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ → L.IsCompatible L (univ \ (∅ ∪ w)) τ →
      ¬ Carries τ B γ) (hb : P.IsOneForm b)
    (hslice : ∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0)
    (h0 : ∀ D : CylinderDatum A univ w, VanishesNear g L Γ D →
      deriv (fun s : ℝ => D.eval L (B + s • b)) 0 = 0) : b = 0 := by
  have hw := (isClosed_and_isLocallyStraight hwθ).1
  obtain ⟨σ⟩ := nonempty_liftFrame (U := offCurve hw) L
  exact eq_zero_of_deriv_eval_of_liftFrame e σ hA hwθ hB hirr hΓ hΓ' hne hb hslice h0

end FurtherNotions.InstantonFloer.LinkedTubes
