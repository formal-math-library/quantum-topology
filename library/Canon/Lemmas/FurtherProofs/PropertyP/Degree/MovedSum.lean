/-
Sums of transports along paths which are moved by translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Transport

/-!
# Moved sums of transports

The paths from a base point are moved by translations and rotations, and the transports of a fixed
connection along them are summed.  This is a function of the motion and of the end point.

## Main definitions

* `FurtherProofs.PropertyP.movedSum q γ w μ A z x`: the sum of the transports.
* `FurtherProofs.PropertyP.movedDeriv e ρ q γ w μ A x`: its derivatives where the motion follows
  the point.

## Main results

* `FurtherProofs.PropertyP.frameDeriv_comp_prodMk`: derivatives of functions of two variables.
* `FurtherProofs.PropertyP.IsPlaneMotion.contMDiff_movedSum`: the sum is smooth.
* `FurtherProofs.PropertyP.IsPlaneMotion.fderiv_movedSum`: its derivative in the motion.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : Type*} {e : ι → (x : N) → TangentSpace I' x}
  {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function of two variables along a frame. -/
theorem frameDeriv_comp_prodMk {f : P × M → V} {η : N → P} {φ : N → M} {x : N}
    (hf : MDifferentiableAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) f (η x, φ x))
    (hη : MDifferentiableAt I' 𝓘(ℝ, P) η x) (hφ : MDifferentiableAt I' I φ x) (i : ι) :
    frameDeriv e i (fun y => f (η y, φ y)) x =
      fderiv ℝ (fun z => f (z, φ x)) (η x) (frameDeriv e i η x) +
        frameDeriv e i (fun y => f (η x, φ y)) x := by
  have h1 := DFunLike.congr_fun (mfderiv_comp x hf (hη.prodMk hφ)) (e i x)
  have h2 := mfderiv_prod_eq_add_apply (v := mfderiv I' (𝓘(ℝ, P).prod I) (fun y => (η y, φ y)) x
    (e i x)) hf
  have h3 := DFunLike.congr_fun (mfderiv_comp x (g := fun y => f (η x, y))
    (hf.comp (φ x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) hφ) (e i x)
  have h4 := hη.mfderiv_prod hφ
  rw [h4, mfderiv_eq_fderiv] at h2
  refine (h1.trans ?_).trans (h2.trans (congrArg _ h3.symm))
  rw [h4]
  rfl

end Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {x₀ : M} {κ : Type*} [Fintype κ] {q : G → ℍ[ℝ]} {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]}

/-- The sum of the transports from the translate of the base point by `z`, along the translates of
the paths. -/
def movedSum (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ) (μ : ℂ → M → M)
    (A : Fin 4 → M → ℍ[ℝ]) (z : ℂ) (x : M) : ℍ[ℝ] :=
  transportSum q γ w (fun i y => A i (μ z y)) (μ (-z) x)

variable (e ρ) in
/-- The derivatives of the sum of the transports to a moving point, where the paths follow the time
and the angle of this point. -/
def movedDeriv (q : G → ℍ[ℝ]) (γ : κ → PathSystem e G x₀) (w : κ → M → ℝ) (μ : ℂ → M → M)
    (A : Fin 4 → M → ℍ[ℝ]) (x : M) (i : Fin 4) : ℍ[ℝ] :=
  fderiv ℝ (fun z => movedSum q γ w μ A z x) 0 (placeRate e ρ i x) +
    frameDeriv e i (transportSum q γ w A) x

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

theorem movedSum_zero (x : M) : movedSum q γ w μ A 0 x = transportSum q γ w A x := by
  simp only [movedSum, neg_zero, h.zero]

theorem movedSum_add (z z' : ℂ) (x : M) : movedSum q γ w μ A (z + z') x =
    movedSum q γ w μ (fun i y => A i (μ z y)) z' (μ (-z) x) := by
  rw [movedSum, movedSum, neg_add_rev, h.add]
  simp only [h.add]

/-- Two rounds change nothing. -/
theorem periodic_movedSum (x : M) :
    Function.Periodic (fun z => movedSum q γ w μ A z x) (2 * Complex.I) := fun z => by
  have h1 : ∀ y, μ (-(2 * Complex.I)) y = y := fun y => by
    conv_lhs => rw [← h.two_rounds y, h.neg_move]
  simp only [movedSum, neg_add, h.add, h.two_rounds, h1]

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The sums of transports of the moved connections are smooth. -/
theorem contMDiff_transportSum (hw : IsTransportWeight γ w) (hA : IsConnection I q A) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℂ × M => transportSum q γ w (fun i x => A i (μ p.1 x)) p.2 :=
  contMDiff_infty.2 fun n _ => hw.contMDiffAt_transportSum (A := fun z i x => A i (μ z x)) n
    (Eventually.of_forall fun z i => (h.isConnection_comp hA z i).1.continuous)
    (Eventually.of_forall fun z i => (h.isConnection_comp hA z i).2.1)
    fun _ _ _ _ i => (((hA i).1.comp h.contMDiff).of_le (mod_cast le_top)).contMDiffAt

/-- **The moved sums of transports** are smooth. -/
theorem contMDiff_movedSum (hw : IsTransportWeight γ w) (hA : IsConnection I q A) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℂ × M => movedSum q γ w μ A p.1 p.2 :=
  (h.contMDiff_transportSum hw hA).comp (contMDiff_fst.prodMk (h.contMDiff.comp
    ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))

omit h [BoundarylessManifold I M] in
/-- The curvature does not contribute where the connection is flat along the paths. -/
theorem transportSumDeriv_moveForm {he : IsLocalFrameOn I E ∞ e univ} {y : M}
    (hflat : ∀ k, w k y ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      curvature he A i j ((γ k).point (s, y)) = 0) (c : ℂ) :
    transportSumDeriv q γ w A (moveForm he v A c) y = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w k y = 0
  · rw [hk, zero_smul]
  · rw [PathSystem.holonomyDeriv_congr (b := 0) q A fun s hs i =>
      Finset.sum_eq_zero fun j _ => by rw [hflat k hk s hs, smul_zero]]
    simp [PathSystem.holonomyDeriv, transportDeriv, dressed, PathSystem.along]

variable [FiniteDimensional ℝ E]

/-- **The derivative of the moved sums of transports** in the motion. -/
theorem fderiv_movedSum (he : IsLocalFrameOn I E ∞ e univ) (hw : IsTransportWeight γ w)
    (ht : IsTwist e q) (hA : IsConnection I q A) (c : ℂ) (y : M) :
    fderiv ℝ (fun z => movedSum q γ w μ A z y) 0 c =
      transportSumDeriv q γ w A (moveForm he v A c) y +
        (transportSum q γ w A y * moveValue v A c x₀ -
          moveValue v A c y * transportSum q γ w A y) -
        ∑ i, inner ℝ c (v i y) • frameDeriv e i (transportSum q γ w A) y := by
  have hline : ∀ {f : ℂ → ℍ[ℝ]}, DifferentiableAt ℝ f 0 →
      HasDerivAt (fun r : ℝ => f (r * c)) (fderiv ℝ f 0 c) 0 := fun {f} hf => by
    have h1 : HasDerivAt (fun r : ℝ => (r * c : ℂ)) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
    exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r * c : ℂ)) 0
      (by simpa using hf.hasFDerivAt) h1
  have hg := h.contMDiff_transportSum hw hA
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r : ℝ => μ (-(r * c)) y) 0 := by
    have h2 : ContDiff ℝ ∞ fun r : ℝ => -(r * c : ℂ) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).neg
    exact (h.contMDiff.comp (h2.contMDiff.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h0 : ((0 : ℝ) * c : ℂ) = 0 := by simp
  have h2 : HasDerivAt (fun r : ℝ => (r * c : ℂ)) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
  -- the sum over the paths which stay, of the connection which moves
  have h3 := (h.hasDerivAt_transportSum he hw ht hA c y).unique (hline (f := fun z =>
    transportSum q γ w (fun i x => A i (μ z x)) y) ((hg.comp (contMDiff_id.prodMk
      contMDiff_const)).contDiff.differentiable (by simp) 0))
  -- the point
  have h4 : HasDerivAt (fun r : ℝ => transportSum q γ w A (μ (-(r * c)) y))
      (-∑ i, inner ℝ c (v i y) • frameDeriv e i (transportSum q γ w A) y) 0 := by
    have hS : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (transportSum q γ w A) := by
      have h5 := hg.comp (contMDiff_const (c := (0 : ℂ)) |>.prodMk (contMDiff_id (I := I) (M := M)))
      simp only [Function.comp_def, h.zero] at h5
      exact h5
    have h5 := (h.hasVelocityAt (-c) y).hasDerivAt_comp (hS.mdifferentiable (by simp) _)
    simp only [mul_neg, neg_zero, Complex.ofReal_zero, zero_mul, h.zero,
      inner_neg_left, neg_smul, Finset.sum_neg_distrib] at h5
    exact h5
  have key := frameDeriv_comp_prodMk (e := fun (_ : Unit) (_ : ℝ) => (1 : ℝ)) (I' := 𝓘(ℝ, ℝ))
    (hg.mdifferentiable (by simp) (((0 : ℝ) * c : ℂ), μ (-((0 : ℝ) * c)) y))
    h2.differentiableAt.mdifferentiableAt h1 ()
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V),
      frameDeriv (I := 𝓘(ℝ, ℝ)) (fun (_ : Unit) (_ : ℝ) => (1 : ℝ)) () f 0 = deriv f 0 :=
      fun f => by
    have h6 : fderiv ℝ f 0 1 = deriv f 0 := fderiv_apply_one_eq_deriv
    exact (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans h6
  have h5 := (hline (f := fun z => movedSum q γ w μ A z y) (((h.contMDiff_movedSum hw hA).comp
    (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) 0)).deriv
  simp only [hd, h0, neg_zero, h.zero, h2.deriv, h4.deriv] at key
  rw [← h5, h3]
  exact key.trans (sub_eq_add_neg _ _).symm

end IsPlaneMotion

end FurtherProofs.PropertyP
