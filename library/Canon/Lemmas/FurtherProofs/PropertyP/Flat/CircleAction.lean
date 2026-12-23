/-
Actions of the circle on framed manifolds, and invariant frames.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Invariant frames

Let the line act on a manifold, so that the time one is the action of an element of a group, and let
an angle be given which grows along the orbits.  Then every frame which this element preserves can be
changed to a frame which the whole line preserves.  Nothing is changed where the angle is zero.

## Main definitions

* `FurtherProofs.PropertyP.IsCircleAction I g Θ ζ`: the actions, with their angle.
* `FurtherProofs.PropertyP.TorusEnd.IsCircleEnd`: torus ends on which the line acts by translations.

## Main results

* `FurtherProofs.PropertyP.IsCircleAction.exists_frame`: invariant frames.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

variable (I) in
/-- The line acts on the manifold by the maps `Θ s`, which commute with the group, and `Θ 1` is the
action of `g`.  The map `Θ s` adds `2 π s` to the angle `ζ`. -/
structure IsCircleAction (g : G) (Θ : ℝ → M → M) (ζ : M → ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => Θ z.1 z.2
  zero (x : M) : Θ 0 x = x
  add (s t : ℝ) (x : M) : Θ (s + t) x = Θ s (Θ t x)
  one (x : M) : Θ 1 x = g • x
  smul (k : G) (s : ℝ) (x : M) : Θ s (k • x) = k • Θ s x
  contMDiff_angle : ContMDiff I 𝓘(ℝ, ℂ) ∞ ζ
  norm_angle (x : M) : ‖ζ x‖ = 1
  angle_smul (k : G) (x : M) : ζ (k • x) = ζ x
  angle_apply (s : ℝ) (x : M) : ζ (Θ s x) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) * ζ x

/-- The line moves the torus end along one coordinate, with the speed `ℓ`, and the angle depends on
this coordinate only. -/
def TorusEnd.IsCircleEnd (Φ : TorusEnd e G) (Θ : ℝ → M → M) (ζ : M → ℂ) (ℓ : ℝ) : Prop :=
  ∃ (k : Fin 3) (a : ℝ), |a| * Φ.length k = ℓ ∧
    (∀ s t y, 0 < t → Θ s (Φ.toFun (t, y)) = Φ.toFun (t, y + Pi.single k (s * a))) ∧
    ∀ t t' y y', 0 < t → 0 < t' → y k = y' k → ζ (Φ.toFun (t, y)) = ζ (Φ.toFun (t', y'))

namespace IsCircleAction

variable {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} (h : IsCircleAction I g Θ ζ)
include h

theorem contMDiff_apply (s : ℝ) : ContMDiff I I ∞ (Θ s) :=
  h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

theorem neg_apply (s : ℝ) (x : M) : Θ (-s) (Θ s x) = x := by
  rw [← h.add, neg_add_cancel, h.zero]

theorem apply_neg (s : ℝ) (x : M) : Θ s (Θ (-s) x) = x := by
  rw [← h.add, add_neg_cancel, h.zero]

variable [IsManifold I ∞ M] {ι : Type*} [Fintype ι] {f : ι → (x : M) → TangentSpace I x}

/-- The coefficients of a moved frame are smooth functions. -/
theorem contMDiff_coeff (hf : IsLocalFrameOn I E ∞ f univ) (i : ι) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ι → ℝ) ∞ fun z : ℝ × M => fun k =>
      hf.coeff k (Θ z.1 z.2) (mfderiv I I (Θ z.1) z.2 (f i z.2)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      fun z : ℝ × M => (⟨z.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).comp contMDiff_fst
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      fun z : ℝ × M => (⟨z.2, f i z.2⟩ : TangentBundle I M) :=
    (contMDiffOn_univ.1 (hf.contMDiffOn i)).comp contMDiff_snd
  have h2 := (h.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp (h0.prodMk h1))
  refine ((contMDiff_frame_coeff_totalSpace hf).comp h2).congr fun z => ?_
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod I) I (fun z : ℝ × M => Θ z.1 z.2) z (0, f i z.2) =
      mfderiv I I (Θ z.1) z.2 (f i z.2) := by
    refine (mfderiv_prod_eq_add_apply (h.contMDiff.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  exact funext fun k => congrArg (hf.coeff k (Θ z.1 z.2)) h3.symm

omit [IsManifold I ∞ M] in
/-- The differentials of the action are invertible. -/
theorem bijective_mfderiv (s : ℝ) (x : M) : Bijective (mfderiv I I (Θ s) x) := by
  have h1 (s : ℝ) (x : M) : MDifferentiableAt I I (Θ s) x :=
    (h.contMDiff_apply s).mdifferentiableAt (by simp)
  have h2 (s : ℝ) (x : M) (v : TangentSpace I x) :
      mfderiv I I (Θ (-s)) (Θ s x) (mfderiv I I (Θ s) x v) = v := by
    rw [← mfderiv_comp_apply x (h1 _ _) (h1 _ _), show Θ (-s) ∘ Θ s = id from
      funext (h.neg_apply s), mfderiv_id]
    rfl
  refine ⟨LeftInverse.injective (h2 s x), fun w => ⟨mfderiv I I (Θ (-s)) (Θ s x) w, ?_⟩⟩
  have h3 := h2 (-s) (Θ s x) w
  rwa [neg_neg, h.neg_apply] at h3

/-- **Invariant frames.** -/
theorem exists_frame (hf : IsLocalFrameOn I E ∞ f univ)
    (hfg : ∀ i x, mfderiv I I (fun x : M => g • x) x (f i x) = f i (g • x)) :
    ∃ e : ι → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e univ ∧
      (∀ x, ζ x = 1 → ∀ i, e i x = f i x) ∧
      ∀ s i x, mfderiv I I (Θ s) x (e i x) = e i (Θ s x) := by
  let P (i : ι) (z : ℝ × M) (k : ι) : ℝ :=
    hf.coeff k (Θ z.1 z.2) (mfderiv I I (Θ z.1) z.2 (f i z.2))
  have hP (i s y) : ∑ k, P i (s, y) k • f k (Θ s y) = mfderiv I I (Θ s) y (f i y) :=
    (hf.coeff_sum_eq (fun z => (show TangentSpace I z from mfderiv I I (Θ s) y (f i y)))
      (mem_univ (Θ s y))).symm
  have hd (s : ℝ) (x : M) : MDifferentiableAt I I (Θ s) x :=
    (h.contMDiff_apply s).mdifferentiableAt (by simp)
  -- the coefficients are periodic
  have hper (i x) : Periodic (fun s => P i (s, Θ (-s) x)) 1 := fun s => by
    have h1 : Θ (s + 1) = Θ s ∘ (g • ·) := funext fun y => by rw [h.add, h.one, comp_apply]
    have h2 : g • Θ (-(s + 1)) x = Θ (-s) x := by
      rw [← h.one, ← h.add]
      congr 1
      ring
    have h3 : Θ 1 = fun y : M => g • y := funext h.one
    have h4 := mfderiv_comp_apply (Θ (-(s + 1)) x) (hd s _) (h3 ▸ hd 1 _) (f i _)
    rw [hfg, h2, ← h1] at h4
    have h5 {y z : M} (hyz : y = z) (v : E) (k : ι) : hf.coeff k y v = hf.coeff k z v := by
      rw [hyz]
    exact funext fun k => (congrArg _ h4).trans (h5 ((h.apply_neg _ _).trans
      (h.apply_neg _ _).symm) _ k)
  have hD (i x) {s s' : ℝ} (hs : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * s' : ℝ) * Complex.I)) :
      P i (s, Θ (-s) x) = P i (s', Θ (-s') x) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hs
    have h1 : s = s' + n * 1 := by
      have h1 := congrArg Complex.im hn
      simp at h1
      refine mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_
      linarith
    rw [h1]
    exact (hper i x).int_mul n s'
  -- branches of the angle
  have harg {z : ℂ} (hz : ‖z‖ = 1) :
      Complex.exp ((2 * Real.pi * ((Complex.log z).im / (2 * Real.pi)) : ℝ) * Complex.I) = z := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    rw [mul_div_cancel₀ _ (by positivity), Complex.log_im, h1]
  let σ (x : M) : ℝ := (Complex.log (ζ x)).im / (2 * Real.pi)
  have hσ (x) : Complex.exp ((2 * Real.pi * σ x : ℝ) * Complex.I) = ζ x := harg (h.norm_angle x)
  -- the coefficients are smooth
  have hs (i k) : ContMDiff I 𝓘(ℝ) ∞ fun x => P i (σ x, Θ (-σ x) x) k := by
    have h1 {τ : M → ℝ} {x : M} (hτ : ContMDiffAt I 𝓘(ℝ) ∞ τ x) :
        ContMDiffAt I 𝓘(ℝ) ∞ (fun x => P i (τ x, Θ (-τ x) x) k) x := by
      have h2 : ContMDiffAt I I ∞ (fun x => Θ (-τ x) x) x :=
        (h.contMDiff (-τ x, x)).comp x (f := fun x => (-τ x, x)) (hτ.neg.prodMk contMDiffAt_id)
      exact (contMDiff_pi_space.1 (h.contMDiff_coeff hf i) k _).comp x (f := fun x =>
        (τ x, Θ (-τ x) x)) (hτ.prodMk h2)
    have h2 {z : M → ℂ} (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z) {x : M} (hx : z x ∈ Complex.slitPlane) :
        ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (Complex.log (z x)).im / (2 * Real.pi)) x := by
      have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im / (2 * Real.pi)) (z x) :=
        (Complex.imCLM.contDiff.contDiffAt.comp _
          ((Complex.contDiffAt_log hx).restrict_scalars ℝ)).div_const _
      exact h2.comp_contMDiffAt (hz x)
    intro x
    by_cases h3 : ζ x ∈ Complex.slitPlane
    · exact h1 (h2 h.contMDiff_angle h3)
    have h4 : -ζ x ∈ Complex.slitPlane := (Complex.mem_slitPlane_or_neg_mem_slitPlane
      (norm_ne_zero_iff.1 (by simp [h.norm_angle]))).resolve_left h3
    refine (h1 ((h2 h.contMDiff_angle.neg h4).add (contMDiffAt_const (c := 1 / 2)))
      ).congr_of_eventuallyEq (.of_forall fun x => congrFun (hD i x ((hσ x).trans ?_)) k)
    rw [Pi.add_apply, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      harg ((norm_neg (ζ x)).trans (h.norm_angle x)), show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Complex.exp_pi_mul_I, neg_mul_neg, mul_one]
  let e (i : ι) (x : M) : TangentSpace I x := ∑ k, P i (σ x, Θ (-σ x) x) k • f k x
  have he (i s) {y : M} (hy : ζ y = 1) : e i (Θ s y) = mfderiv I I (Θ s) y (f i y) := by
    have h1 : P i (σ (Θ s y), Θ (-σ (Θ s y)) (Θ s y)) = P i (s, y) := by
      refine (hD i (Θ s y) ((hσ _).trans ?_)).trans (congrArg (fun z => P i (s, z)) (h.neg_apply s y))
      rw [h.angle_apply, hy, mul_one]
    rw [← hP, ← h1]
  have hx (x : M) : ∃ s y, ζ y = 1 ∧ Θ s y = x := by
    refine ⟨σ x, Θ (-σ x) x, ?_, h.apply_neg _ x⟩
    rw [h.angle_apply, ← hσ x, ← Complex.exp_add]
    simp
  refine ⟨e, ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ContMDiffOn.sum_section fun k _ =>
    (hs i k).contMDiffOn.smul_section (hf.contMDiffOn k)⟩, fun x hx i => ?_, fun s i x => ?_⟩
  · obtain ⟨s, y, hy, rfl⟩ := hx x
    simp only [he _ _ hy]
    exact (hf.linearIndependent (mem_univ y)).map' (mfderiv I I (Θ s) y).toLinearMap
      (LinearMap.ker_eq_bot.2 (h.bijective_mfderiv s y).1)
  · obtain ⟨s, y, hy, rfl⟩ := hx x
    simp only [he _ _ hy]
    have h1 := congrArg (Submodule.map (mfderiv I I (Θ s) y).toLinearMap)
      (top_le_iff.1 (hf.generating (mem_univ y)))
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, LinearMap.range_eq_top.2
      (h.bijective_mfderiv s y).2] at h1
    exact h1.ge
  · have h1 := he i 0 hx
    rw [show Θ 0 = id from funext h.zero, mfderiv_id] at h1
    exact h1
  · obtain ⟨t, y, hy, rfl⟩ := hx x
    have h1 := mfderiv_comp_apply y (hd s (Θ t y)) (hd t y) (f i y)
    rw [show Θ s ∘ Θ t = Θ (s + t) from funext fun z => (h.add s t z).symm, ← he _ _ hy,
      ← he _ _ hy] at h1
    rw [← h.add]
    exact h1.symm

end IsCircleAction

end FurtherProofs.PropertyP
