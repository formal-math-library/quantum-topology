/-
The covering on which a manifold with translations and rotations is turned once by two rounds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.MovedSum
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# The height on the covering

On the covering on which the projection to the line and the circle has a square root, the time and
the angle are one complex number, which is unique up to two rounds.

## Main definitions

* `FurtherProofs.PropertyP.IsPlaneMotion.rootData`: the covering.
* `FurtherProofs.PropertyP.IsPlaneMotion.height`: the time and the angle.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.contMDiff_comp_height`,
  `FurtherProofs.PropertyP.IsPlaneMotion.frameDeriv_comp_height`: periodic functions of the
  height.
-/

open scoped Manifold ContDiff Quaternion Topology
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)

/-- The covering on which the projection has a square root. -/
def rootData : RootData Unit M :=
  ⟨fun _ => ρ, fun _ => h.contMDiff_place.continuous, fun _ => h.place_ne_zero⟩

/-- The time and the angle on the covering, as one complex number. -/
def height (p : h.rootData.Cover) : ℂ := Complex.log (h.rootData.root () p) / Real.pi

variable [IsManifold I ∞ M]

theorem contMDiff_root : ContMDiff I 𝓘(ℝ, ℂ) ∞ (h.rootData.root ()) :=
  RootData.contMDiff_root h.contMDiff_place

omit h in
/-- Derivatives of functions which are lifted to the covering. -/
theorem frameDeriv_comp_proj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    {a : RootData Unit M} {f : M → V} {p : a.Cover} {e : ι → (x : M) → TangentSpace I x}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (a.proj p)) (i : ι) :
    frameDeriv (a.liftFrame e) i (fun p => f (a.proj p)) p = frameDeriv e i f (a.proj p) :=
  frameDeriv_eq_of_mfderiv (RootData.contMDiff_proj (n := ∞) p |>.mdifferentiableAt (by simp))
    (RootData.mfderiv_proj_liftFrame i p) hf

/-- The derivative of the square root. -/
theorem frameDeriv_root (p : h.rootData.Cover) (i : Fin 4) :
    frameDeriv (h.rootData.liftFrame e) i (h.rootData.root ()) p / h.rootData.root () p =
      frameDeriv e i ρ (h.rootData.proj p) / (2 * ρ (h.rootData.proj p)) := by
  have hr := RootData.root_ne_zero (a := h.rootData) () p
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (h.rootData.root ()) p :=
    h.contMDiff_root.mdifferentiable (by simp) p
  have h2 := frameDeriv_fun_mul (h.rootData.liftFrame e) i h1 h1
  have h3 : ∀ p, h.rootData.root () p * h.rootData.root () p = ρ (h.rootData.proj p) := fun p => by
    rw [← pow_two]
    exact RootData.root_sq () p
  simp only [h3] at h2
  rw [frameDeriv_comp_proj (h.contMDiff_place.mdifferentiable (by simp) _)] at h2
  rw [h2, ← h3]
  field_simp
  ring

/-- Smooth branches of the height. -/
theorem exists_height (p : h.rootData.Cover) : ∃ η : h.rootData.Cover → ℂ,
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ η p ∧ η p = h.height p ∧
      (∀ i, frameDeriv (h.rootData.liftFrame e) i η p =
        placeRate e ρ i (h.rootData.proj p)) ∧
      ∀ p', ∃ n : ℤ, h.height p' = η p' + n * (2 * Complex.I) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hr := RootData.root_ne_zero (a := h.rootData) ()
  let F : ℂ → ℂ := fun z => h.height p + Complex.log (z / h.rootData.root () p) / Real.pi
  have hF : HasDerivAt F (1 / (Real.pi * h.rootData.root () p)) (h.rootData.root () p) := by
    have h1 := (((hasDerivAt_id (h.rootData.root () p)).div_const
      (h.rootData.root () p)).clog (by simp [div_self (hr p)])).div_const (Real.pi : ℂ)
        |>.const_add (h.height p)
    refine h1.congr_deriv ?_
    simp only [id, div_self (hr p), div_one]
    field_simp
  have hFs : ContDiffAt ℝ ∞ F (h.rootData.root () p) := by
    have h1 : ContDiffAt ℂ ∞ F (h.rootData.root () p) := contDiffAt_const.add
      (((Complex.contDiffAt_log (by simp [div_self (hr p)])).comp _
        (contDiffAt_id.div_const _)).div_const _)
    exact h1.restrict_scalars ℝ
  refine ⟨fun p' => F (h.rootData.root () p'), hFs.comp_contMDiffAt (h.contMDiff_root p), ?_,
    fun i => ?_, fun p' => ?_⟩
  · simp [F, div_self (hr p)]
  · have h1 := congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L (h.rootData.liftFrame e i p))
      ((hF.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p
        (h.contMDiff_root.mdifferentiable (by simp) p).hasMFDerivAt).mfderiv
    have h2 := h.frameDeriv_root p i
    refine h1.trans ?_
    refine Eq.trans (b := frameDeriv (h.rootData.liftFrame e) i (h.rootData.root ()) p /
      h.rootData.root () p / Real.pi) ?_ ?_
    · show frameDeriv (h.rootData.liftFrame e) i (h.rootData.root ()) p •
        (1 / (Real.pi * h.rootData.root () p)) = _
      rw [smul_eq_mul]
      field_simp
    · rw [h2, placeRate]
      field_simp
  · have h2 : Complex.exp (Complex.log (h.rootData.root () p')) =
        Complex.exp (Complex.log (h.rootData.root () p) +
          Complex.log (h.rootData.root () p' / h.rootData.root () p)) := by
      rw [Complex.exp_add, Complex.exp_log (hr p), Complex.exp_log (hr p'),
        Complex.exp_log (div_ne_zero (hr p') (hr p)), mul_div_cancel₀ _ (hr p)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    simp only [F, height, hn]
    field_simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × M → V}
  (hf : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, V) ∞ f)
  (hf' : ∀ x, Function.Periodic (fun z => f (z, x)) (2 * Complex.I))
include hf hf'

/-- Periodic functions of the height are smooth. -/
theorem contMDiff_comp_height :
    ContMDiff I 𝓘(ℝ, V) ∞ fun p => f (h.height p, h.rootData.proj p) := fun p => by
  obtain ⟨η, hη, -, -, hn⟩ := h.exists_height p
  have h1 : (fun p => f (h.height p, h.rootData.proj p)) = fun p => f (η p, h.rootData.proj p) :=
    funext fun p' => by
      obtain ⟨n, hn⟩ := hn p'
      rw [hn]
      exact (hf' _).int_mul n _
  rw [h1]
  exact hf.contMDiffAt.comp p (hη.prodMk (RootData.contMDiff_proj p))

/-- The derivatives of a periodic function of the height. -/
theorem frameDeriv_comp_height (p : h.rootData.Cover) (i : Fin 4) :
    frameDeriv (h.rootData.liftFrame e) i (fun p => f (h.height p, h.rootData.proj p)) p =
      fderiv ℝ (fun z => f (z, h.rootData.proj p)) (h.height p)
        (placeRate e ρ i (h.rootData.proj p)) +
          frameDeriv e i (fun x => f (h.height p, x)) (h.rootData.proj p) := by
  obtain ⟨η, hη, hηp, hηi, hn⟩ := h.exists_height p
  have h1 : (fun p => f (h.height p, h.rootData.proj p)) = fun p => f (η p, h.rootData.proj p) :=
    funext fun p' => by
      obtain ⟨n, hn⟩ := hn p'
      rw [hn]
      exact (hf' _).int_mul n _
  rw [h1, frameDeriv_comp_prodMk (hf.mdifferentiable (by simp) _) (hη.mdifferentiableAt (by simp))
    (RootData.contMDiff_proj (n := ∞) p |>.mdifferentiableAt (by simp)), hηi, hηp]
  exact congrArg _ (frameDeriv_comp_proj (f := fun x => f (h.height p, x))
    ((hf.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _) i)

end IsPlaneMotion

end FurtherProofs.PropertyP
