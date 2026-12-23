/-
The parts in the planes of the discs between the lines and the shifted submanifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Vertices

/-!
# Discs over the planes

The structures cover multiplication by `i` on the planes, so the parts of a disc in the planes are
holomorphic functions.  Between the lines `x + y = 0` and the shifted submanifold each of them goes
from the real axis to the imaginary one, or stands still.

## Main results

* `SeidelSmith.IsSheared.differentiableAt_snd`, `SeidelSmith.IsSheared.differentiableOn_snd`: the
  parts in the planes are holomorphic.
* `SymplecticKhovanov.IsResolved.le_of_isDiscBetween`: their ends.
-/

open Set Metric HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SeidelSmith

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : (Fin n → ℂ) → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × (Fin n → ℂ))} {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × (Fin n → ℂ))}

/-- Where a map solves the equation of a sheared structure, its part in the planes is
holomorphic. -/
theorem IsSheared.differentiableAt_snd (hA : IsSheared J O A) {v : ℂ → M × (Fin n → ℂ)} {z : ℂ}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) v z)
    (h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) v z Complex.I =
      A s (v z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) v z (1 : ℂ))) :
    DifferentiableAt ℂ (fun z => (v z).2) z := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) (fun z => (v z).2) z :=
    (hasMFDerivAt_joinSnd (v z)).mdifferentiableAt.comp z hv
  refine differentiableAt_complex_iff_differentiableAt_real.2
    ⟨mdifferentiableAt_iff_differentiableAt.1 h1, ?_⟩
  obtain ⟨b, hb⟩ := hA.exists_shear s hs (v z)
  have h2 := mfderiv_joined hv Complex.I
  rw [h, hb] at h2
  have h3 := (congrArg Prod.snd h2).symm.trans ((congrArg Prod.snd
    ((joinEquiv d n).symm_apply_apply _)).trans
      (congrArg (fun w => Complex.I • w.2) (mfderiv_joined hv (1 : ℂ))))
  rw [mfderiv_eq_fderiv] at h3
  exact h3

/-- The part in the planes of a holomorphic disc is holomorphic. -/
theorem IsSheared.differentiableOn_snd (hA : IsSheared J O A)
    {u : C(closedBall (0 : ℂ) 1, M × (Fin n → ℂ))}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + n) → ℂ) A u) :
    DifferentiableOn ℂ (fun z => (diskExtension u z).2) (ball 0 1) := fun z hz =>
  (hA.differentiableAt_snd (MultiplicityPositive.stripCoordinate_mem_Icc hz)
    ((hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    (hu.2 z hz)).differentiableWithinAt

end SeidelSmith

namespace SymplecticKhovanov

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {L₀ : Set M}
  {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))} {x y : M × (Fin N → ℂ)}
  {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}

/-- The edges of a disc lie over the lines and over the shifted crosses. -/
theorem IsResolved.edges (hV : IsResolved (d := d) L V)
    (hu : IsWhitneyDisk (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) x y u) (k : Fin N) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) :
    (0 ≤ z.re → ((diskExtension u z).2 k).re + ((diskExtension u z).2 k).im = 0) ∧
      (z.re ≤ 0 → (diskExtension u z).2 k ∈ diagonalShift 1 '' cross) := by
  have h := StripDisc.diskExtension_apply (u := u) (sphere_subset_closedBall hz)
  have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h]
    exact (hu.2.2.1 ⟨z, sphere_subset_closedBall hz⟩ hz' h0).2 k
  · obtain ⟨p, hp, hp'⟩ := hu.2.2.2 ⟨z, sphere_subset_closedBall hz⟩ hz' h0
    rw [h, ← hp']
    exact ⟨p.2 k, hV.mem_cross p hp k, rfl⟩

/-- The ends of a disc. -/
theorem diskExtension_ends {Tα Tβ : Set M} {x y : M} {u : C(closedBall (0 : ℂ) 1, M)}
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    diskExtension u (-Complex.I) = x ∧ diskExtension u Complex.I = y :=
  ⟨(StripDisc.diskExtension_apply (by simp)).trans (hu.1 _ rfl),
    (StripDisc.diskExtension_apply (by simp)).trans (hu.2.1 _ rfl)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × (Fin N → ℂ))} {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}

/-- Along a disc the coordinate `x - y` of a plane decreases, or the plane stands still. -/
theorem IsResolved.re_sub_im_le (hV : IsResolved (d := d) L V) (hA : IsSheared (fun _ => J) O A)
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u) (k : Fin N) :
    (y.2 k).re - (y.2 k).im ≤ (x.2 k).re - (x.2 k).im ∧
      ((y.2 k).re - (y.2 k).im = (x.2 k).re - (x.2 k).im → ∀ z, (u z).2 k = x.2 k) := by
  have key := re_sub_im_le_of_cross (f := fun z => (diskExtension u z).2 k)
    ((continuous_apply k).comp_continuousOn
      (continuous_snd.comp_continuousOn StripDisc.continuousOn_diskExtension))
    (differentiableOn_pi.1 (hA.differentiableOn_snd hu.isHolomorphicDisk) k)
    (fun z hz => (hV.edges hu.isWhitneyDisk k hz).1) fun z hz => (hV.edges hu.isWhitneyDisk k hz).2
  obtain ⟨hl, hr⟩ := diskExtension_ends hu.isWhitneyDisk
  simp only [hl, hr] at key
  refine ⟨key.1, fun h z => ?_⟩
  obtain ⟨c, hc⟩ := key.2 h
  rw [← StripDisc.diskExtension_apply z.2, hc z z.2, ← hc (-Complex.I) (by simp), hl]

/-- Along a disc every plane goes from the real axis to the imaginary one, or stands still. -/
theorem IsResolved.le_of_isDiscBetween (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) O A) {S S' : Fin N → Bool} {m m' : M}
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A (m, vertex S) (m', vertex S')
      u) : S' ≤ S ∧ ∀ k, S k = S' k → ∀ z, (u z).2 k = vertex S k := by
  refine ⟨fun k => ?_, fun k hk => (hV.re_sub_im_le hA hu k).2 ?_⟩
  · have h := (hV.re_sub_im_le hA hu k).1
    simp only [vertex_apply, corner] at h
    revert h
    cases S k <;> cases S' k <;> norm_num
  · simp only [vertex_apply, corner, hk]

/-- A plane that moves along a disc passes its origin on the right edge. -/
theorem IsResolved.exists_eq_zero (hV : IsResolved (d := d) L V) (hA : IsSheared (fun _ => J) O A)
    (hu : IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A x y u) {k : Fin N}
    (hk : ∃ z, (u z).2 k ≠ x.2 k) :
    ∃ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re ∧ (diskExtension u z).2 k = 0 := by
  have hend : ∀ p ∈ (L₀ ×ˢ antidiagonal N) ∩ shiftPlanes 1 '' V,
      p.2 k = 1 - Complex.I ∨ p.2 k = -1 + Complex.I := by
    rintro p ⟨hp, q, hq, rfl⟩
    exact eq_of_mem_cross (hp.2 k) ⟨q.2 k, hV.mem_cross q hq k, rfl⟩
  obtain ⟨hle, hconst⟩ := hV.re_sub_im_le hA hu k
  have hlt : (y.2 k).re - (y.2 k).im < (x.2 k).re - (x.2 k).im :=
    hle.lt_of_ne fun h => let ⟨z, hz⟩ := hk; hz (hconst h z)
  have hx : x.2 k = 1 - Complex.I ∧ y.2 k = -1 + Complex.I := by
    rcases hend x hu.left_mem with h | h <;> rcases hend y hu.right_mem with h' | h' <;>
      rw [h, h'] at hlt <;> norm_num at hlt
    exact ⟨h, h'⟩
  obtain ⟨hl, hr⟩ := diskExtension_ends hu.isWhitneyDisk
  let e (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
  let g (θ : ℝ) : ℝ := ((diskExtension u (e θ)).2 k).re - ((diskExtension u (e θ)).2 k).im
  have he : ∀ θ, e θ ∈ sphere (0 : ℂ) 1 := fun θ =>
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)
  have hf : Continuous fun θ => (diskExtension u (e θ)).2 k := (continuous_apply k).comp
    (continuous_snd.comp (StripDisc.continuousOn_diskExtension.comp_continuous (by fun_prop)
      fun θ => sphere_subset_closedBall (he θ)))
  have h1 : g (-(Real.pi / 2)) = 2 := by
    have h : e (-(Real.pi / 2)) = -Complex.I := by
      simp only [e]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    simp only [g, h, hl, hx]
    norm_num
  have h2 : g (Real.pi / 2) = -2 := by
    have h : e (Real.pi / 2) = Complex.I := by
      simp only [e]
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    simp only [g, h, hr, hx]
    norm_num
  obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    ((Complex.continuous_re.comp hf).sub (Complex.continuous_im.comp hf)).continuousOn
    (show (0 : ℝ) ∈ Icc (g (Real.pi / 2)) (g (-(Real.pi / 2))) by rw [h1, h2]; norm_num)
  have h4 : 0 ≤ (e θ).re := by
    simp only [e, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc hθ
  have h5 := (hV.edges hu.isWhitneyDisk k (he θ)).1 h4
  have h6 : ((diskExtension u (e θ)).2 k).re - ((diskExtension u (e θ)).2 k).im = 0 := h3
  exact ⟨e θ, he θ, h4, Complex.ext (by simp; linarith) (by simp; linarith)⟩

end SymplecticKhovanov
