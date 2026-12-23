/-
Readings of Seifert blocks next to the cores in the frames of the lines.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Entry
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Regular
import Canon.Lemmas.Manifold3.SeifertBlocks.ContactForm

/-!
# From the chart to the cores

A point off the core of a solid torus is the point of the chart over its core coordinate, with the
connection form going to that of the torus. In the frames that extend over the core an entry of
two frames of lines picks up the phase of the difference of the lines; for an entry that turns
with the integer `k` along the fibre this is the phase of the shifted difference and a smooth
factor.

* `Gauge.SeifertFlow.exists_core_chart`: the point and the differential.
* `Gauge.SeifertFlow.exists_core_frames`: the entries.
-/

open Set Metric Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b)

/-- **The chart next to a core.** Off the core the torus is the chart over the core coordinate. -/
theorem exists_core_chart (hβ : ∀ i, 0 < β i) (m : Fin 3) {p : ℝ × ℂ} (hw : p.2 ≠ 0)
    (hw' : ‖p.2‖ < 1 / 2) :
    ∃ (u θ : ℝ) (D : ℝ × ℂ →L[ℝ] ℝ × ℂ), u < 0 ∧
      p.2 = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∧
      cusp m (coreCoordinate (β m) (b m) p) ∈ ({0, 1}ᶜ : Set ℂ) ∧
      B.torus m p =
        B.chart ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (coreCoordinate (β m) (b m) p)) ∧
      (∀ v, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus m) p v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart
          ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (coreCoordinate (β m) (b m) p)) (D v)) ∧
      (∀ v, (D v).2 = fderiv ℝ (fun q => cusp m (coreCoordinate (β m) (b m) q)) p v) ∧
      (chartForm α β (cusp m (coreCoordinate (β m) (b m) p))).comp D = coreForm β m := by
  obtain ⟨t, w⟩ := p
  obtain ⟨κ, D, hκ, hD, h0, h1, hf, -⟩ :=
    exists_cuspTransition (α := α) B.det hβ m (t := t) hw hw'
  have hκ2 : ∀ᶠ r in 𝓝 (t, w), (κ r).2 = cusp m (coreCoordinate (β m) (b m) r) ∧
      B.torus m r = (B.chart ∘ κ) r := by
    filter_upwards [hκ] with r ⟨u, θ, hu, hr, hk⟩
    rw [show r = (r.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl hr,
      B.torus_eq_chart hβ m r.1 hu.le θ, comp_apply, coreCoordinate_exp, ← hr, Prod.mk.eta, hk]
    exact ⟨rfl, rfl⟩
  obtain ⟨u, θ, hu, hr, hk⟩ := hκ.self_of_nhds
  have h2 := (hκ2.self_of_nhds).1
  have hq : κ (t, w) =
      ((α m : ℝ) * θ + (a m : ℝ) * t, cusp m (coreCoordinate (β m) (b m) (t, w))) := by
    rw [← h2, hk]
  refine ⟨u, θ, D, hu, hr, h2 ▸ (by simp [h0, h1]), ?_, fun v => ?_, fun v => ?_, h2 ▸ hf⟩
  · exact (hκ2.self_of_nhds).2.trans (congrArg B.chart hq)
  · have hm := mfderiv_comp_apply (t, w) ((B.contMDiffAt_chart hβ (p := κ (t, w))
      (by simp [h0, h1])).mdifferentiableAt (by simp)) hD.hasMFDerivAt.mdifferentiableAt v
    rw [hD.hasMFDerivAt.mfderiv] at hm
    refine ((congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
      (EventuallyEq.mfderiv_eq (f₁ := B.torus m) (f := B.chart ∘ κ)
        (hκ2.mono fun r hr => hr.2))).trans hm).trans ?_
    exact congrArg (fun q => (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart q (D v) :
      EuclideanSpace ℝ (Fin 3))) hq
  · have h : HasFDerivAt (fun r => cusp m (coreCoordinate (β m) (b m) r))
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp D) (t, w) :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := κ (t, w))).comp (t, w) hD).congr_of_eventuallyEq
        (hκ2.mono fun r hr => hr.1.symm)
    rw [h.fderiv]
    rfl

variable {B} {n n' : Fin 3 → Fin 2 → ℤ} {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- **The frames next to a core.** Two frames of lines give smooth frames next to a core in which
an entry picks up the phase of the line. -/
theorem exists_core_frames (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
    (hβ : ∀ i, 0 < β i) (m : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∃ K K' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      ContDiffOn ℝ ∞ K (univ ×ˢ ball 0 r) ∧ ContDiffOn ℝ ∞ K' (univ ×ˢ ball 0 r) ∧
      ∀ (p : ℝ × ℂ) (u θ : ℝ), p.2 = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) → ‖p.2‖ < r →
        let q : ℝ × ℂ :=
          ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (coreCoordinate (β m) (b m) p))
        K p ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ K' p ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          ∀ (k : ℤ) (i l : Fin 2) (X : MatrixValues), frameEntry (K p) (K' p) i l X =
            Complex.exp (-((k * a m : ℤ) * p.1 : ℝ) * Complex.I) *
              coreFrame (n m i - n' m l + k * α m) p.2 *
                (Complex.exp ((k * q.1 : ℝ) * Complex.I) * frameEntry (G q) (G' q) i l X) := by
  obtain ⟨r₁, hr₁, -, K, hK, hgK⟩ := hG.nearCusp m
  obtain ⟨r₂, hr₂, -, K', hK', hgK'⟩ := hG'.nearCusp m
  refine ⟨min (min r₁ r₂) (1 / 2), by positivity, min_le_right _ _, K, K',
    hK.mono (prod_mono le_rfl (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))),
    hK'.mono (prod_mono le_rfl (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))),
    fun p u θ hp hlt => ?_⟩
  intro q
  have hu : Real.exp u = ‖p.2‖ := by rw [hp, Complex.norm_exp]; simp
  have hu0 : u < 0 := Real.exp_lt_one_iff.1 (hu.trans_lt (hlt.trans_le
    ((min_le_right _ _).trans (by norm_num))))
  have hp' : p = (p.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hp
  have hq : q = ((α m : ℝ) * θ + (a m : ℝ) * p.1, cusp m (torusCusp β b m p.1 u θ)) := by
    refine Prod.ext rfl ?_
    change cusp m (coreCoordinate (β m) (b m) p) = _
    rw [hp', coreCoordinate_exp, torusCusp]
  have e := hgK p.1 u θ (hu.trans_lt (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have e' := hgK' p.1 u θ (hu.trans_lt (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  rw [← hp', ← hq] at e e'
  have hn : ‖torusCusp β b m p.1 u θ‖ < 1 := by
    rw [norm_torusCusp, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (Int.cast_pos.2 (hβ m)) hu0
  have hz : q.2 ∈ ({0, 1}ᶜ : Set ℂ) := by
    rw [hq]
    obtain ⟨h0, h1⟩ := Manifold3.SeifertBlocks.cusp_ne (ξ := torusCusp β b m p.1 u θ)
      (Complex.exp_ne_zero _) hn m
    simp [h0, h1]
  have hunit : ∀ {g k : Matrix (Fin 2) (Fin 2) ℂ} {x : Fin 2 → ℝ}, g = k * phase x →
      g ∈ Matrix.unitaryGroup (Fin 2) ℂ → k ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
        fun {g k x} h hg => by
    have hk : k = g * star (phase x) := by
      rw [h, mul_assoc, Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup x), mul_one]
    rw [hk]
    exact mul_mem hg (Unitary.star_mem (phase_mem_unitaryGroup x))
  refine ⟨hunit e (hG.mem_unitaryGroup q.1 q.2 hz), hunit e' (hG'.mem_unitaryGroup q.1 q.2 hz),
    fun k i l X => ?_⟩
  rw [e, e', hp, coreFrame_exp, frameEntry_apply, frameEntry_apply, star_mul]
  rw [show star (phase fun j => -(n m j : ℝ) * θ) * star (K p) * valueMatrix X *
      (K' p * phase fun j => -(n' m j : ℝ) * θ) =
      star (phase fun j => -(n m j : ℝ) * θ) * (star (K p) * valueMatrix X * K' p) *
        phase (fun j => -(n' m j : ℝ) * θ) by simp only [mul_assoc]]
  rw [phase, phase, Matrix.star_eq_conjTranspose (Matrix.diagonal _),
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply,
    RCLike.star_def, ← Complex.exp_conj]
  have h4 : ∀ x y z c d : ℂ, x + y + z + c + d = 0 → ∀ X : ℂ, X = Complex.exp x * Complex.exp y *
      (Complex.exp z * (Complex.exp c * X * Complex.exp d)) := fun x y z c d h X => by
    have h' := congrArg Complex.exp h
    simp only [Complex.exp_add, Complex.exp_zero] at h'
    linear_combination -X * h'
  refine h4 _ _ _ _ _ ?_ _
  simp only [q, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end Gauge.SeifertFlow

end
