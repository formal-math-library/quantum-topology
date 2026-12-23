/-
Loops in a strip of tori whose transports span the quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.EndLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Span

/-!
# Loops in a strip of tori

If the quaternions of the two translations anticommute and a connection has little curvature on one
of the tori of a strip, then the holonomies along the three loops in this torus nearly anticommute,
and with the constant path they are linearly independent.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.exists_hasLoops`: the loops in finitely many tori.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

namespace TorusStrip

/-- **Loops in a strip of tori.**  The loops in finitely many tori are enough for all connections
which have little curvature on one of these tori. -/
theorem exists_hasLoops (Φ : TorusStrip e G) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hab : q Φ.first * q Φ.second = -(q Φ.second * q Φ.first)) :
    ∃ δ > 0, ∀ {n : ℕ} {t : Fin n → ℝ} {𝒬 : Set (Fin 4 → M → ℍ[ℝ])} {O : Set M}, (∀ l, 2 ≤ t l) →
      (∀ l m s, Φ.coord ((![t l, 0, 0, 0] : Fin 4 → ℝ) + (s : ℝ) • direction m) ∈ O) →
      (∀ A ∈ 𝒬, IsConnection I q A ∧
        ∃ l, ∀ y z, √(energyDensity he A (Φ.coord ![t l, 0, y, z])) ≤ δ) → HasLoops e q 𝒬 O := by
  obtain ⟨C, hC0, hC⟩ := Φ.exists_norm_formCurvature_le (q := q) he
  refine ⟨(4 * (C + 1))⁻¹, by positivity, fun {n t 𝒬 O} h2 hO h => ?_⟩
  set δ : ℝ := (4 * (C + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  set p : Fin n → Fin 4 → ℝ := fun l => ![t l, 0, 0, 0] with hp
  have hpc : ∀ l, p l ∈ cube (t l) 0 (1 / 8) := fun l => Metric.mem_ball_self (by norm_num)
  have hp1 : ∀ l m (s : ℝ), 1 < (p l + s • direction m : Fin 4 → ℝ) 0 := fun l m s => by
    have h1 : (p l + s • direction m : Fin 4 → ℝ) 0 = t l := by simp [hp, direction_apply_zero]
    linarith [h2 l]
  refine hasLoops_of_im ht (fun l m => (Φ.loops m 0 (h2 l) le_rfl).smoothPath (hpc l)
    fun s => hp1 l m s) (fun l m s => ?_) fun A hA => ?_
  · show extendTime Φ.coord (p l + s • direction m) ∈ O
    rw [extendTime_of_one_le (hp1 l m s).le]
    exact hO l m s
  obtain ⟨hA, l, hl⟩ := h A hA
  have key : ∀ m m' : Fin 3, ∀ s ∈ uIoc (0 : ℝ) 1, ∀ s' ∈ uIoc (0 : ℝ) 1,
      ‖formCurvature (Φ.form he A) (p l + s • direction m + s' • direction m') (direction m)
        (direction m')‖ ≤ 1 / 2 := fun m m' s hs s' hs' => by
    rw [uIoc_of_le zero_le_one] at hs hs'
    set P := p l + s • direction m + s' • direction m'
    have h3 : ∀ k, P k = p l k + s * direction m k + s' * direction m' k := fun _ => rfl
    have h4 : ∀ k : Fin 3, |P k.succ| ≤ 2 := fun k => by
      have hI : ∀ m k, |direction m k| ≤ 1 := fun m k => by
        fin_cases m <;> fin_cases k <;> simp [direction]
      have h5 : p l k.succ = 0 := by fin_cases k <;> rfl
      rw [h3, h5, zero_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos hs'.1]
      nlinarith [hI m k.succ, hI m' k.succ, hs.2, hs'.2, hs.1, hs'.1]
    have h5 : P = ![t l, 0, P 2, P 3] := by
      ext k
      fin_cases k
      · simp [h3, hp, direction_apply_zero]
      · simp [h3, hp, direction_apply_one]
      · rfl
      · rfl
    have h6 := hl (P 2) (P 3)
    rw [← h5, Real.sqrt_le_left hδ0.le, sq, ← inv_mul_le_iff₀ hδ0] at h6
    have h7 : C * δ ≤ 1 / 4 := by
      rw [hδ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    refine (hC A P hA ?_ h4 m m' δ hδ0).trans (by nlinarith)
    rw [h5]
    exact one_lt_two.trans_le (h2 l)
  have h3 : LinearIndependent ℝ fun m => ((Φ.loops m 0 (h2 l) le_rfl).holonomy q A (p l)).im := by
    refine linearIndependent_im_of_anticommutator (fun m =>
      PathFamily.norm_holonomy (ht.norm_eq_one _) hA (p l)) fun m m' hmm' => ?_
    refine (Φ.norm_anticommutator_le (he := he) ht hA (ht.anticommute hab m m' hmm') 0 (h2 l) le_rfl
      (p := p l) (one_lt_two.trans_le (h2 l))).trans ((le_abs_self _).trans
        ((intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          intervalIntegral.norm_integral_le_of_norm_le_const fun s' hs' =>
            (norm_norm _).trans_le (key m m' s hs s' hs')).trans_eq ?_))
    norm_num
  refine ⟨l, ?_⟩
  convert h3 using 3 with m
  exact PathFamily.holonomy_smoothPath ht (Φ.loops m 0 (h2 l) le_rfl) (hpc l) (hp1 l m) A

end TorusStrip

end FurtherProofs.PropertyP
