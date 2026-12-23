/-
Filling of shells about circles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellFill
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeFill
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RadialGauge

/-!
# Filling of shells about circles

A connection whose curvature is small on a shell about the axis of a flat tube is joined by a gauge
transformation, defined on a part of the shell, to a connection on the whole tube whose curvature is
as small at each position along the axis.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_joined`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP FurtherProofs.PropertyP.Local
open FurtherProofs.InstantonKnot.ThinCircle (axisSq exists_shellFill)

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem norm_tubePoint_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖(tubePoint x).2‖ ^ 2 = axisSq x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

theorem mem_shell_iff {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ ThinCircle.shell r R ↔ tubePoint x ∈ tubeDomain r R := by
  rw [ThinCircle.shell, tubeDomain, mem_ofPred_eq, mem_ofPred_eq, ← norm_tubePoint_sq,
    sq_lt_sq₀ hr (norm_nonneg _), sq_lt_sq₀ (norm_nonneg _) hR]

namespace FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A connection is determined by its form in the coordinates. -/
theorem apply_eq_of_form_eq {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} {F : QuaternionBundle T}
    {A B : M → FormSpace} (U : FlatTube T ℓ c σ ρ) (hc : c ≠ 0) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : tubePoint x ∈ tubeDomain σ ρ) (h : U.form F A x = U.form F B x) :
    A (U.map (tubePoint x)) = B (U.map (tubePoint x)) := by
  refine (F.forms.turn U.gauge (U.map (tubePoint x))).injective ?_
  ext1 i
  have h1 := DFunLike.congr_fun h (EuclideanSpace.single i 1)
  rw [U.form_single hx, U.form_single hx] at h1
  have h2 := smul_right_injective _ hc h1
  rw [QuaternionBundle.localForm_eq, QuaternionBundle.localForm_eq] at h2
  exact add_right_cancel h2

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

variable (I M) in
/-- **Filling of a shell.**  A connection with small curvature on a shell is joined, by a gauge
transformation, to a connection with as little curvature on the whole tube. -/
theorem exists_joined : ∃ δ > 0, ∃ K > 0, ∀ {T : MetricFrame I M 4} {ℓ c ρ r : ℝ}
    (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T) {A : M → FormSpace} {φ : ℝ → ℝ},
    0 < ℓ → 0 < c → 0 < r → 16 * r ≤ ρ → F.IsConnection A → U.IsShellBound F A r φ →
    (∀ s, φ s ≤ δ) → ∃ (B : M → FormSpace) (w : M → ℍ[ℝ]), F.IsConnection B ∧ F.IsSmooth w ∧
      (∀ p ∈ tubeDomain (6 * r) (15 / 2 * r),
        ‖w (U.map p)‖ = 1 ∧ B (U.map p) = F.gaugeTransform w A (U.map p)) ∧
      ∀ p : ℝ × EuclideanSpace ℝ (Fin 3), ‖p.2‖ < 15 / 2 * r →
        (c * r) ^ 4 * F.energyDensity B (U.map p) ≤ K * φ p.1 ^ 2 := by
  obtain ⟨δ, C, hδ, hC, hfill⟩ := exists_shellFill
  refine ⟨δ / 64, by positivity, 8 * (64 * C) ^ 2, by positivity,
    fun {T ℓ c ρ r} U F {A φ} hℓ hc hr hrρ hA hφ hφδ => ?_⟩
  have hφ0 := hφ.nonneg hr
  have hdom {x : EuclideanSpace ℝ (Fin 4)} {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 16 * r)
      (hx : tubePoint x ∈ tubeDomain a b) :
      tubePoint x ∈ tubeDomain (-1) ρ := ⟨ha.trans_lt hx.1, hx.2.trans_le (hb.trans hrρ)⟩
  have hdom' {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tubeDomain (6 * r) (15 / 2 * r)) :
      p ∈ tubeDomain (-1) ρ :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  -- the form in the coordinates
  set α := U.form F A with hα
  have h16 : 0 ≤ 16 * r := by positivity
  have hshell {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ThinCircle.shell r (16 * r)) :
      tubePoint x ∈ tubeDomain r (16 * r)
      :=
    (mem_shell_iff hr.le h16).1 hx
  have hα1 : IsConnectionOn α (ThinCircle.shell r (16 * r)) := by
    have h := U.isConnectionOn_form hA
    have h1 : ThinCircle.shell r (16 * r) ⊆ tubePoint ⁻¹' tubeDomain (-1) ρ := fun x hx =>
      hdom (by linarith) le_rfl (hshell hx)
    exact ⟨h.contDiffOn.mono h1, fun x v hx => h.re x v (h1 hx)⟩
  have hαF (x) (hx : x ∈ ThinCircle.shell r (16 * r)) (v w) :
      ‖formCurvature α x v w‖ ≤ 64 * φ (x 0) / r ^ 2 * ‖v‖ * ‖w‖ := by
    have h1 : curvatureSq α x ≤ (4 * φ (x 0) / r ^ 2) ^ 2 := by
      rw [U.curvatureSq_form hA (hdom (by linarith) le_rfl (hshell hx)), div_pow,
          le_div_iff₀ (by positivity)]
      have h2 := hφ.energyDensity_le (hshell hx)
      have h3 : φ (tubePoint x).1 = φ (x 0) := rfl
      rw [h3] at h2
      linarith
    have h2 (i j) : ‖formCurvature α x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        4 * φ (x 0) / r ^ 2 := by
      have h3 := hφ0 (x 0)
      refine abs_le_of_sq_le_sq' (le_trans ?_ h1) (by positivity) |>.2
      exact (Finset.single_le_sum (f := fun j => ‖formCurvature α x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖formCurvature α x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ i))
    have h3 (j) : ‖formCurvature α x v (EuclideanSpace.single j 1)‖ ≤
        4 * (4 * φ (x 0) / r ^ 2) * ‖v‖ := by
      exact_mod_cast norm_formCurvature_le (fun i => h2 i j) v
    have h4 := norm_formCurvature_le (A := α) (y := x) (w := v) (C :=
      4 * (4 * φ (x 0) / r ^ 2) * ‖v‖)
      (fun j => by rw [formCurvature_swap, norm_neg]; exact h3 j) w
    rw [formCurvature_swap, norm_neg]
    refine h4.trans_eq ?_
    push_cast
    ring
  have hαp (x) (hx : x ∈ ThinCircle.shell r (16 * r)) : α (x + EuclideanSpace.single 0 ℓ) = α x :=
    U.form_add_period (hdom (by linarith) le_rfl (hshell hx))
  obtain ⟨β, v, hβ, hβF, hv⟩ := hfill (φ := fun s => 64 * φ s / r ^ 2) hℓ hr hα1 (fun s => by
    refine ⟨by have := hφ0 s; positivity, ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith [hφδ s]) hαF hαp
  have haxis {x : EuclideanSpace ℝ (Fin 4)} (hx : tubePoint x ∈ tubeDomain (-1) (8 * r)) :
      axisSq x < (8 * r) ^ 2 := by
    rw [← norm_tubePoint_sq]
    exact pow_lt_pow_left₀ hx.2 (norm_nonneg _) two_ne_zero
  have hv' {x : EuclideanSpace ℝ (Fin 4)} (hx : tubePoint x ∈ tubeDomain (4 * r) (8 * r)) :=
    hv x ((mem_shell_iff (by positivity) (by positivity)).2 hx)
  obtain ⟨B, hB, hBβ⟩ := U.exists_form_eq (F := F) hℓ (r := 15 / 2 * r) (R := 8 * r)
    (by linarith) (by linarith) (β := β)
    ⟨hβ.contDiffOn.mono fun x hx => haxis hx, fun x w hx => hβ.re x w (haxis hx)⟩
    fun x hx => (hβF x (haxis hx)).1
  obtain ⟨w, hw, hwv⟩ := U.exists_read_eq (F := F) hℓ (r := 4 * r) (r' := 6 * r) (R' := 15 / 2 * r)
    (R := 8 * r) (by linarith) (by linarith) (by linarith) (by linarith) (v := v)
    (fun x hx => (hv' hx).1.contDiffWithinAt) fun x hx => (hv' hx).2.2.1
  refine ⟨B, w, hB, hw, fun p hp => ?_, fun p hp => ?_⟩
  · -- the connections are joined
    obtain ⟨x, rfl⟩ : ∃ x, tubePoint x = p := ⟨tubeEquiv.symm p, tubePoint_tubeEquiv_symm p⟩
    have hx : tubePoint x ∈ tubeDomain (-1) ρ := hdom (by linarith) (by linarith) hp
    have hx' : tubePoint x ∈ tubeDomain (4 * r) (8 * r) :=
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    obtain ⟨h1, h2, -, h3⟩ := hv' hx'
    have h4 : (fun y => F.read U.gauge w (U.map (tubePoint y))) =ᶠ[𝓝 x] v := by
      filter_upwards [(isOpen_preimage_tubeDomain _ _).mem_nhds hp] with y hy using hwv y hy
    have h5 : ‖w (U.map (tubePoint x))‖ = 1 :=
      ((F.turn U.gauge _).norm_map _).symm.trans ((congrArg norm h4.eq_of_nhds).trans h2)
    refine ⟨h5, U.apply_eq_of_form_eq (F := F) hc.ne' hx ?_⟩
    rw [hBβ x ⟨by linarith [hp.1], hp.2⟩, U.form_gaugeTransform hx (hw.isSmoothAt _)
      (norm_ne_zero_iff.1 (by simp [h5])), h3 ?_, gaugeForm, gaugeForm, h4.fderiv_eq, h4.eq_of_nhds]
    rw [← norm_tubePoint_sq]
    exact pow_le_pow_left₀ (by positivity) hp.1.le 2
  · obtain ⟨x, rfl⟩ : ∃ x, tubePoint x = p := ⟨tubeEquiv.symm p, tubePoint_tubeEquiv_symm p⟩
    have hx : tubePoint x ∈ tubeDomain (-1) (15 / 2 * r) :=
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hp⟩
    have h1 : U.form F B =ᶠ[𝓝 x] β := by
      filter_upwards [(isOpen_preimage_tubeDomain _ _).mem_nhds hx] with y hy using hBβ y hy
    have h2 := U.curvatureSq_form hB (hdom le_rfl (by linarith) hx)
    have h3 : curvatureSq (U.form F B) x ≤ ∑ _i : Fin 4, ∑ _j : Fin 4,
        (C * (64 * φ (x 0) / r ^ 2)) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [ThinCircle.formCurvature_congr h1]
        refine pow_le_pow_left₀ (norm_nonneg _) (((hβF x (haxis ⟨hx.1, by linarith [hx.2]⟩)).2
          _ _).trans_eq ?_) 2
        simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    rw [h2, mul_div_assoc', div_pow, mul_div_assoc', mul_div_assoc',
      le_div_iff₀ (by positivity)] at h3
    have h4 : φ (tubePoint x).1 = φ (x 0) := rfl
    rw [h4]
    nlinarith [sq_nonneg (φ (x 0))]

end FlatTube

end FurtherProofs.InstantonKnot
