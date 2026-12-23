/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBundle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SpinorBound

/-!
# The bound of the spinors near a point, for the metrics of a family

The spinors of all solutions of the Seiberg-Witten equations near a point are bounded there by one
constant, for all metrics of a smooth family near a given one.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_sq_le_near`: the maximum principle for a family.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_norm_spinor_le_near`: the bound of the spinors.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Laplacian of a function in a gauge. -/
theorem laplacian_trivial {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {x : M}
    (hk : x ∈ T.source k) {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) :
    laplacian (MetricBundle.trivial T ℝ) f x =
      ∑ i, (frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) i f) x +
        (∑ m, T.bracket k m i m x) * frameDeriv (T.gauge k) i f x) := by
  set F := MetricBundle.trivial T ℝ
  have hs : F.IsSmoothAt f x := hf
  have h2 (i : Fin n) : (fun y => F.forms.read k (F.gradient f) y i) =ᶠ[𝓝 x]
      frameDeriv (T.gauge k) i f := by
    filter_upwards [hs.eventually_isDiffAt, (T.isOpen_source _).mem_nhds hk] with y hy hky
    refine (MetricBundle.forms_read_gradient hky hy i).trans ?_
    simp [F, MetricBundle.gaugeForm_apply]
    rfl
  refine (MetricBundle.turn_divergence hk hs.gradient.isDiffAt).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have h4 : frameDeriv (T.gauge k) i (fun y => F.forms.read k (F.gradient f) y i) x =
      frameDeriv (T.gauge k) i (frameDeriv (T.gauge k) i f) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.gauge k i x)) (h2 i).mfderiv_eq
  rw [h4, (h2 i).eq_of_nhds]
  simp [F]

variable {T : MetricFrame I M 4} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ → T.Stretch}

/-- The Laplacian of a function for the metrics of a smooth family is continuous. -/
theorem continuousAt_laplacian_stretch (hG : MetricFrame.IsSmoothFamily G) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (z₀ : Λ × M) : ContinuousAt (fun z : Λ × M =>
      laplacian (MetricBundle.trivial (T.stretch (G z.1)) ℝ) θ z.2) z₀ := by
  set k := T.index z₀.2
  have hk : (univ ×ˢ T.source k : Set (Λ × M)) ∈ 𝓝 z₀ :=
    (isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, T.mem_source_index z₀.2⟩
  have h1 (i : Fin 4) := hG.contMDiffOn_frameDeriv (k := k) (g := fun z => θ z.2)
    (hθ.comp contMDiff_snd).contMDiffOn i
  refine ContinuousAt.congr (f := fun z : Λ × M => ∑ i,
    (frameDeriv ((T.stretch (G z.1)).gauge k) i (frameDeriv ((T.stretch (G z.1)).gauge k) i θ) z.2 +
      (∑ m, (T.stretch (G z.1)).bracket k m i m z.2) *
        frameDeriv ((T.stretch (G z.1)).gauge k) i θ z.2)) ?_ ?_
  · exact tendsto_finsetSum _ fun i _ =>
      ((hG.contMDiffOn_frameDeriv (h1 i) i).contMDiffAt hk).continuousAt.add
        ((tendsto_finsetSum _ fun m _ => ((hG.contMDiffOn_bracket k m i m).contMDiffAt
          hk).continuousAt).mul ((h1 i).contMDiffAt hk).continuousAt)
  · filter_upwards [hk] with z hz
    exact (laplacian_trivial (T := T.stretch (G z.1)) hz.2 hθ.contMDiffAt).symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [BoundarylessManifold I M] [T2Space M]

/-- **The a priori bound near a point** of all sections `f` with `|f|⁴ ≤ Δ |f|² + A |f|²`, for all
metrics of a smooth family near a given one. -/
theorem exists_norm_sq_le_near (hG : MetricFrame.IsSmoothFamily G) {l₀ : Λ} {x₀ : M}
    {p : Λ → M → Prop} (hp : ∀ᶠ z in 𝓝 (l₀, x₀), p z.1 z.2) (A : ℝ) :
    ∃ C, ∀ᶠ z in 𝓝 (l₀, x₀), ∀ (F : MetricBundle (T.stretch (G z.1)) V) (f : M → V),
      (∀ y, p z.1 y → F.IsSmoothAt f y ∧
        ‖f y‖ ^ 4 ≤ 2 * ⟪laplacian F f y, f y⟫ + A * ‖f y‖ ^ 2) → ‖f z.2‖ ^ 2 ≤ C := by
  rw [nhds_prod_eq] at hp
  obtain ⟨U, hU, W, hW, hUW⟩ := eventually_prod_iff.1 hp
  obtain ⟨θ, -, hθW⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hW
  obtain ⟨C, hC⟩ := IsCompact.exists_eventually_forall θ.hasCompactSupport (s₀ := l₀)
    (p := fun C l y => θ y ^ 2 * A +
      6 * ‖(MetricBundle.trivial (T.stretch (G l)) ℝ).gradient θ y‖ ^ 2 +
        2 * (|θ y| * ‖laplacian (MetricBundle.trivial (T.stretch (G l)) ℝ) θ y‖) ≤ C)
    (fun h _ _ h' => h'.trans (NNReal.coe_le_coe.2 h)) fun y _ => by
      have h1 : ContinuousAt (fun z : Λ × M => θ z.2) (l₀, y) :=
        θ.continuous.continuousAt.comp continuousAt_snd
      obtain ⟨C, hC⟩ := exists_eventually_norm_le ((((h1.pow 2).mul_const A).add
        (((SpincBundle.continuousAt_norm_gradient hG θ.contMDiff (l₀, y)).pow 2).const_mul 6)).add
          ((h1.abs.mul (continuousAt_laplacian_stretch hG θ.contMDiff (l₀, y)).norm).const_mul 2))
      exact ⟨C, hC.mono fun z hz => (le_abs_self _).trans hz⟩
  have h1 : ∀ᶠ z : Λ × M in 𝓝 (l₀, x₀), θ z.2 = 1 :=
    (continuousAt_snd (p := (l₀, x₀))).eventually θ.eventuallyEq_one
  refine ⟨C, ?_⟩
  filter_upwards [h1, continuousAt_fst.eventually hC, continuousAt_fst.eventually hU]
    with z hz hCz hUz F f hf
  exact norm_sq_le_of_cutoff θ.hasCompactSupport (fun y _ => θ.contMDiffAt) θ.isOpen_support
    (subset_tsupport _) C.coe_nonneg hCz (fun y hy => hf y (hUW hUz (hθW hy))) hz

omit [T2Space M] in
/-- The spinor of a solution satisfies the inequality of the maximum principle. -/
private theorem exists_norm_pow_four_le (S : SpincBundle T) {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) {O : Set M} {B : ℝ}
    (h : ∀ y ∈ O, (S.equation u y).snd = 0 ∧ ‖(S.equation u y).fst‖ ≤ B) (N : ℝ) :
    ∃ F : MetricBundle T ℍ[ℝ], ∀ y,
      (∀ i j p, ‖S.plus.curvatureMap i j y p‖ ≤ N * ‖p‖) ∧ y ∈ interior O →
        F.IsSmoothAt (fun y => (u y).snd) y ∧ ‖(u y).snd‖ ^ 4 ≤
          2 * ⟪laplacian F (fun y => (u y).snd) y, (u y).snd⟫ +
            (32 * N + 2 * B) * ‖(u y).snd‖ ^ 2 := by
  have ha := (MetricBundle.isSmooth_prod.1 hu).1
  refine ⟨(S.twist ha).plus, fun y hy => ⟨(MetricBundle.isSmooth_prod.1 hu).2.isSmoothAt y, ?_⟩⟩
  exact S.norm_pow_four_le hu ha (eventually_of_mem (isOpen_interior.mem_nhds hy.2) fun y hy =>
    (h y (interior_subset hy)).1) (h y (interior_subset hy.2)).2 hy.1

/-- **The spinors of solutions are bounded near a point**, for all metrics of a smooth family near a
given one. -/
theorem SpincBundle.exists_norm_spinor_le_near (S : SpincBundle T)
    (hG : MetricFrame.IsSmoothFamily G) (l₀ : Λ) {x₀ : M} {O : Set M} (hO : O ∈ 𝓝 x₀) (B : ℝ) :
    ∃ C, ∀ᶠ z in 𝓝 (l₀, x₀), ∀ v, S.pairs.IsSmooth v →
      (∀ y ∈ O, (S.theory.equation (G z.1) v y).snd = 0 ∧
        ‖(S.theory.equation (G z.1) v y).fst‖ ≤ B) → ‖(v z.2).snd‖ ≤ C := by
  obtain ⟨N, hN⟩ := S.exists_norm_curvatureMap_stretch_le hG l₀ x₀
  have hO' : ∀ᶠ z : Λ × M in 𝓝 (l₀, x₀), z.2 ∈ interior O :=
    (continuousAt_snd (p := (l₀, x₀))).eventually (interior_mem_nhds.2 hO)
  obtain ⟨C, hC⟩ := exists_norm_sq_le_near (V := ℍ[ℝ]) hG
    (p := fun l y => (∀ i j p, ‖(S.stretch (G l)).plus.curvatureMap i j y p‖ ≤ N * ‖p‖) ∧
      y ∈ interior O) (hN.and hO') (32 * N + 2 * B)
  refine ⟨√C, hC.mono fun z hz v hv h => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨F, hF⟩ := exists_norm_pow_four_le (S.stretch (G z.1)) (S.isSmooth_stretchPair (G z.1) hv)
    h N
  exact hz F (fun y => (stretchPair (G z.1) v y).snd) hF

end FurtherProofs.MonopoleKnot
