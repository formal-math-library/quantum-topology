/-
Flat connections near a given one over a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HarmonicGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable

/-!
# Coordinates of flat connections

Over a closed orbifold of dimension three the flat connections near a given one are determined by
finitely many coordinates, up to gauge transformations: their distance in `L²` is at most a multiple
of that of the coordinates.

The connections are in harmonic gauge with respect to the given one.  The difference of the forms of
two of them solves an elliptic equation up to a small multiple of itself and up to a number, so it
is bounded by this number and by its projection to the kernel of the elliptic operator.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_coordinates_flat`
-/

open scoped Manifold Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

/-- **Finitely many coordinates** and the image under a regular operator bound a vector. -/
theorem SpectralFlow.RegularOperator.exists_norm_le_add {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {D : End ℝ S} (hD : SpectralFlow.RegularOperator D) :
    ∃ (m : ℕ) (κ : S →L[ℝ] EuclideanSpace ℝ (Fin m)) (C : ℝ≥0), ∀ u, ‖u‖ ≤ ‖κ u‖ + C * ‖D u‖ := by
  set K := LinearMap.ker (D - (0 : ℝ) • LinearMap.id)
  have : FiniteDimensional ℝ K := hD.finiteDimensional_ker_sub 0
  obtain ⟨c, hc, hcK⟩ := hD.exists_pos_le_norm_sub_orthogonal 0
  refine ⟨_, (stdOrthonormalBasis ℝ K).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    K.orthogonalProjectionOnto, ⟨c⁻¹, (inv_pos.2 hc).le⟩, fun u => ?_⟩
  set p := K.orthogonalProjectionOnto u
  have h1 := hcK _ (K.sub_starProjection_mem_orthogonal u)
  have h2 : D p = 0 := by simpa using SpectralFlow.mem_ker_sub_smul_iff.1 p.2
  have h3 : K.starProjection u = p := rfl
  rw [h3, zero_smul, sub_zero, map_sub, h2, sub_zero, ← le_inv_mul_iff₀ hc] at h1
  refine (norm_le_norm_add_norm_sub' u p).trans (add_le_add (le_of_eq ?_) h1)
  exact ((stdOrthonormalBasis ℝ K).repr.norm_map p).symm

namespace FurtherProofs.Orbifold

open InstantonKnot (hessianMap_hessianMap inner_hessianMap)

/-- Differences of products. -/
private theorem norm_mul_sub_mul_le {p q p' q' : ℍ[ℝ]} {η d : ℝ} (hp : ‖p‖ ≤ η) (hq : ‖q'‖ ≤ η)
    (h : ‖p - p'‖ ≤ d) (h' : ‖q - q'‖ ≤ d) : ‖p * q - p' * q'‖ ≤ 2 * η * d := by
  have h1 : p * q - p' * q' = p * (q - q') + (p - p') * q' := by noncomm_ring
  have h2 := mul_le_mul hp h' (norm_nonneg _) ((norm_nonneg _).trans hp)
  have h3 := mul_le_mul h hq (norm_nonneg _) ((norm_nonneg _).trans h)
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]

section Norm

variable [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {G : MetricBundle T W}

/-- The norm of a section as an integral. -/
private theorem integrable_norm_sq (u : SmoothSection F) :
    Integrable (fun x => ‖u x‖ ^ 2) T.volume ∧ ∫ x, ‖u x‖ ^ 2 ∂T.volume = ‖u‖ ^ 2 :=
  ⟨(u.isSmooth.continuous_norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _), by
    simp only [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]⟩

/-- A bound at every point as a bound in `L²`. -/
private theorem norm_le_of_forall {u : SmoothSection F} {v : SmoothSection G} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ x, ‖u x‖ ≤ c + d * ‖v x‖) :
    ‖u‖ ≤ 2 * (√(T.volume.real univ) * c + d * ‖v‖) := by
  obtain ⟨h1, h2⟩ := integrable_norm_sq u
  obtain ⟨h3, h4⟩ := integrable_norm_sq v
  have h5 : ‖u‖ ^ 2 ≤ T.volume.real univ * (2 * c ^ 2) + 2 * d ^ 2 * ‖v‖ ^ 2 := by
    rw [← h2, ← h4, ← integral_const_mul, ← smul_eq_mul, ← integral_const,
      ← integral_add (integrable_const _) (h3.const_mul _)]
    refine integral_mono h1 ((integrable_const _).add (h3.const_mul _)) fun x => ?_
    have h6 := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    dsimp only
    nlinarith [sq_nonneg (c - d * ‖v x‖)]
  have h6 := Real.sq_sqrt (measureReal_nonneg (μ := T.volume) (s := univ))
  refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
  have h7 : 0 ≤ √(T.volume.real univ) * c * (d * ‖v‖) := by positivity
  nlinarith [sq_nonneg (d * ‖v‖), sq_nonneg (√(T.volume.real univ) * c)]

end Norm

/-- **The operator `(f, a) ↦ (div a, curl a - grad f)`** on the pairs of sections and one-forms of a
bundle is regular. -/
theorem regularOperator_hessianSymbol [T2Space N] {T : MetricFrame I N 3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    SpectralFlow.RegularOperator (isParallelSymbol_hessianSymbol F).operator := by
  obtain ⟨a, b, h⟩ := (isParallelSymbol_hessianSymbol F).exists_isDirac inner_hessianMap
    hessianMap_hessianMap ((isParallelSymbol_hessianSymbol F).isSymmetric_operator inner_hessianMap)
    (Y := 0) (fun k p => by simpa using contMDiffOn_const) fun u x => (add_zero _).symm
  exact h.solvableOperator.toRegularOperator

namespace QuaternionBundle

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {C : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The flat connection `b` is in harmonic gauge with respect to the flat connection `C`, by the
form `a`. -/
private structure IsHarmonic (hC : F.IsConnection C) (η : ℝ)
    (b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (a : SmoothSection F.forms) (μ : ℝ) : Prop where
  norm_le (x : N) : ‖a x‖ ≤ η
  apply_eq (x : N) (i : Fin 3) : b x i = C x i + (a x i).im
  divergence_eq (x : N) :
    (F.recentre hC.1).divergence a x = -(μ : ℍ[ℝ]) - ∑ i, a x i * a x i
  extDeriv_eq (i j : Fin 3) (x : N) : (F.recentre hC.1).extDeriv a i j x = -⁅a x i, a x j⁆

/-- A one-form as a pair. -/
private def toPair (hC : F.IsConnection C) (a : SmoothSection F.forms) : SmoothSection
    ((F.recentre hC.1).toMetricBundle.prod (F.recentre hC.1).forms) :=
  .mk _ (fun x => WithLp.toLp 2 ((0 : N → ℍ[ℝ]) x, a x))
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, a.isSmooth⟩)

/-- The difference of two one-forms. -/
private theorem norm_toPair_sub (hC : F.IsConnection C) (a a' : SmoothSection F.forms) (x : N) :
    ‖(toPair hC a - toPair hC a') x‖ = ‖a x - a' x‖ := by
  refine Eq.trans (congrArg norm ?_) (WithLp.norm_toLp_snd 2 ℍ[ℝ] _ (a x - a' x))
  exact WithLp.ofLp_injective 2 (Prod.ext (sub_zero _) rfl)

/-- The elliptic equation for two flat connections in harmonic gauge. -/
private theorem IsHarmonic.norm_operator_le {hC : F.IsConnection C} {η : ℝ}
    {b b' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a a' : SmoothSection F.forms} {μ μ' : ℝ}
    (h : IsHarmonic hC η b a μ) (h' : IsHarmonic hC η b' a' μ') (x : N) :
    ‖(isParallelSymbol_hessianSymbol (F.recentre hC.1).toMetricBundle).operator
      (toPair hC a - toPair hC a') x‖ ≤
        |μ - μ'| + 18 * η * ‖(toPair hC a - toPair hC a') x‖ := by
  rw [norm_toPair_sub]
  set G := F.recentre hC.1
  set d := ‖a x - a' x‖
  have hi (i : Fin 3) : ‖a x i - a' x i‖ ≤ d := PiLp.norm_apply_le (a x - a' x) i
  have ha (i : Fin 3) : ‖a x i‖ ≤ η := (PiLp.norm_apply_le _ i).trans (h.norm_le x)
  have ha' (i : Fin 3) : ‖a' x i‖ ≤ η := (PiLp.norm_apply_le _ i).trans (h'.norm_le x)
  have hD (a : SmoothSection F.forms) :
      (isParallelSymbol_hessianSymbol G.toMetricBundle).operator (toPair hC a) x =
        WithLp.toLp 2 (G.divergence a x, G.curl a x) := by
    have h1 : G.forms.IsSmooth a := a.isSmooth
    rw [IsParallelSymbol.operator_apply]
    refine (MetricBundle.sum_hessianSymbol_deriv (MetricBundle.isSmooth_zero.isDiffAt x)
      (h1.isDiffAt x)).trans ?_
    rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp), sub_zero]
  have h1 : ‖G.divergence a x - G.divergence a' x‖ ≤ |μ - μ'| + 6 * η * d := by
    have h1 : G.divergence a x - G.divergence a' x =
        -((μ - μ' : ℝ) : ℍ[ℝ]) - ∑ i, (a x i * a x i - a' x i * a' x i) := by
      rw [h.divergence_eq, h'.divergence_eq, Finset.sum_sub_distrib, Quaternion.coe_sub]
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le_of_le _ fun i _ =>
      norm_mul_sub_mul_le (ha i) (ha' i) (hi i) (hi i)).trans_eq ?_))
    · rw [norm_neg, Quaternion.norm_coe, Real.norm_eq_abs]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have h2 (i : Fin 3) : ‖(G.curl a x - G.curl a' x) i‖ ≤ 4 * η * d := by
    have h2 : (G.curl a x - G.curl a' x) i =
        (a x (i + 2) * a x (i + 1) - a' x (i + 2) * a' x (i + 1)) -
          (a x (i + 1) * a x (i + 2) - a' x (i + 1) * a' x (i + 2)) := by
      rw [PiLp.sub_apply, MetricBundle.curl_apply, MetricBundle.curl_apply, h.extDeriv_eq,
        h'.extDeriv_eq, Ring.lie_def, Ring.lie_def]
      abel
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_sub_mul_le (ha _) (ha' _) (hi _) (hi _))
      (norm_mul_sub_mul_le (ha _) (ha' _) (hi _) (hi _))).trans_eq ?_)
    ring
  have h3 : ‖G.curl a x - G.curl a' x‖ ≤ 12 * η * d := by
    have h3 : 0 ≤ η * d := mul_nonneg ((norm_nonneg _).trans (ha 0)) (norm_nonneg _)
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h2 0) 2, pow_le_pow_left₀ (norm_nonneg _) (h2 1) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h2 2) 2]
  have h4 : (WithLp.toLp 2 (G.divergence a x, G.curl a x) : WithLp 2 (ℍ[ℝ] × _)) -
      WithLp.toLp 2 (G.divergence a' x, G.curl a' x) =
        WithLp.toLp 2 (G.divergence a x - G.divergence a' x, 0) +
          WithLp.toLp 2 (0, G.curl a x - G.curl a' x) :=
    WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
  rw [map_sub, SmoothSection.coe_sub, Pi.sub_apply, hD, hD, h4]
  refine (norm_add_le _ _).trans ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  linarith

variable [T2Space N] [MeasurableSpace N] [BorelSpace N] [ConnectedSpace N]

/-- **Coordinates of flat connections.**  Up to gauge transformations the flat connections near `C`
are in a set `S`, and there the coordinates `k` determine them. -/
theorem exists_coordinates_flat (hC : (0 : SliceTerm F).IsCritical C) :
    ∃ ε > 0, ∃ (m : ℕ) (S : Set (SmoothSection F.forms))
      (k : SmoothSection F.forms → ℝ × EuclideanSpace ℝ (Fin m)) (L : ℝ≥0),
      (∀ b ∈ S, (0 : SliceTerm F).IsCritical b) ∧
      (∀ b ∈ S, ∀ b' ∈ S, ‖b - b'‖ ≤ L * ‖k b - k b'‖) ∧
      ∀ A, (0 : SliceTerm F).IsCritical A → (∀ x, ‖A x - C x‖ ≤ ε) →
        ∃ g ∈ F.gaugeGroup, ∃ b ∈ S, ⇑b = F.gaugeTransform g A := by
  obtain ⟨m, κ, M, hM⟩ := (regularOperator_hessianSymbol
    (F.recentre hC.1.1).toMetricBundle).exists_norm_le_add
  set η : ℝ := (72 * (M + 1))⁻¹ with hη'
  have hη : 0 < η := by positivity
  obtain ⟨ε, hε, h⟩ := exists_harmonicGauge_le T 0 hη
  set S : Set (SmoothSection F.forms) := {b | (0 : SliceTerm F).IsCritical b ∧
    ∃ z : SmoothSection F.forms × ℝ, IsHarmonic hC.1 η b z.1 z.2}
  have hz : ∀ b ∈ S, ∃ z : SmoothSection F.forms × ℝ, IsHarmonic hC.1 η b z.1 z.2 :=
    fun b hb => hb.2
  choose! z hz using hz
  refine ⟨ε, hε, m, S, fun b => ((z b).2, κ (toPair hC.1 (z b).1)),
    ⟨2 * (4 * M * √(T.volume.real univ) + 2), by positivity⟩, fun b hb => hb.1,
    fun b hb b' hb' => ?_, fun A hA hAC => ?_⟩
  · set v := toPair hC.1 (z b).1
    set v' := toPair hC.1 (z b').1
    have h1 := hM (v - v')
    have h2 := norm_le_of_forall (abs_nonneg _) (by positivity)
      ((hz b hb).norm_operator_le (hz b' hb'))
    have h3 : ‖b - b'‖ ≤ 2 * ‖v - v'‖ := by
      refine (norm_le_of_forall (v := v - v') le_rfl zero_le_one fun x => ?_).trans_eq (by ring)
      rw [norm_toPair_sub, zero_add, one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h3 : (b - b') x i = ((z b).1 x i - (z b').1 x i).im := by
        rw [SmoothSection.coe_sub, Pi.sub_apply, PiLp.sub_apply, (hz b hb).apply_eq,
          (hz b' hb').apply_eq, add_sub_add_left_eq_sub, Quaternion.im_sub]
      rw [h3]
      exact PropertyP.norm_im_le _
    have h4 : M * (36 * η) ≤ 1 / 2 := by
      rw [hη', mul_inv, ← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    set K := ‖((z b).2, κ v) - ((z b').2, κ v')‖
    have h5 : |(z b).2 - (z b').2| ≤ K := norm_fst_le (((z b).2, κ v) - ((z b').2, κ v'))
    have h6 : ‖κ (v - v')‖ ≤ K := by
      rw [map_sub]
      exact norm_snd_le (((z b).2, κ v) - ((z b').2, κ v'))
    have h7 := mul_le_mul_of_nonneg_left h2 M.coe_nonneg
    have h8 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (v - v'))
    have h9 := mul_le_mul_of_nonneg_left h5
      (mul_nonneg M.coe_nonneg (Real.sqrt_nonneg (T.volume.real univ)))
    change _ ≤ 2 * (4 * M * √(T.volume.real univ) + 2) * K
    linarith
  · have h1 {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : (0 : SliceTerm F).IsCritical A)
        (i j : Fin 3) (x : N) : ‖F.curvature A i j x‖ ≤ 0 := by
      rw [hA.curvature_eq_zero, norm_zero]
    obtain ⟨u, hu, a, μ, -, ha, haη, hAa, hdiv, hcurl⟩ := h F A C hA.1 hC.1 (h1 hA) (h1 hC) hAC
    have h2 := hA.gaugeTransform hu
    refine ⟨u, hu, .mk F.forms _ h2.1.1, ⟨h2, (.mk F.forms a ha, μ), haη, hAa, hdiv,
      fun i j x => ?_⟩, rfl⟩
    refine (hcurl i j x).trans ?_
    rw [h2.curvature_eq_zero, hC.curvature_eq_zero, sub_self, zero_sub]
    rfl

end QuaternionBundle

end FurtherProofs.Orbifold
