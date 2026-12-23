/-
Critical connections for generic coefficients are non-degenerate, over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.NullParameters
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Quotients
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Green

/-!
# Generic coefficients

Over a closed three-orbifold let the Chern-Simons function be perturbed by linear combinations of
finitely many slice terms.  For almost all coefficients the critical connections at which the
gradients of the terms see the kernel of the extended Hessian are non-degenerate.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.tendsto_function_slope`: difference quotients of the function
  of a slice term.
* `FurtherProofs.Orbifold.SliceTerm.ae_isDetected`: generic coefficients on a zero set.
* `FurtherProofs.Orbifold.SliceTerm.ae_hessian_eq_zero`: generic coefficients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

/-- The coefficients of the solutions of a symmetric linear equation and their products with the
right sides form an isotropic space. -/
private theorem exists_isotropic {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {L : End ℝ S} (hL : L.IsSymmetric) {k : ℕ} (G : Fin k → S) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)),
      (∀ p ∈ W, ∀ q ∈ W, ⟪p.1, q.2⟫ = ⟪q.1, p.2⟫) ∧
      ∀ (m : EuclideanSpace ℝ (Fin k)) (u : S), L u + ∑ j, m j • G j = 0 →
        (m, WithLp.toLp 2 fun j => ⟪G j, u⟫) ∈ W := by
  refine ⟨
    { carrier := {p | ∃ u, L u + ∑ j, p.1 j • G j = 0 ∧ ∀ j, p.2 j = ⟪G j, u⟫}
      add_mem' := ?_
      zero_mem' := ⟨0, by simp, fun j => by simp⟩
      smul_mem' := ?_ }, ?_, fun m u h => ⟨u, h, fun j => rfl⟩⟩
  · rintro p q ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    refine ⟨u + v, ?_, fun j => ?_⟩
    · simp only [Prod.fst_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      rw [add_add_add_comm, hu, hv, add_zero]
    · rw [Prod.snd_add, PiLp.add_apply, hu', hv', inner_add_right]
  · rintro r p ⟨u, hu, hu'⟩
    refine ⟨r • u, ?_, fun j => ?_⟩
    · simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul]
      rw [← smul_add, hu, smul_zero]
    · rw [Prod.smul_snd, PiLp.smul_apply, hu', real_inner_smul_right, smul_eq_mul]
  · have h {p q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)} {u v : S}
        (hu : L u + ∑ j, p.1 j • G j = 0) (hv : ∀ j, q.2 j = ⟪G j, v⟫) :
        ⟪p.1, q.2⟫ = -⟪L u, v⟫ := by
      rw [eq_neg_of_add_eq_zero_left hu, inner_neg_left, neg_neg, sum_inner, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hv, real_inner_smul_left]; exact mul_comm _ _
    rintro p ⟨u, hu, hu'⟩ q ⟨v, hv, hv'⟩
    rw [h hu hv', h hv hu', hL u v, real_inner_comm]

section Slope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Difference quotients of the function of a slice term** along connections whose difference
quotients converge in `L²`. -/
theorem tendsto_function_slope (S : SliceTerm F) (hA : F.IsConnection A) (hb : F.IsConnection b)
    {B : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : ∀ n, F.IsConnection (B n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ x, ‖B n x - A x‖ ≤ K * δ n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∫ x, ‖(δ n)⁻¹ • (B n x - A x) - b x‖ ^ 2 ∂T.volume ≤ ε) :
    Tendsto (fun n => (δ n)⁻¹ * (S.function (B n) - S.function A)) atTop
      (𝓝 ⟪S.gradientPair hA, formPair hb⟫) := by
  have hs (n : ℕ) : F.IsConnection (B n - A) := (hB n).sub hA
  set v : ℕ → SmoothSection F.imaginaryPairs := fun n => formPair ((hs n).const_smul (δ n)⁻¹)
  have hv (n : ℕ) : ‖v n - formPair hb‖ ^ 2 =
      ∫ x, ‖(δ n)⁻¹ • (B n x - A x) - b x‖ ^ 2 ∂T.volume := by
    rw [← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : ((v n - formPair hb) x).1 =
        WithLp.toLp 2 (0, (δ n)⁻¹ • (B n x - A x) - b x) :=
      WithLp.ofLp_injective 2 (Prod.ext (sub_zero 0) rfl)
    exact (real_inner_self_eq_norm_sq _).trans
      (congrArg (· ^ 2) ((congrArg norm h1).trans (WithLp.norm_toLp_snd 2 _ _ _)))
  have h1 : Tendsto v atTop (𝓝 (formPair hb)) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [h ((ε / 2) ^ 2) (by positivity)] with n hn
    rw [dist_eq_norm]
    exact (le_of_sq_le_sq ((hv n).trans_le hn) (half_pos hε).le).trans_lt (half_lt_self hε)
  have h2 : Tendsto (fun n => (δ n)⁻¹ * (S.function (B n) - S.function A) -
      ⟪S.gradientPair hA, v n⟫) atTop (𝓝 0) := by
    have h3 := hδ0.const_mul (|K| * S.bound * |K| * T.volume.real univ)
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hK] with n hn
    have h4 : ⟪S.gradientPair hA, v n⟫ = (δ n)⁻¹ * ∫ x, ⟪S.toFun A x, (B n - A) x⟫ ∂T.volume := by
      rw [inner_gradientPair, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => real_inner_smul_right _ _ _)
    set κ := (K * δ n).toNNReal
    have h5 (x : N) : ‖(B n - A) x‖ₑ ≤ κ := enorm_le_coe.2 ((hn x).trans (Real.le_coe_toNNReal _))
    have h6 : ‖S.function (B n) - S.function A - ∫ x, ⟪S.toFun A x, (B n - A) x⟫ ∂T.volume‖ ≤
        κ * S.bound * κ * T.volume.real univ := by
      have h7 := (enorm_function_add_sub_le (S := S) hA (hs n)).trans (lintegral_mono fun x =>
        mul_le_mul' (S.majorant_le h5 x) (h5 x))
      rw [lintegral_const, add_sub_cancel] at h7
      have h8 := ENNReal.toReal_mono (by finiteness) h7
      simpa [measureReal_def] using h8
    set d := |K| * δ n
    have hd : 0 ≤ d := mul_nonneg (abs_nonneg K) (hδ n).le
    have h7 : (κ : ℝ) ≤ d := max_le (mul_le_mul_of_nonneg_right (le_abs_self K) (hδ n).le) hd
    rw [h4, ← mul_sub, norm_mul, norm_inv, Real.norm_of_nonneg (hδ n).le, inv_mul_le_iff₀ (hδ n)]
    calc _ ≤ d * S.bound * d * T.volume.real univ := h6.trans (by gcongr)
      _ = _ := by ring
  have h3 : Tendsto (fun n => ⟪S.gradientPair hA, v n⟫) atTop _ := tendsto_const_nhds.inner h1
  simpa using h2.add h3

end Slope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {k : ℕ} {S : SliceTerm F} {R : Fin k → SliceTerm F}
  {P : (Fin k → ℝ) → SliceTerm F}

omit [T2Space N] [ConnectedSpace N] in
/-- **The linearised equation** for the limit of difference quotients, in the space of pairs. -/
theorem hessian_formPair_add_sum_eq_zero {A b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (hb : F.IsConnection b) {m : Fin k → ℝ} (hdiv : F.covDivergence A b = 0)
    (h : ∀ x i, F.covExtDeriv A b (i + 1) (i + 2) x + S.deriv A b x i +
      ∑ j, m j • (R j).toFun A x i = 0) :
    S.hessian hA (formPair hb) + ∑ j, m j • (R j).gradientPair hA = 0 := by
  set w := fun j => m j • (R j).gradientPair hA
  refine DFunLike.ext _ _ fun z => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine (congrArg₂ (· + ·) ((S.hessian_formPair_fst hA hb z).trans (congrFun hdiv z))
      (SmoothSection.fst_sum _ w z)).trans ?_
    show (0 : ℍ[ℝ]) + ∑ j, m j • 0 = 0
    simp
  · refine (congrArg (_ + ·) (SmoothSection.snd_sum _ w z)).trans (PiLp.ext fun i => ?_)
    refine (congrArg₂ (· + ·) (S.hessian_formPair_snd hA hb z i) ?_).trans (h z i)
    show (∑ j, (w j z).1.snd).ofLp i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl

/-- A critical connection with its coefficients, at which the terms in `𝒵` vanish. -/
private structure Point (P : (Fin k → ℝ) → SliceTerm F) (𝒵 : Set (SliceTerm F)) where
  /-- The coefficients. -/
  coeff : EuclideanSpace ℝ (Fin k)
  /-- The connection. -/
  form : {a // F.forms.IsSmooth a}
  isCritical : (P coeff).IsCritical form.1
  function_eq_zero : ∀ Z ∈ 𝒵, Z.function form.1 = 0

/-- **Generic coefficients on a zero set**: for almost all of them the terms in `𝒵` see the kernel
of the extended Hessian at their common zeros among the critical connections, if the other terms
help to see it. -/
theorem ae_isDetected (hP : ∀ c A, F.IsConnection A →
    (P c).function A = S.function A + ∑ j, c j * (R j).function A) (𝒵 : Set (SliceTerm F)) :
    ∀ᵐ c : Fin k → ℝ, ∀ A (hA : (P c).IsCritical A), (∀ Z ∈ 𝒵, Z.function A = 0) →
      (P c).IsDetected (range R ∪ 𝒵) hA.1 → (P c).IsDetected 𝒵 hA.1 := by
  obtain ⟨Y, hY, hY', Φ, hΦ⟩ := F.forms.exists_dist_le_iff
  let V := EuclideanSpace ℝ (Fin k)
  let ψ (x : Point P 𝒵) : V × Y := (x.coeff, Φ x.form)
  let : PseudoMetricSpace (Point P 𝒵) := .induced ψ inferInstance
  have : SecondCountableTopology (Point P 𝒵) :=
    TopologicalSpace.secondCountableTopology_induced _ _ ψ
  have hψ : Continuous ψ := continuous_induced_dom
  let d (x : Point P 𝒵) : V := WithLp.toLp 2 fun j => (R j).function x.form.1
  let Q (x y : Point P 𝒵) : Prop := x.coeff = y.coeff ∧ F.IsGaugeEquivalent x.form.1 y.form.1
  have hx (x : Point P 𝒵) : F.IsConnection x.form.1 := x.isCritical.1
  choose W hW hWm using fun x : Point P 𝒵 => exists_isotropic
    (isSymmetric_hessian (S := P x.coeff) (hx x)) fun j => (R j).gradientPair (hx x)
  let C : Set (Point P 𝒵) := {x | (P x.coeff).IsDetected (range R ∪ 𝒵) (hx x) ∧
    ∃ u, (P x.coeff).hessian (hx x) u = 0 ∧ (∀ Z ∈ 𝒵, ⟪Z.gradientPair (hx x), u⟫ = 0) ∧ u ≠ 0}
  have key : volume (Point.coeff '' C) = 0 := by
    refine InstantonKnot.measure_image_eq_zero (R := Q) (d := d) volume ?_ ?_ W (fun x _ => hW x)
      ?_ ?_
    · exact continuous_fst.comp hψ
    · rintro x y ⟨hc, u, hu, h⟩
      refine ⟨hc, congrArg (WithLp.toLp 2) (funext fun j => ?_)⟩
      rw [← h, (R j).function_gaugeTransform (hx x) hu]
    · rintro x ⟨hdet, u, hu, huZ, hu0⟩
      refine ⟨_, fun hv => hu0 (hdet u hu fun Z hZ => hZ.elim ?_ (huZ Z)), hWm x 0 u ?_⟩
      · rintro ⟨j, rfl⟩
        exact congrFun (congrArg WithLp.ofLp hv) j
      · simpa using hu
    · rintro x ⟨hdet, -⟩ u hu hne
      have hu' := (hψ.tendsto x).comp hu
      obtain ⟨φ, g, δ, K, m, b, hφ, hg, hδ, hδ0, hK, hm, hb, hlim, hmb, hdiv, hlin⟩ :=
        exists_quotient hP (((PiLp.continuous_ofLp 2 _).tendsto _).comp hu'.fst_nhds)
          (fun n => (u n).isCritical) x.isCritical (fun ε hε =>
            (Metric.tendsto_nhds.1 hu'.snd_nhds ε hε).mono fun n hn => (hΦ _ _ ε hε.le).1 hn.le)
          fun n hc h => hne n ⟨WithLp.ofLp_injective 2 hc, h⟩
      have hm' := ((PiLp.continuous_toLp 2 _).tendsto m).comp hm
      let y (n : ℕ) : Point P 𝒵 := ⟨(u (φ n)).coeff, ⟨_, ((hx _).gaugeTransform (hg n)).1⟩,
        (u (φ n)).isCritical.gaugeTransform (hg n), fun Z hZ =>
          (Z.function_gaugeTransform (hx _) (hg n)).trans ((u (φ n)).function_eq_zero Z hZ)⟩
      have hslope (Z : SliceTerm F) := Z.tendsto_function_slope (hx x) hb
        (fun n => (hx _).gaugeTransform (hg n)) hδ hδ0 hK hlim
      have hL := hessian_formPair_add_sum_eq_zero (hx x) hb hdiv hlin
      refine ⟨φ, hφ, y, δ, max (‖(WithLp.toLp 2 m : V)‖ + 1) K, (WithLp.toLp 2 m, _),
        hWm x (WithLp.toLp 2 m) (formPair hb) hL, fun h0 => ?_, ?_, hm', ?_⟩
      · have hm0 : m = 0 := congrArg WithLp.ofLp (congrArg Prod.fst h0)
        refine hmb hm0 (funext fun z => congrArg
          (fun v : SmoothSection F.imaginaryPairs => (v z).1.snd) (hdet (formPair hb) ?_
            fun Z hZ => hZ.elim ?_ fun hZ => ?_))
        · simpa [hm0] using hL
        · rintro ⟨j, rfl⟩
          exact congrFun (congrArg WithLp.ofLp (congrArg Prod.snd h0)) j
        · refine tendsto_nhds_unique (hslope Z) (tendsto_const_nhds.congr fun n => ?_)
          rw [(y n).function_eq_zero Z hZ, x.function_eq_zero Z hZ, sub_self, mul_zero]
      · filter_upwards [hK, hm'.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn hn'
        refine ⟨⟨rfl, g n, hg n, rfl⟩, hδ n, max_le ?_ ?_⟩
        · have h1 : ‖(δ n)⁻¹ • ((u (φ n)).coeff - x.coeff)‖ < _ := hn'
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le, inv_mul_lt_iff₀ (hδ n),
            mul_comm] at h1
          refine (dist_eq_norm _ _).trans_le ?_
          exact h1.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hδ n).le)
        · have h1 := mul_le_mul_of_nonneg_right (le_max_right (‖(WithLp.toLp 2 m : V)‖ + 1) K)
            (hδ n).le
          exact (hΦ _ _ _ (mul_nonneg (le_max_of_le_left (by positivity)) (hδ n).le)).2 fun z =>
            (hn z).trans h1
      · refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
        refine (hslope (R j)).congr fun n => ?_
        rw [(R j).function_gaugeTransform (hx _) (hg n)]
        rfl
  filter_upwards [(PiLp.volume_preserving_toLp (Fin k)).quasiMeasurePreserving.ae
    (compl_mem_ae_iff.2 key)] with c hc A hA hZ hdet u hu huZ
  by_contra hu0
  exact hc ⟨⟨WithLp.toLp 2 c, ⟨A, hA.1.1⟩, hA, hZ⟩, ⟨hdet, u, hu, huZ, hu0⟩, rfl⟩

/-- **Generic coefficients**: for almost all of them the critical connections at which the terms see
the kernel of the extended Hessian are non-degenerate. -/
theorem ae_hessian_eq_zero (hP : ∀ c A, F.IsConnection A →
    (P c).function A = S.function A + ∑ j, c j * (R j).function A) :
    ∀ᵐ c : Fin k → ℝ, ∀ A (hA : (P c).IsCritical A),
      (∀ u, (P c).hessian hA.1 u = 0 →
        (∀ j, ∫ x, ⟪(R j).toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0) →
      ∀ u, (P c).hessian hA.1 u = 0 → u = 0 := by
  filter_upwards [ae_isDetected hP ∅] with c hc A hA hdet u hu
  refine hc A hA (by simp) (fun u hu h => hdet u hu fun j => ?_) u hu (by simp)
  rw [← inner_gradientPair]
  exact h _ (.inl (mem_range_self j))

end FurtherProofs.Orbifold.SliceTerm
