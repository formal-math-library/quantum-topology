/-
Parameters of solutions which satisfy infinitely many scalar equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.MeagreImages

/-!
# Parameters of solutions with infinitely many further equations

An equation depends on parameters, and its linearisation is Fredholm for fixed parameters.  Let some
of the solutions satisfy further equations: the inner product of a vector, which depends linearly on
the parameter, with each of infinitely many test vectors is given.  All these vectors are Lipschitz
functions of a value of the solution.  If the parameter can be changed in the direction of finitely
many independent tests with little effect on the equation, then the parameters of these solutions
are meagre.

## Main result

* `FurtherProofs.Orbifold.exists_isMeagre_of_inner_eq`
-/

open Set Filter Module Metric
open scoped NNReal RealInnerProductSpace Topology

namespace FurtherProofs.Orbifold

section Estimates

variable {Λ P W X A E Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X]
  [NormedAddCommGroup A] [PseudoMetricSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {z₀ : (Λ × P) × X} {C₁ C₂ : ℝ≥0}

/-- Differences of inner products. -/
private theorem abs_inner_sub_inner_le (u v u' v' : Z) :
    |⟪u, v⟫ - ⟪u', v'⟫| ≤ ‖u - u'‖ * ‖v'‖ + ‖u‖ * ‖v - v'‖ := by
  have h1 : ⟪u, v⟫ - ⟪u', v'⟫ = ⟪u - u', v'⟫ + ⟪u, v - v'⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [h1]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

/-- Two solutions of near equations. -/
private theorem abs_inner_le {V₀ V V' : W →L[ℝ] Z} {T₀ T T' : Z} {p p' : W} {d d' η η' M τ π : ℝ}
    (hQ : |⟪V p, T⟫ - ⟪V' p', T'⟫| ≤ d) (hT : ‖T' - T‖ ≤ d) (hV : ‖V' - V‖ ≤ d')
    (hT₀ : ‖T₀ - T‖ ≤ η) (hV₀ : ‖V₀ - V‖ ≤ η') (hM : ‖V₀‖ ≤ M) (hM' : ‖V'‖ ≤ M) (hτ : ‖T‖ ≤ τ)
    (hπ : ‖p'‖ ≤ π) :
    |⟪V₀ (p - p'), T₀⟫| ≤ d + (d' * π * τ + M * π * d) + (η' * τ + M * η) * ‖p - p'‖ := by
  have hM0 := (norm_nonneg _).trans hM
  have hπ0 := (norm_nonneg _).trans hπ
  have hd' := (norm_nonneg _).trans hV
  have hη' := (norm_nonneg _).trans hV₀
  have h1 : ⟪V₀ (p - p'), T₀⟫ = (⟪V p, T⟫ - ⟪V' p', T'⟫) + (⟪V' p', T'⟫ - ⟪V p', T⟫) +
      (⟪V₀ (p - p'), T₀⟫ - ⟪V (p - p'), T⟫) := by
    rw [map_sub V, inner_sub_left]
    ring
  have h2 := (abs_inner_sub_inner_le (V' p') T' (V p') T).trans (add_le_add
    (mul_le_mul ((V' - V).le_of_opNorm_le_of_le hV hπ) hτ (norm_nonneg _) (by positivity))
      (mul_le_mul (V'.le_of_opNorm_le_of_le hM' hπ) hT (norm_nonneg _) (by positivity)))
  have h3 := (abs_inner_sub_inner_le (V₀ (p - p')) T₀ (V (p - p')) T).trans (add_le_add
    (mul_le_mul ((V₀ - V).le_of_opNorm_le hV₀ _) hτ (norm_nonneg _) (by positivity))
      (mul_le_mul (V₀.le_of_opNorm_le hM _) hT₀ (norm_nonneg _) (by positivity)))
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hQ h2))
    (h3.trans_eq (by ring)))

/-- The estimate in terms of the parameters, if the vectors depend on them by a differentiable
map. -/
private theorem abs_inner_deriv_le {y : Λ × P → W} {y' : Λ × P →L[ℝ] W} {z z' : Λ × P}
    {V : W →L[ℝ] Z} {T : Z} {a B δ ε : ℝ} (hδ : ‖y z - y z' - y' (z - z')‖ ≤ δ * ‖z - z'‖)
    (h : |⟪V (y z - y z'), T⟫| ≤ a + B * ‖y z - y z'‖) (hB : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hBε : B * (‖y'‖ + 1) + ‖V‖ * ‖T‖ * δ ≤ min 1 ε) :
    |⟪V (y' (0, z.2 - z'.2)), T⟫| ≤
      a + (1 + ‖V‖ * ‖T‖ * ‖y'‖) * ‖z.1 - z'.1‖ + ε * ‖z.2 - z'.2‖ := by
  have hz : ‖z - z'‖ ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : y' (0, z.2 - z'.2) =
      (y z - y z') - (y z - y z' - y' (z - z')) - y' (z.1 - z'.1, 0) := by
    rw [sub_sub_cancel, ← map_sub]
    congr 1
    simp [Prod.ext_iff]
  have h2 (u : W) {r : ℝ} (hu : ‖u‖ ≤ r) : |⟪V u, T⟫| ≤ ‖V‖ * ‖T‖ * r :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (V.le_opNorm_of_le hu)
      (norm_nonneg _)).trans_eq (by ring))
  have h3 := h2 _ hδ
  have h4 := h2 _ (y'.le_opNorm_of_le (show ‖(z.1 - z'.1, (0 : P))‖ ≤ ‖z.1 - z'.1‖ by
    simp [Prod.norm_def]))
  have h5 : ‖y z - y z'‖ ≤ (‖y'‖ + 1) * ‖z - z'‖ := by
    have h5 := norm_le_norm_add_norm_sub' (y z - y z') (y' (z - z'))
    have h6 := y'.le_opNorm (z - z')
    nlinarith [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg (z - z'))]
  have h6 := mul_le_mul_of_nonneg_left h5 hB
  rw [h1, map_sub, map_sub, inner_sub_left, inner_sub_left]
  have h7 : (B * (‖y'‖ + 1) + ‖V‖ * ‖T‖ * δ) * ‖z - z'‖ ≤ ‖z.1 - z'.1‖ + ε * ‖z.2 - z'.2‖ := by
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (hBε.trans (min_le_left _ _))
      (norm_nonneg _)).trans_eq (one_mul _)) (mul_le_mul_of_nonneg_right
        (hBε.trans (min_le_right _ _)) (norm_nonneg _))
  rw [abs_le] at *
  constructor <;> linarith

/-- The constants in the estimate. -/
private theorem le_mul_add {K B C c C' a b x l : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hC' : 0 ≤ C') (ha : 0 ≤ a) (hx : 0 ≤ x) (hl : 0 ≤ l) (hb : b ≤ C' * x) :
    B * (K * (a + b)) + C * b + c * l ≤ (B * K * (1 + C') + C * C' + c) * (x + l + a) :=
  calc _ ≤ B * (K * ((1 + C') * (x + l + a))) + C * (C' * (x + l + a)) + c * (x + l + a) := by
        gcongr
        · nlinarith [mul_nonneg hC' ha, mul_nonneg hC' hl]
        · exact hb.trans (by gcongr; linarith)
        · linarith
    _ = _ := by ring

/-- **One test**: if two solutions near a given one have the given inner product with it, then the
difference of their parameters in the direction of the test is determined by the other data. -/
private theorem eventually_abs_inner_le {V : E → W →L[ℝ] Z} (hV : LipschitzWith C₁ V) {e₀ : E}
    {S : X → Set E} (he₀ : e₀ ∈ S z₀.2)
    (hS : ∀ x x' b b', b ∈ S x → b' ∈ S x' → dist b b' ≤ C₂ * ‖x - x'‖)
    {y : Λ × P → W} {y' : Λ × P →L[ℝ] W} (hy : HasStrictFDerivAt y y' z₀.1)
    {T : A → E → Z} {Q : A → E → ℝ} (hTQ : LocallyLipschitz fun x : A × E => (T x.1 x.2, Q x.1 x.2))
    (a₀ : A) : ∃ C : ℝ, ∀ ε > 0, ∀ᶠ z in 𝓝 ((z₀, a₀), (z₀, a₀)), ∀ b ∈ S z.1.1.2, ∀ b' ∈ S z.2.1.2,
      ⟪V b (y z.1.1.1), T z.1.2 b⟫ = Q z.1.2 b → ⟪V b' (y z.2.1.1), T z.2.2 b'⟫ = Q z.2.2 b' →
        |⟪V e₀ (y' (0, z.1.1.1.2 - z.2.1.1.2)), T a₀ e₀⟫| ≤
          C * (‖z.1.1.2 - z.2.1.2‖ + ‖z.1.1.1.1 - z.2.1.1.1‖ + ‖z.1.2 - z.2.2‖) +
            ε * ‖z.1.1.1.2 - z.2.1.1.2‖ := by
  obtain ⟨K, t, ht, hK⟩ := hTQ (a₀, e₀)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  obtain ⟨M, hM⟩ : ∃ M, M = ‖V e₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ‖T a₀ e₀‖ + 1 := ⟨_, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π, π = ‖y z₀.1‖ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ‖V e₀‖ * ‖T a₀ e₀‖ * ‖y'‖ := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ by positivity
  have hτ0 : 0 < τ := hτ ▸ by positivity
  have hπ0 : 0 < π := hπ ▸ by positivity
  have hc0 : 0 < c := hc ▸ by positivity
  refine ⟨(1 + M * π) * K * (1 + C₂) + π * τ * C₁ * C₂ + c, fun ε hε => ?_⟩
  -- how near the solutions are
  have h0 (c : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * δ ≤ e :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) _ _ (mul_zero c)).eventually_le_const he)
  obtain ⟨δ, hδr, hδK, hδC, hδ1, hδε, hδ⟩ := ((h0 1 hr).and ((h0 K one_pos).and
    ((h0 C₁ one_pos).and ((h0 1 one_pos).and ((h0 ((C₁ * τ + M * K) * (‖y'‖ + 1) +
      ‖V e₀‖ * ‖T a₀ e₀‖) (lt_min one_pos hε)).and self_mem_nhdsWithin))))).exists
  rw [one_mul] at hδr hδ1
  replace hδ : 0 < δ := hδ
  have h1 : ∀ᶠ z in 𝓝 ((z₀, a₀), (z₀, a₀)), C₂ * ‖z.1.1.2 - z₀.2‖ < δ ∧ dist z.1.2 a₀ < δ ∧
      C₂ * ‖z.2.1.2 - z₀.2‖ < δ ∧ dist z.2.2 a₀ < δ ∧ ‖y z.2.1.1‖ < π := by
    have h1 (f : (((Λ × P) × X) × A) × (((Λ × P) × X) × A) → ℝ) (hf : Continuous f)
        (hf0 : f ((z₀, a₀), (z₀, a₀)) = 0) : ∀ᶠ z in 𝓝 ((z₀, a₀), (z₀, a₀)), f z < δ :=
      hf.continuousAt.eventually_lt continuousAt_const (hf0.trans_lt hδ)
    refine (h1 _ (by fun_prop) (by simp)).and ((h1 _ (by fun_prop) (by simp)).and
      ((h1 _ (by fun_prop) (by simp)).and ((h1 _ (by fun_prop) (by simp)).and ?_)))
    have h2 : ContinuousAt (fun z : (((Λ × P) × X) × A) × (((Λ × P) × X) × A) => ‖y z.2.1.1‖)
        ((z₀, a₀), (z₀, a₀)) :=
      (ContinuousAt.comp' (f := fun z : (((Λ × P) × X) × A) × (((Λ × P) × X) × A) => z.2.1.1)
        (g := y) hy.continuousAt (by fun_prop)).norm
    exact h2.eventually_lt continuousAt_const (by simp [hπ])
  have h2 : ∀ᶠ z in 𝓝 ((z₀, a₀), (z₀, a₀)),
      ‖y z.1.1.1 - y z.2.1.1 - y' (z.1.1.1 - z.2.1.1)‖ ≤ δ * ‖z.1.1.1 - z.2.1.1‖ := by
    have h2 : Tendsto (fun z : (((Λ × P) × X) × A) × (((Λ × P) × X) × A) => (z.1.1.1, z.2.1.1))
      (𝓝 ((z₀, a₀), (z₀, a₀))) (𝓝 (z₀.1, z₀.1)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    exact h2.eventually (hy.isLittleO.bound hδ)
  filter_upwards [h1, h2] with ⟨⟨⟨p, x⟩, a⟩, ⟨⟨p', x'⟩, a'⟩⟩ ⟨hx, ha, hx', ha', hy'⟩ hp b hb b' hb'
    hR hR'
  dsimp only at *
  have hbe : dist b e₀ < δ := (hS _ _ _ _ hb he₀).trans_lt hx
  have hbe' : dist b' e₀ < δ := (hS _ _ _ _ hb' he₀).trans_lt hx'
  have hmem {a : A} {b : E} (ha : dist a a₀ < δ) (hb : dist b e₀ < δ) : (a, b) ∈ t :=
    hrt (mem_ball.2 ((max_lt ha hb).trans_le hδr))
  have hu := hmem ha hbe
  have hu' := hmem ha' hbe'
  have hu₀ : (a₀, e₀) ∈ t := hmem (by simpa using hδ) (by simpa using hδ)
  have hT {a a' : A} {b b' : E} {r : ℝ} (hu : (a, b) ∈ t) (hv : (a', b') ∈ t)
      (h : max (dist a a') (dist b b') ≤ r) :
      ‖T a b - T a' b'‖ ≤ K * r ∧ |Q a b - Q a' b'| ≤ K * r := by
    have h3 := hK.dist_le_mul _ hu _ hv
    rw [dist_eq_norm] at h3
    exact norm_prod_le_iff.1 (h3.trans (mul_le_mul_of_nonneg_left h K.2))
  have hV' {b b' : E} {r : ℝ} (h : dist b b' ≤ r) : ‖V b - V b'‖ ≤ C₁ * r := by
    have h3 := hV.dist_le_mul b b'
    rw [dist_eq_norm] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h C₁.2)
  have k1 := hT hu₀ hu (dist_comm a _ ▸ dist_comm b _ ▸ max_le ha.le hbe.le)
  have k2 := hT hu hu' (max_le_add_of_nonneg dist_nonneg dist_nonneg)
  have k3 := hV' (dist_comm b _ ▸ hbe.le)
  have k4 : ‖V b'‖ ≤ M := by
    have h3 := norm_le_norm_add_norm_sub' (V b') (V e₀)
    linarith [hV' hbe'.le]
  have k5 : ‖T a b‖ ≤ τ := by
    have h3 := norm_le_norm_add_norm_sub (T a₀ e₀) (T a b)
    linarith
  have k6 := abs_inner_le (hR.symm ▸ hR'.symm ▸ k2.2) (norm_sub_rev (T a b) _ ▸ k2.1)
    (hV' (dist_comm b _).ge) k1.1 k3 (M := M) (by linarith) k4 k5 hy'.le
  have k7 := abs_inner_deriv_le hp k6 (ε := ε) (by positivity) hδ.le hδ1 (hδε.trans_eq' (by ring))
  rw [← hc] at k7
  refine k7.trans (add_le_add_left ((le_mul_add K.coe_nonneg (show 0 ≤ 1 + M * π by positivity)
    (show 0 ≤ π * τ * C₁ by positivity) hc0.le C₂.coe_nonneg (norm_nonneg (a - a'))
      (norm_nonneg (x - x')) (norm_nonneg (p.1 - p'.1)) (hS _ _ _ _ hb hb')).trans_eq' ?_) _)
  rw [dist_eq_norm]
  ring

end Estimates

/-- **Solutions with infinitely many further equations** near a solution `z₀` have meagre parameters
in `P`.  The sets `S x` are the values of the solution `x`, and the vectors `V b (y z)` depend on
such a value `b` and on the parameters `z`.  For some coefficient in the compact set `K` their inner
products with the tests `T i` are the numbers `Q i`. -/
theorem exists_isMeagre_of_inner_eq {Λ P W X Y A E Z : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [PseudoMetricSpace E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {F : (Λ × P) × X → Y}
    {L : (Λ × P) × X →L[ℝ] Y} {z₀ : (Λ × P) × X} (hF : HasStrictFDerivAt F L z₀)
    (hL : (L ∘L .inr ℝ (Λ × P) X).IsFredholm) {C₁ C₂ : ℝ≥0} {V : E → W →L[ℝ] Z}
    (hV : LipschitzWith C₁ V) {e₀ : E} {S : X → Set E} (he₀ : e₀ ∈ S z₀.2)
    (hS : ∀ x x' b b', b ∈ S x → b' ∈ S x' → dist b b' ≤ C₂ * ‖x - x'‖)
    {y : Λ × P → W} {y' : Λ × P →L[ℝ] W} (hy : HasStrictFDerivAt y y' z₀.1) {ι : Type*}
    {T : ι → A → E → Z} {Q : ι → A → E → ℝ}
    (hTQ : ∀ i, LocallyLipschitz fun x : A × E => (T i x.1 x.2, Q i x.1 x.2))
    {K : Set A} (hK : IsCompact K) (h : ∀ a ∈ K, ∀ n : ℕ, ∃ m > n, ∃ i : Fin m → ι, ∀ δ > 0,
      ∃ q : Fin m → P, (∀ j k, ⟪V e₀ (y' (0, q k)), T (i j) a e₀⟫ = if j = k then 1 else 0) ∧
        ∀ k, ‖L ((0, q k), 0)‖ ≤ δ) :
    ∃ N ∈ 𝓝 z₀, IsMeagre ((fun z => z.1.2) '' {z ∈ N | F z = 0 ∧ ∃ a ∈ K, ∃ b ∈ S z.2, ∀ i,
      ⟪V b (y z.1), T i a b⟫ = Q i a b}) := by
  refine exists_isMeagre_image hF hL hK fun a ha n => ?_
  obtain ⟨m, hm, i, hi⟩ := h a ha n
  choose C hC using fun j => eventually_abs_inner_le (z₀ := z₀) hV he₀ hS hy (hTQ (i j)) a
  let τ : P →L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm ∘L
    .pi fun j => innerSL ℝ (T (i j) a e₀) ∘L V e₀ ∘L y' ∘L .inr ℝ Λ P
  have hτ (q : P) (j : Fin m) : τ q j = ⟪V e₀ (y' (0, q)), T (i j) a e₀⟫ := by
    simp [τ, real_inner_comm]
  refine ⟨m, hm, τ, ∑ j, C j, fun δ hδ => ?_, fun ε hε => ?_⟩
  · obtain ⟨q, hq, hqL⟩ := hi (δ / (m + 1)) (by positivity)
    let σ : EuclideanSpace ℝ (Fin m) →L[ℝ] P := ∑ k, (EuclideanSpace.proj k).smulRight (q k)
    have hσ (v : EuclideanSpace ℝ (Fin m)) : σ v = ∑ k, v k • q k := by simp [σ]
    refine ⟨σ, fun v => ?_, fun v => ?_⟩
    · ext j
      have h1 : τ (σ v) j = ∑ k, v k * τ (q k) j := by simp [hσ, map_sum]
      simp [h1, hτ, hq]
    · have h1 : L ((0, σ v), 0) = ∑ k, v k • L ((0, q k), 0) := by
        have h1 (p : P) : L ((0, p), 0) = (L ∘L .inl ℝ (Λ × P) X ∘L .inr ℝ Λ P) p := rfl
        simp only [h1, hσ, map_sum, map_smul]
      have h2 (k : Fin m) : ‖v k • L ((0, q k), 0)‖ ≤ ‖v‖ * (δ / (m + 1)) := by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le v k) (hqL k) (norm_nonneg _) (norm_nonneg _)
      rw [h1]
      refine (norm_sum_le_of_le _ fun k _ => h2 k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
        mul_comm]
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  · have h1 : ∀ᶠ z in 𝓝 ((z₀, a), (z₀, a)), ∀ j, ∀ b ∈ S z.1.1.2, ∀ b' ∈ S z.2.1.2,
        ⟪V b (y z.1.1.1), T (i j) z.1.2 b⟫ = Q (i j) z.1.2 b →
        ⟪V b' (y z.2.1.1), T (i j) z.2.2 b'⟫ = Q (i j) z.2.2 b' → |τ (z.1.1.1.2 - z.2.1.1.2) j| ≤
          C j * (‖z.1.1.2 - z.2.1.2‖ + ‖z.1.1.1.1 - z.2.1.1.1‖ + ‖z.1.2 - z.2.2‖) +
            ε / (m + 1) * ‖z.1.1.1.2 - z.2.1.1.2‖ := by
      refine eventually_all.2 fun j => (hC j (ε / (m + 1)) (by positivity)).mono fun z hz => ?_
      simpa only [hτ] using hz
    filter_upwards [h1] with z hz ⟨b, hb, h2⟩ ⟨b', hb', h3⟩
    have h4 (v : EuclideanSpace ℝ (Fin m)) : ‖v‖ ≤ ∑ j, |v j| := by
      have h4 := norm_sum_le Finset.univ fun j => (EuclideanSpace.basisFun (Fin m) ℝ).repr v j •
        EuclideanSpace.basisFun (Fin m) ℝ j
      rw [(EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v] at h4
      simpa [norm_smul] using h4
    refine (h4 _).trans ((Finset.sum_le_sum fun j _ => hz j b hb b' hb' (h2 _) (h3 _)).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    gcongr
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

end FurtherProofs.Orbifold
