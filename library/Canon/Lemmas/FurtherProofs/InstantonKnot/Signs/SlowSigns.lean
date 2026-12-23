/-
The signs of slow changes of the limit of an operator over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowLines

/-!
# Signs of slow changes

Let the slice term of an operator over a cylinder move slowly through a convex family of terms whose
constant operators are invertible.  Then the operator is invertible, and coherent signs give it a
sign.  Slow changes with the same limits are joined by slow ones, and signs multiply if one change
is followed by another one.  So the sign depends only on the limits, and it is a quotient of numbers
which belong to these.

## Main definitions

* `FurtherProofs.InstantonKnot.withoutBorder K`: the operator `K` without further unknowns and
  equations.
* `FurtherProofs.InstantonKnot.slowTerms a c s x y`: the slice terms which move slowly from one
  parameter of a family to another one.

## Main results

* `FurtherProofs.InstantonKnot.Orients.eq_of_path`: **signs along a path** of operators.
* `FurtherProofs.InstantonKnot.AreLineSigns.exists_eq_mul`: signs multiply if one path is followed
  by another one.
* `FurtherProofs.InstantonKnot.AreLineSigns.exists_of_slow`: **slow changes of the limit.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction NNReal
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Plain

variable {E F E' F' E'' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']

/-- The operator `K` without further unknowns and equations. -/
def withoutBorder (K : E →L[ℝ] F) : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ) :=
  K.prodMap (.id ℝ (Fin 0 → ℝ))

theorem eq_withoutBorder (S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)) :
    S = withoutBorder (corner S) :=
  ContinuousLinearMap.ext fun x => Prod.ext
    (congrArg (fun a => (S (x.1, a)).1) (Subsingleton.elim x.2 0)) (Subsingleton.elim _ _)

theorem isInvertible_withoutBorder {K : E →L[ℝ] F} (h : K.IsInvertible) :
    (withoutBorder K).IsInvertible :=
  h.prodMap (isInvertible_id _)

theorem glued_withoutBorder (P : Pieces E F (E' × E'') (F' × F'')) (K : E →L[ℝ] F)
    (K' : E' →L[ℝ] F') (K'' : E'' →L[ℝ] F'') :
    P.glued K (together (withoutBorder K') (withoutBorder K'')) = withoutBorder K := by
  refine (eq_withoutBorder _).trans ?_
  rw [Pieces.corner_glued]

/-- **Signs along a path** of invertible operators do not change. -/
theorem Orients.eq_of_path [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
    {σ : BorderFunction E F} (hσ : Orients 𝒟 σ)
    (h𝒟 : ∀ K ∈ 𝒟, ∀ K' ∈ 𝒟, K' - K ∈ approximable E F) {K : unitInterval → E →L[ℝ] F}
    (hK : Continuous K) (hi : ∀ u, (K u).IsInvertible) (h : ∀ u, K u ∈ 𝒟) :
    σ (withoutBorder (K 1)) = σ (withoutBorder (K 0)) := by
  have h2 (u : unitInterval) : withoutBorder (K u) - withoutBorder (K 0) ∈
      approximable (E × (Fin 0 → ℝ)) (F × (Fin 0 → ℝ)) := by
    have h3 : withoutBorder (K u) - withoutBorder (K 0) = (K u - K 0).prodMap 0 :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
    rw [h3]
    exact prodMap_mem_approximable (h𝒟 _ (h 0) _ (h u)) (zero_mem _)
  have h3 (u : unitInterval) := isInvertible_withoutBorder (hi u)
  have h4 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
  have h5 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
  have h6 := relSign_eq_one_of_path
    (T := fun t => withoutBorder (K (projIcc (0 : ℝ) 1 zero_le_one t)))
    ((hK.comp continuous_projIcc).continuousOn.prod_mapL ℝ continuousOn_const) (fun _ _ => h3 _)
    fun t _ => h4 ▸ h2 _
  rw [h4, h5] at h6
  rw [hσ.eq_mul_sign (S := withoutBorder (K 0)) (S' := withoutBorder (K 1)) (h 0) (h 1) (h3 0)
    (h3 1), sign_eq_relSign (h3 0) (h3 1) (h2 1), h6, mul_one]

end Plain

section Paths

variable {c : ℝ≥0} {R ℓ s : ℝ}

/-- The direction of time does not change the speed. -/
private theorem comp_mul_of_slow {Z : Type*} [PseudoMetricSpace Z] {ψ : ℝ → Z} (hs : s * s = 1)
    (hψ : LipschitzWith c ψ) : LipschitzWith c fun t => ψ (s * t) := .of_dist_le_mul fun t t' => by
  have h1 : dist (s * t) (s * t') = dist t t' := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← sq_eq_sq₀ (by positivity) dist_nonneg, mul_pow, sq_abs,
      sq s, hs, one_mul, Real.dist_eq]
  exact h1 ▸ hψ.dist_le_mul _ _

/-- One slow path after the other. -/
private theorem exists_followed {Z : Type*} [PseudoMetricSpace Z] {φ ψ : ℝ → Z} {y : Z}
    (hφ : LipschitzWith c φ) (hψ : LipschitzWith c ψ) (h : ∀ t ≥ R, φ t = y)
    (h' : ∀ t ≤ -R, ψ t = y) (hℓ : 2 * R ≤ ℓ) :
    ∃ θ : ℝ → Z, LipschitzWith c θ ∧ (∀ t ≤ ℓ - R, θ t = φ t) ∧ ∀ t ≥ R, θ t = ψ (t - ℓ) := by
  refine ⟨fun t => if t ≤ R then φ t else ψ (t - ℓ), .of_dist_le_mul fun s t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s]
      exact this t s (not_le.1 hst).le
    have h1 (u v : ℝ) : dist (ψ (u - ℓ)) (ψ (v - ℓ)) ≤ c * dist u v := by
      rw [← dist_sub_right u v ℓ]
      exact hψ.dist_le_mul _ _
    by_cases ht : t ≤ R
    · rw [if_pos ht, if_pos (hst.trans ht)]
      exact hφ.dist_le_mul s t
    rw [if_neg ht]
    by_cases hs : s ≤ R
    · rw [if_pos hs]
      have h2 : φ R = ψ (R - ℓ) := (h R le_rfl).trans (h' _ (by linarith)).symm
      have h3 := dist_triangle (φ s) (φ R) (ψ (t - ℓ))
      have h4 := hφ.dist_le_mul s R
      have h5 := h1 R t
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h4 h5 ⊢
      rw [h2] at h3
      rw [h2] at h4
      linarith
    · rw [if_neg hs]
      exact h1 s t
  · dsimp only
    split_ifs with h1
    · rfl
    · rw [h t (not_le.1 h1).le, h' _ (by linarith)]
  · dsimp only
    split_ifs with h1
    · rw [h t ht, h' _ (by linarith)]
    · rfl

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z} {X : Type*}
  [PseudoMetricSpace X] {a : C(D, X)} {x y : D}

/-- The slice terms which move slowly from the parameter `x` of the family `a` to its parameter
`y`. -/
def slowTerms (a : C(D, X)) (c : ℝ≥0) (s : ℝ) (x y : D) : Set (ℝ →ᵇ X) :=
  {b | ∃ ψ : ℝ → D, LipschitzWith c ψ ∧ (∀ᶠ t in atBot, ψ t = x) ∧ (∀ᶠ t in atTop, ψ t = y) ∧
    ∀ t, b t = a (ψ (s * t))}

theorem slowTerms_nonempty [CompactSpace D] (hD : Convex ℝ D) (hc : 0 < c) :
    (slowTerms a c s x y).Nonempty := by
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, η * dist (x : Z) y ≤ c := by
    refine ⟨c / (dist (x : Z) y + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [c.2]
  let ψ (t : ℝ) : D := ⟨AffineMap.lineMap (x : Z) y (projIcc (0 : ℝ) 1 zero_le_one (η * t) : ℝ),
    hD.lineMap_mem x.2 y.2 (projIcc (0 : ℝ) 1 zero_le_one (η * t)).2⟩
  have h1 : LipschitzWith c ψ := .of_dist_le_mul fun s t => by
    have h2 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul (η * s) (η * t)
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq (η * s), ← mul_sub, abs_mul,
      abs_of_pos hη, ← Real.dist_eq] at h2
    rw [Subtype.dist_eq, dist_lineMap_lineMap]
    refine (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hη' dist_nonneg
  refine ⟨(BoundedContinuousFunction.mkOfCompact a).compContinuous
    ⟨fun t => ψ (s * t), h1.continuous.comp (continuous_const_mul s)⟩, ψ, h1, ?_, ?_, fun t => rfl⟩
  · filter_upwards [eventually_le_atBot 0] with t ht
    refine Subtype.ext ?_
    change AffineMap.lineMap (x : Z) y (projIcc (0 : ℝ) 1 zero_le_one (η * t) : ℝ) = (x : Z)
    rw [projIcc_of_le_left _ (mul_nonpos_of_nonneg_of_nonpos hη.le ht),
      AffineMap.lineMap_apply_zero]
  · filter_upwards [eventually_ge_atTop η⁻¹] with t ht
    refine Subtype.ext ?_
    change AffineMap.lineMap (x : Z) y (projIcc (0 : ℝ) 1 zero_le_one (η * t) : ℝ) = (y : Z)
    rw [projIcc_of_right_le _ ((inv_le_iff_one_le_mul₀' hη).1 ht), AffineMap.lineMap_apply_one]

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 : Type*}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}

omit [FiniteDimensional ℝ W] in
/-- **Signs multiply** if one path is followed by another one after a long time. -/
theorem AreLineSigns.exists_eq_mul (hσ : AreLineSigns γ L L' hF' β σ) {r s t : 𝓛}
    {b : ℝ → ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {b' b'' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ ℓ, F.lineOperator F' γ L L' (b ℓ) ∈ F.lineOperators F' γ L L' (β r) (β t))
    (hb' : F.lineOperator F' γ L L' b' ∈ F.lineOperators F' γ L L' (β r) (β s))
    (hb'' : F.lineOperator F' γ L L' b'' ∈ F.lineOperators F' γ L L' (β s) (β t))
    (hi' : (F.lineOperator F' γ L L' b').IsInvertible)
    (hi'' : (F.lineOperator F' γ L L' b'').IsInvertible)
    (h' : ∀ᶠ ℓ in atTop, ∀ x, Ψ.sign * x < 7 / 8 * ℓ → b' x = b ℓ x)
    (h'' : ∀ᶠ ℓ in atTop, ∀ x, -Ψ.sign * x < 7 / 8 * ℓ → b'' x = b ℓ (x + Ψ.sign * ℓ)) :
    ∃ ℓ, σ r t (withoutBorder (F.lineOperator F' γ L L' (b ℓ))) =
      σ r s (withoutBorder (F.lineOperator F' γ L L' b')) *
        σ s t (withoutBorder (F.lineOperator F' γ L L' b'')) := by
  obtain ⟨A, hA⟩ := (hσ.multiplies r s t).exists
  obtain ⟨ε, hε, h1⟩ := hA (withoutBorder (F.lineOperator F' γ L L' b'))
    (withoutBorder (F.lineOperator F' γ L L' b'')) hb' hb'' (isInvertible_withoutBorder hi')
      (isInvertible_withoutBorder hi'')
  have h2 : Tendsto (fun i : Ioi (0 : ℝ) => 2 * (i : ℝ) - 2 * A) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop two_pos
      (map_val_Ioi_atTop 0).le)
  have h3 := MetricBundle.isSplitting_lineOperator (γ := γ) (L := L) (L' := L') hF' (a := A)
    (b := fun i => b (2 * i - 2 * A)) (b' := b') (b'' := b'') (fun δ hδ => ?_) (fun δ hδ => ?_) ε hε
  · obtain ⟨i, h4, h5⟩ := (h1.and h3).exists
    refine ⟨2 * i - 2 * A, ?_⟩
    have h6 := h4 _ (hb _) h5
    rwa [glued_withoutBorder, zero_mul, pow_zero, one_mul, one_mul] at h6
  · filter_upwards [h2.eventually h'] with i h4 x hx
    have h5 := A.2.out
    exact (norm_eq_zero.2 (sub_eq_zero.2 (h4 x (by linarith [i.2.out])))).trans_le hδ.le
  · filter_upwards [h2.eventually h'', h2.eventually_ge_atTop (12 * A)] with i h4 h5 x hx
    exact (norm_eq_zero.2 (sub_eq_zero.2 (h4 x (by linarith)))).trans_le hδ.le


section Slow

variable {Z : Type*} [NormedAddCommGroup Z] {D : Set Z}
  {a : C(D, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))} {ℓ : D → 𝓛}
  (hℓ : ∀ x, β (ℓ x) = a x) {c : ℝ≥0} {x y z : D}
  {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

omit [FiniteDimensional ℝ W] in
include hℓ in
/-- Slow changes have limits. -/
private theorem mem_lineOperators_of_mem_slowTerms (hb : b ∈ slowTerms a c Ψ.sign x y) :
    F.lineOperator F' γ L L' b ∈ F.lineOperators F' γ L L' (β (ℓ x)) (β (ℓ y)) := by
  obtain ⟨ψ, -, h₀, h₁, h2⟩ := hb
  have h3 {u : ℝ} {x : D} (h : ψ u = x) : β (ℓ x) = b (Ψ.sign * u) := by
    rw [hℓ, h2, Ψ.sign_mul_cancel_left, h]
  exact ⟨b, tendsto_const_nhds.congr' (h₀.mono fun _ => h3),
    tendsto_const_nhds.congr' (h₁.mono fun _ => h3), rfl⟩

variable [CompactSpace D]
  (hc : ∀ x y, ∀ b ∈ slowTerms a c Ψ.sign x y, (F.lineOperator F' γ L L' b).IsInvertible)

include hℓ hc

omit [FiniteDimensional ℝ W] in
/-- Signs multiply if one slow change is followed by another one. -/
private theorem AreLineSigns.exists_eq_mul_of_slow (hσ : AreLineSigns γ L L' hF' β σ)
    (hb : b ∈ slowTerms a c Ψ.sign x y) (hb' : b' ∈ slowTerms a c Ψ.sign y z) :
    ∃ b'' ∈ slowTerms a c Ψ.sign x z,
      σ (ℓ x) (ℓ z) (withoutBorder (F.lineOperator F' γ L L' b'')) =
        σ (ℓ x) (ℓ y) (withoutBorder (F.lineOperator F' γ L L' b)) *
          σ (ℓ y) (ℓ z) (withoutBorder (F.lineOperator F' γ L L' b')) := by
  obtain ⟨φ, hφ, φ₀, φ₁, h1⟩ := id hb
  obtain ⟨ψ, hψ, ψ₀, ψ₁, h2⟩ := id hb'
  obtain ⟨R, h3, h4⟩ : ∃ R, (∀ t ≥ R, φ t = y) ∧ ∀ t ≤ -R, ψ t = y := by
    obtain ⟨R, h3⟩ := eventually_atTop.1 φ₁
    obtain ⟨S, h4⟩ := eventually_atBot.1 ψ₀
    exact ⟨max R (-S), fun t ht => h3 t ((le_max_left _ _).trans ht), fun t ht => h4 t (by
      linarith [le_max_right R (-S)])⟩
  choose θ h5 h6 h7 using fun r : ℝ =>
    exists_followed hφ hψ h3 h4 (ℓ := max r (2 * R)) (le_max_right _ _)
  let B (r : ℝ) := (BoundedContinuousFunction.mkOfCompact a).compContinuous
    ⟨fun t => θ r (Ψ.sign * t), (h5 r).continuous.comp (continuous_const_mul _)⟩
  have h8 (r : ℝ) : B r ∈ slowTerms a c Ψ.sign x z := by
    refine ⟨θ r, h5 r, ?_, ?_, fun t => rfl⟩
    · filter_upwards [φ₀, eventually_le_atBot (max r (2 * R) - R)] with t h8 h9
      exact (h6 r t h9).trans h8
    · filter_upwards [(tendsto_atTop_add_const_right _ (-max r (2 * R)) tendsto_id).eventually ψ₁,
        eventually_ge_atTop R] with t h8 h9
      exact (h7 r t h9).trans h8
  have h9 := hσ.exists_eq_mul (b := B) (fun r => mem_lineOperators_of_mem_slowTerms hℓ (h8 r))
    (mem_lineOperators_of_mem_slowTerms hℓ hb) (mem_lineOperators_of_mem_slowTerms hℓ hb')
      (hc _ _ _ hb) (hc _ _ _ hb') ?_ ?_
  · obtain ⟨r, h10⟩ := h9
    exact ⟨B r, h8 r, h10⟩
  · filter_upwards [eventually_ge_atTop (8 * R)] with r hr t ht
    rw [h1]
    exact congrArg a (h6 r _ (by linarith [le_max_left r (2 * R)])).symm
  · filter_upwards [eventually_ge_atTop (8 * R), eventually_ge_atTop (2 * R)] with r hr hr' t ht
    have h9 : Ψ.sign * (t + Ψ.sign * r) = Ψ.sign * t + r := by
      rw [mul_add, Ψ.sign_mul_cancel_left]
    rw [h2]
    refine congrArg a (Eq.symm ?_)
    change θ r (Ψ.sign * (t + Ψ.sign * r)) = _
    rw [h9, h7 r _ (by linarith), max_eq_left hr', add_sub_cancel_right]

variable [NormedSpace ℝ Z]

/-- Slow changes with the same limits have the same sign. -/
private theorem AreLineSigns.eq_of_slow (hσ : AreLineSigns γ L L' hF' β σ) (hD : Convex ℝ D)
    (hb : b ∈ slowTerms a c Ψ.sign x y) (hb' : b' ∈ slowTerms a c Ψ.sign x y) :
    σ (ℓ x) (ℓ y) (withoutBorder (F.lineOperator F' γ L L' b')) =
      σ (ℓ x) (ℓ y) (withoutBorder (F.lineOperator F' γ L L' b)) := by
  obtain ⟨φ, hφ, φ₀, φ₁, h1⟩ := hb
  obtain ⟨ψ, hψ, ψ₀, ψ₁, h2⟩ := hb'
  obtain ⟨B, h3, h4, h5⟩ := exists_joined_of_slow hD a (comp_mul_of_slow Ψ.sign_mul_self hφ)
    (comp_mul_of_slow Ψ.sign_mul_self hψ)
  obtain rfl : B 0 = b := BoundedContinuousFunction.ext fun t => (h3 t).trans (h1 t).symm
  obtain rfl : B 1 = b' := BoundedContinuousFunction.ext fun t => (h4 t).trans (h2 t).symm
  have h6 (u) : B u ∈ slowTerms a c Ψ.sign x y := by
    obtain ⟨θ, h6, h7, h8⟩ := h5 u
    have h9 (t : ℝ) (h : φ t = ψ t) : θ (Ψ.sign * t) = φ t := by
      have h10 := h8 (Ψ.sign * t)
      rw [Ψ.sign_mul_cancel_left] at h10
      exact h10 h
    refine ⟨fun t => θ (Ψ.sign * t), comp_mul_of_slow Ψ.sign_mul_self h6, ?_, ?_, fun t => ?_⟩
    · filter_upwards [φ₀, ψ₀] with t h10 h11
      exact (h9 t (h10.trans h11.symm)).trans h10
    · filter_upwards [φ₁, ψ₁] with t h10 h11
      exact (h9 t (h10.trans h11.symm)).trans h10
    · exact (h7 t).trans (congrArg (fun u => a (θ u)) (Ψ.sign_mul_cancel_left t)).symm
  exact (hσ.orients (ℓ x) (ℓ y)).eq_of_path
    (fun K hK K' hK' => MetricBundle.sub_mem_approximable_of_mem_lineOperators hK hK')
    (K := fun u => F.lineOperator F' γ L L' (B u))
    ((F.continuous_lineOperator F' γ L L').comp B.continuous) (fun u => hc x y _ (h6 u))
      fun u => mem_lineOperators_of_mem_slowTerms hℓ (h6 u)

omit hc in
/-- **Slow changes of the limit** of an operator over a cylinder have signs which are quotients. -/
theorem AreLineSigns.exists_of_slow (hσ : AreLineSigns γ L L' hF' β σ) (hγ : IsDiracSymbol γ)
    (hD : Convex ℝ D) : ∃ c > 0, ∃ e : D → ℤ, (∀ x, e x * e x = 1) ∧
      ∀ x y, ∀ b ∈ slowTerms a c Ψ.sign x y, (F.lineOperator F' γ L L' b).IsInvertible ∧
        σ (ℓ x) (ℓ y) (withoutBorder (F.lineOperator F' γ L L' b)) = e x * e y := by
  obtain ⟨c, hc, h1⟩ := exists_isInvertible_of_slow (F := F) (F' := F') (L := L) (L' := L') hγ hD a
    fun x => hℓ x ▸ hσ.isInvertible (ℓ x)
  have h2 : ∀ x y, ∀ b ∈ slowTerms a c Ψ.sign x y, (F.lineOperator F' γ L L' b).IsInvertible :=
    fun x y b ⟨ψ, hψ, _, _, hb⟩ => h1 _ (comp_mul_of_slow Ψ.sign_mul_self hψ) b hb
  refine ⟨c, hc, ?_⟩
  rcases isEmpty_or_nonempty D with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 1, isEmptyElim, isEmptyElim⟩
  choose B hB using fun x => slowTerms_nonempty (a := a) (s := Ψ.sign) (x := x₀) (y := x) hD hc
  have h3 (x : D) := (hσ.orients (ℓ x₀) (ℓ x)).mul_self
    (mem_lineOperators_of_mem_slowTerms hℓ (hB x)) (isInvertible_withoutBorder (h2 _ _ _ (hB x)))
  refine ⟨_, h3, fun x y b hb => ⟨h2 _ _ _ hb, ?_⟩⟩
  obtain ⟨b', h4, h5⟩ := hσ.exists_eq_mul_of_slow hℓ h2 (hB x) hb
  rw [hσ.eq_of_slow hℓ h2 hD h4 (hB y), h5, ← mul_assoc, h3 x, one_mul]

end Slow

end FurtherProofs.InstantonKnot
