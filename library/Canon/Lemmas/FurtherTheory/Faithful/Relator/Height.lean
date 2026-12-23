import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Expansion
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Lowering

/-!
# Heights of tuples and their pushes

The real part of the trace of the relator times a fixed matrix is a function on the tuples in
`SU(n)`.  There is a push at every tuple where its derivative is not zero, and at every tuple where
its second derivative is negative on a space of three parameters.

## Main definitions

* `FurtherTheory.Faithful.Relator.height`: the function.
* `FurtherTheory.Faithful.Relator.slope`, `FurtherTheory.Faithful.Relator.curvature`: its first and
  second derivatives along exponentials.

## Main results

* `FurtherTheory.Faithful.Relator.exists_push_of_slope_ne_zero`: pushes at regular tuples.
* `FurtherTheory.Faithful.Relator.exists_push_of_curvature_neg`: pushes at other tuples.
-/

open Filter Topology Matrix Asymptotics FlatConnection Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace FurtherTheory.Faithful.Relator

section Cutoff

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] [T1Space X] {f : X → ℝ} {K : Set X}

/-- A motion of the points near `x₀` that lowers the function up to a linear term, cut off outside
a neighbourhood, is a push. -/
theorem exists_push_of_eventually_le (hK : IsClosed K) {x₀ : X} (hx : x₀ ∉ K)
    {E : Parameters × X → X} (hE : Continuous E) (hE0 : ∀ x, E (0, x) = x) {σ : X → Parameters}
    (hσ : Continuous σ) {κ : ℝ} (hκ : 0 < κ) (h : ∀ᶠ p in 𝓝 ((0 : Parameters), x₀),
      f (E p) ≤ f p.2 + ⟪σ p.2, p.1⟫ - κ * ‖p.1‖ ^ 2) : ∃ P : Push f K, 0 < P.drop x₀ := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hU
  obtain ⟨W, hWV, hW, hxW⟩ := eventually_nhds_iff.1 hV
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed
    (hW.inter hK.isOpen_compl).isClosed_compl (isClosed_singleton (x := x₀))
    (disjoint_singleton_right.2 fun h => h ⟨hxW, hx⟩)
  have hφW : ∀ x, φ x ≠ 0 → x ∈ W ∧ x ∉ K := fun x hx => by
    by_contra h
    exact hx (hφ0 h)
  refine ⟨{
    move := fun p => E (φ p.2 • p.1, p.2)
    slope := fun x => φ x • σ x
    drop := fun x => κ * (φ x * r) ^ 2
    radius := r
    continuous_move := by fun_prop
    continuous_slope := by fun_prop
    continuous_drop := by fun_prop
    radius_pos := hr
    drop_nonneg := fun x => by positivity
    move_eq := fun v x h0 => ?_
    drop_eq_zero := fun x hxK => ?_
    le := fun v x hv => ?_ }, ?_⟩
  · have h1 : φ x = 0 := by simpa [hκ.ne', hr.ne'] using h0
    simp only [h1, zero_smul, hE0]
  · have h1 : φ x = 0 := by_contra fun h => (hφW x h).2 hxK
    simp [h1]
  · by_cases h0 : φ x = 0
    · simp [h0, hE0]
    · have h1 := hUV (x := φ x • v) (hrU (by
        rw [mem_closedBall_zero_iff, norm_smul, hv, Real.norm_of_nonneg (hφ x).1]
        exact mul_le_of_le_one_left hr.le (hφ x).2)) (hWV x (hφW x h0).1)
      simpa [real_inner_smul_left, real_inner_smul_right, norm_smul, hv, mul_pow] using h1
  · have h1 : φ x₀ = 1 := hφ1 rfl
    simp only [h1]
    positivity

end Cutoff

section Jets

variable {n : ℕ} {S : Type*}

/-- The jet at a word is linear to first order and quadratic to second order. -/
theorem exists_wordJet_eq (a : S → specialUnitaryGroup (Fin n) ℂ) (w : FreeGroup S) :
    ∃ (D : (S → suAlgebra n) →ₗ[ℝ] suAlgebra n)
      (C : (S → suAlgebra n) →ₗ[ℝ] (S → suAlgebra n) →ₗ[ℝ] suAlgebra n),
      ∀ X, (wordJet a X w).fst = D X ∧ (wordJet a X w).snd = C X X := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, 0, fun X => by simp⟩
  | of x => exact ⟨LinearMap.proj x, 0, fun X => by simp⟩
  | inv_of x _ => exact ⟨-(suAd n (a x)⁻¹ ∘ₗ LinearMap.proj x), 0, fun X => by simp⟩
  | mul v w hv hw =>
    obtain ⟨D, C, h⟩ := hv
    obtain ⟨D', C', h'⟩ := hw
    exact ⟨D + suAd n (FreeGroup.lift a v) ∘ₗ D', C + C'.compr₂ (suAd n (FreeGroup.lift a v)) +
      (bracket n).compl₁₂ D (suAd n (FreeGroup.lift a v) ∘ₗ D'), fun X => by simp [← h, ← h']⟩

/-- The adjoint representation is continuous in both variables. -/
theorem continuous_suAd {P : Type*} [TopologicalSpace P] {k : P → specialUnitaryGroup (Fin n) ℂ}
    {X : P → suAlgebra n} (hk : Continuous k) (hX : Continuous X) :
    Continuous fun p => suAd n (k p) (X p) :=
  continuous_induced_rng.2 (((continuous_subtype_val.comp hk).mul
    (continuous_subtype_val.comp hX)).mul (continuous_subtype_val.comp hk).star)

/-- The bracket is continuous in both variables. -/
theorem continuous_bracket {P : Type*} [TopologicalSpace P] {X Y : P → suAlgebra n}
    (hX : Continuous X) (hY : Continuous Y) : Continuous fun p => bracket n (X p) (Y p) :=
  continuous_induced_rng.2 (((continuous_subtype_val.comp hX).mul
    (continuous_subtype_val.comp hY)).sub ((continuous_subtype_val.comp hY).mul
      (continuous_subtype_val.comp hX)))

attribute [local instance] isTopologicalGroup_su in
/-- The jet at a word depends continuously on the tuple and on the elements of the Lie algebra. -/
theorem continuous_wordJet {P : Type*} [TopologicalSpace P]
    {a : P → S → specialUnitaryGroup (Fin n) ℂ} {X : P → S → suAlgebra n}
    (ha : ∀ x, Continuous fun p => a p x) (hX : ∀ x, Continuous fun p => X p x) (w : FreeGroup S) :
    (Continuous fun p => (wordJet (a p) (X p) w).val) ∧
    (Continuous fun p => (wordJet (a p) (X p) w).fst) ∧
      Continuous fun p => (wordJet (a p) (X p) w).snd := by
  induction w using FreeGroup.induction_on with
  | C1 => simp only [map_one]; exact ⟨continuous_const, continuous_const, continuous_const⟩
  | of x => simp only [wordJet_of]; exact ⟨ha x, hX x, continuous_const⟩
  | inv_of x h =>
    simp only [map_inv, Jet.val_inv, Jet.fst_inv, Jet.snd_inv]
    exact ⟨h.1.inv, (continuous_suAd h.1.inv h.2.1).neg, (continuous_suAd h.1.inv h.2.2).neg⟩
  | mul v w hv hw =>
    have h1 := continuous_suAd hv.1 hw.2.1
    simp only [map_mul, Jet.val_mul, Jet.fst_mul, Jet.snd_mul]
    exact ⟨hv.1.mul hw.1, hv.2.1.add h1,
      (hv.2.2.add (continuous_suAd hv.1 hw.2.2)).add (continuous_bracket hv.2.1 h1)⟩

end Jets

variable {g n : ℕ}

/-- The negative real part of the trace of a matrix times a fixed matrix. -/
def heightForm (B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun Y := -(Matrix.trace (Y * B)).re
  map_add' Y Z := by simp [add_mul]; ring
  map_smul' r Y := by simp

/-- The height of a tuple: the negative real part of the trace of the relator times a fixed
matrix. -/
def height (B : Matrix (Fin n) (Fin n) ℂ) (a : Tuple g n) : ℝ :=
  heightForm B (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1

/-- The jet at the relator. -/
def relatorJet (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) : Jet n :=
  wordJet a X (FreeGroup.mk (surfaceWord g))

/-- The derivative of the height along exponentials. -/
def slope (B : Matrix (Fin n) (Fin n) ℂ) (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) : ℝ :=
  heightForm B ((relatorJet a X).fst.1 * (relatorJet a X).val.1)

/-- The second derivative of the height along exponentials. -/
def curvature (B : Matrix (Fin n) (Fin n) ℂ) (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) :
    ℝ :=
  heightForm B (((relatorJet a X).fst.1 * (relatorJet a X).fst.1 + (relatorJet a X).snd.1) *
    (relatorJet a X).val.1)

variable {B : Matrix (Fin n) (Fin n) ℂ}

/-- **The expansion of the height** at a moved tuple. -/
theorem isBigO_height {P : Type*} {l : Filter P} {s : P → ℝ} (hs : Tendsto s l (𝓝 0))
    {a : P → Tuple g n} {X : P → Fin g × Fin 2 → suAlgebra n}
    (hX : ∀ x, (fun p => (X p x).1) =O[l] s) :
    (fun p => height B (moved (a p) (X p)) - (height B (a p) + slope B (a p) (X p) +
      1 / 2 * curvature B (a p) (X p))) =O[l] fun p => s p ^ 3 := by
  have h := (isExpansion_wordJet (a := a) hs hX (FreeGroup.mk (surfaceWord g))).sub
  refine (((LinearMap.toContinuousLinearMap (heightForm B)).isBigO_comp _ _).trans h).congr_left
    fun p => ?_
  show heightForm B _ = _
  rw [map_sub]
  congr 1
  rw [Jet.approx, add_mul, add_mul, one_mul, smul_mul_assoc, map_add, map_add, map_smul]
  simp only [height, slope, curvature, relatorJet, val_wordJet, smul_eq_mul]

variable (B) in
/-- The derivative of the height is linear. -/
theorem exists_slope_eq (a : Tuple g n) :
    ∃ L : (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] ℝ, ∀ X, slope B a X = L X := by
  obtain ⟨D, C, h⟩ := exists_wordJet_eq a (FreeGroup.mk (surfaceWord g))
  refine ⟨heightForm B ∘ₗ LinearMap.mulRight ℝ (FreeGroup.lift a (FreeGroup.mk
    (surfaceWord g))).1 ∘ₗ
    (suAlgebra n).subtype ∘ₗ D, fun X => ?_⟩
  simp [slope, relatorJet, ← h]

variable (B) in
/-- The second derivative of the height is quadratic. -/
theorem exists_curvature_eq (a : Tuple g n) :
    ∃ Q : (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] (Fin g × Fin 2 → suAlgebra n) →ₗ[ℝ] ℝ,
      ∀ X, curvature B a X = Q X X := by
  obtain ⟨D, C, h⟩ := exists_wordJet_eq a (FreeGroup.mk (surfaceWord g))
  refine ⟨((LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).compl₁₂ ((suAlgebra n).subtype ∘ₗ D)
    ((suAlgebra n).subtype ∘ₗ D) + C.compr₂ (suAlgebra n).subtype).compr₂ (heightForm B ∘ₗ
      LinearMap.mulRight ℝ (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1), fun X => ?_⟩
  simp [curvature, relatorJet, ← h]

/-- The height and its derivatives are continuous. -/
theorem continuous_height {P : Type*} [TopologicalSpace P] {a : P → Tuple g n}
    {X : P → Fin g × Fin 2 → suAlgebra n} (ha : Continuous a) (hX : Continuous X) :
    (Continuous fun p => height B (a p)) ∧ (Continuous fun p => slope B (a p) (X p)) ∧
      Continuous fun p => curvature B (a p) (X p) := by
  obtain ⟨h1, h2, h3⟩ := continuous_wordJet (fun x => (continuous_apply x).comp ha)
    (fun x => (continuous_apply x).comp hX) (FreeGroup.mk (surfaceWord g))
  have hB := (LinearMap.toContinuousLinearMap (heightForm B)).continuous
  have h1 := continuous_subtype_val.comp h1
  have h2 := continuous_subtype_val.comp h2
  refine ⟨(hB.comp h1).congr fun p => ?_, hB.comp (h2.mul h1),
    hB.comp (((h2.mul h2).add (continuous_subtype_val.comp h3)).mul h1)⟩
  exact congrArg (fun k : specialUnitaryGroup (Fin n) ℂ => heightForm B k.1) (val_wordJet _ _ _)

/-- The moved tuple depends continuously on the tuple and on the elements of the Lie algebra. -/
theorem continuous_moved {P : Type*} [TopologicalSpace P] {a : P → Tuple g n}
    {X : P → Fin g × Fin 2 → suAlgebra n} (ha : Continuous a) (hX : Continuous X) :
    Continuous fun p => moved (a p) (X p) :=
  continuous_pi fun x => (continuous_induced_rng.2 (contDiff_suExp.continuous.comp
    ((continuous_apply x).comp hX)) : Continuous fun p => suExp (X p x)).mul
      ((continuous_apply x).comp ha)

attribute [local instance] compactSpace_su

variable {K : Set (Tuple g n)} {a : Tuple g n}

/-- **A push at a tuple where the derivative of the height does not vanish.** -/
theorem exists_push_of_slope_ne_zero (hK : IsClosed K) (ha : a ∉ K)
    {X : Fin g × Fin 2 → suAlgebra n} (hX : slope B a X ≠ 0) :
    ∃ P : Push (height B) K, 0 < P.drop a := by
  obtain ⟨Y, hY⟩ : ∃ Y, slope B a Y < 0 := by
    obtain ⟨L, hL⟩ := exists_slope_eq B a
    rcases hX.lt_or_gt with h | h
    · exact ⟨X, h⟩
    · exact ⟨-X, by rw [hL, map_neg, ← hL]; linarith⟩
  set c := -slope B a Y with hc
  have hc0 : 0 < c := by linarith
  refine exists_push_of_eventually_le hK ha (E := fun p => moved p.2 (‖p.1‖ ^ 2 • Y))
    (continuous_moved continuous_snd ((continuous_fst.norm.pow 2).smul continuous_const))
    (fun x => by simp) (σ := fun _ => 0) continuous_const (κ := c / 4) (by positivity) ?_
  have hs : Tendsto (fun p : Parameters × Tuple g n => ‖p.1‖ ^ 2) (𝓝 (0, a)) (𝓝 0) :=
    (continuous_fst.norm.pow 2).tendsto' _ _ (by simp)
  obtain ⟨C, hC0, hC⟩ := (isBigO_height (B := B) hs (a := fun p => p.2) (X :=
    fun p => ‖p.1‖ ^ 2 • Y)
    fun x => by
      simpa using (isBigO_refl (fun p : Parameters × Tuple g n => ‖p.1‖ ^ 2) _).smul
        (isBigO_const_const (Y x).1 (one_ne_zero' ℝ) _)).exists_pos
  obtain ⟨-, h1, h2⟩ := continuous_height (B := B) (continuous_snd (X := Parameters)
    (Y := Tuple g n))
    (continuous_const (y := Y))
  filter_upwards [hC.bound, h1.continuousAt.eventually_lt (continuousAt_const (y := -(c / 2)))
    (show slope B a Y < -(c / 2) by linarith),
    (hs.mul h2.continuousAt.tendsto).eventually_lt_const (u := c / 8)
      (by simpa using by positivity),
    (hs.mul hs).eventually_lt_const (u := c / (8 * C)) (by simpa using by positivity)]
    with p h3 h4 h5 h6
  obtain ⟨L, hL⟩ := exists_slope_eq B p.2
  obtain ⟨Q, hQ⟩ := exists_curvature_eq B p.2
  rw [hL, map_smul, ← hL, hQ, map_smul, map_smul, LinearMap.smul_apply, ← hQ] at h3
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  have h7 := (abs_le.1 h3).2
  simp only [smul_eq_mul] at h7
  rw [lt_div_iff₀ (by positivity)] at h6
  have h8 : 0 ≤ ‖p.1‖ ^ 2 := by positivity
  rw [inner_zero_left, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left h4.le h8, mul_le_mul_of_nonneg_left h5.le h8,
    mul_le_mul_of_nonneg_left h6.le h8]

/-- A quadratic form that is negative definite at a point is uniformly negative near it. -/
theorem exists_eventually_le_of_neg {X : Type*} [TopologicalSpace X] {q : Parameters × X → ℝ}
    (hq : Continuous q) (hh : ∀ (t : ℝ) v x, q (t • v, x) = t ^ 2 * q (v, x)) {x₀ : X}
    (h : ∀ v ≠ 0, q (v, x₀) < 0) : ∃ κ > 0, ∀ᶠ x in 𝓝 x₀, ∀ v, q (v, x) ≤ -(κ * ‖v‖ ^ 2) := by
  have hS : IsCompact (Metric.sphere (0 : Parameters) 1) := isCompact_sphere _ _
  obtain ⟨v₀, hv₀, hm⟩ := hS.exists_isMaxOn (NormedSpace.sphere_nonempty.2 zero_le_one)
    (hq.comp (continuous_id.prodMk continuous_const) : Continuous fun v => q (v, x₀)).continuousOn
  have h0 : q (v₀, x₀) < 0 := h v₀ fun h0 => by simp [h0] at hv₀
  refine ⟨-q (v₀, x₀) / 2, by linarith, ?_⟩
  have hm' : ∀ v ∈ Metric.sphere (0 : Parameters) 1, q (v, x₀) ≤ q (v₀, x₀) := fun v hv => hm hv
  filter_upwards [hS.eventually_forall_of_forall_eventually
    (P := fun x v => q (v, x) < q (v₀, x₀) / 2) fun v hv =>
      ((hq.comp continuous_swap).tendsto (x₀, v)).eventually_lt_const
        (show q (v, x₀) < q (v₀, x₀) / 2 by linarith [hm' v hv])] with x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using (hh 0 0 x).le
  · have h1 := norm_pos_iff.2 hv
    have h2 := hh ‖v‖ (‖v‖⁻¹ • v) x
    rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul] at h2
    have h3 := hx (‖v‖⁻¹ • v) (by simp [norm_smul, h1.ne'])
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg ‖v‖)]

/-- **A push at a tuple where the second derivative of the height is negative** on a space of three
parameters. -/
theorem exists_push_of_curvature_neg (hK : IsClosed K) (ha : a ∉ K)
    (ι : Parameters →ₗ[ℝ] (Fin g × Fin 2 → suAlgebra n)) (hι : ∀ v ≠ 0, curvature B a (ι v) < 0) :
    ∃ P : Push (height B) K, 0 < P.drop a := by
  have hιc : Continuous ι := ι.continuous_of_finiteDimensional
  have hι' := hιc.comp (continuous_fst (X := Parameters) (Y := Tuple g n))
  obtain ⟨κ, hκ, hκa⟩ := exists_eventually_le_of_neg (continuous_height
    (B := B) continuous_snd hι').2.2
    (fun t v x => by
      obtain ⟨Q, hQ⟩ := exists_curvature_eq B x
      simp [hQ]
      ring) hι
  let σ : Tuple g n → Parameters := fun x =>
    WithLp.toLp 2 fun i => slope B x (ι (EuclideanSpace.single i 1))
  have hσ : ∀ x v, ⟪σ x, v⟫ = slope B x (ι v) := fun x v => by
    obtain ⟨L, hL⟩ := exists_slope_eq B x
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [σ, hL, PiLp.inner_apply]
  refine exists_push_of_eventually_le hK ha (E := fun p => moved p.2 (ι p.1))
    (continuous_moved continuous_snd hι') (fun x => by simp) (σ := σ)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_height continuous_id continuous_const).2.1)) (κ := κ / 4) (by positivity) ?_
  have hs : Tendsto (fun p : Parameters × Tuple g n => ‖p.1‖) (𝓝 (0, a)) (𝓝 0) :=
    continuous_fst.norm.tendsto' _ _ (by simp)
  obtain ⟨C, hC0, hC⟩ := (isBigO_height (B := B) hs (a := fun p => p.2) (X := fun p => ι p.1)
    fun x => ((LinearMap.toContinuousLinearMap ((suAlgebra n).subtype ∘ₗ LinearMap.proj x ∘ₗ
      ι)).isBigO_comp Prod.fst _).norm_right).exists_pos
  filter_upwards [hC.bound, (continuous_snd.tendsto (0, a)).eventually hκa,
    hs.eventually_lt_const (u := κ / (4 * C)) (by positivity)] with p h3 h4 h5
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  have h7 := (abs_le.1 h3).2
  have h8 := h4 p.1
  rw [lt_div_iff₀ (by positivity)] at h5
  rw [hσ]
  simp only [Function.comp_apply] at h8
  nlinarith [mul_le_mul_of_nonneg_left h5.le (sq_nonneg ‖p.1‖)]

end FurtherTheory.Faithful.Relator
