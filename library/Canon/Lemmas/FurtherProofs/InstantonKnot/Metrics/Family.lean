/-
Smooth families of Riemannian metrics on a manifold with frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic

/-!
# Families of metrics

The metrics of a smooth family are close to each other on compact sets, and so are the components of
the curvature of a connection along the frames, in terms of the curvature.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily G`: the metrics `G s` depend smoothly on
  the parameter and the point.
* `FurtherProofs.InstantonKnot.MetricFrame.IsConstOff G K`: they are the same off the set `K`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.eventually_abs_mul_inv_sub_le`: the
  metrics are close to each other on compact sets.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.eventually_norm_curvature_sub_le`: so is
  the curvature of a connection.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

namespace MetricFrame

/-- The metrics `G s` depend smoothly on the parameter `s` and the point. -/
def IsSmoothFamily (G : P → T.Stretch) : Prop :=
  ∀ (k : T.Index) (i j : Fin n), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
    (fun z : P × M => (G z.1).turned k z.2 i j) (univ ×ˢ T.source k)

/-- The metrics `G s` are the same off the set `K`. -/
def IsConstOff {P : Type*} (G : P → T.Stretch) (K : Set M) : Prop :=
  ∀ s t, ∀ x ∉ K, (G s).toFun x = (G t).toFun x

variable {G : P → T.Stretch}

/-- A family of one metric. -/
theorem isSmoothFamily_const (G : T.Stretch) : IsSmoothFamily fun _ : P => G := fun k i j =>
  (G.contMDiffOn_turned k i j).comp contMDiffOn_snd fun _ hz => hz.2

/-- A change of the parameters. -/
theorem IsSmoothFamily.comp (hG : IsSmoothFamily G) {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothFamily (G ∘ φ) := fun k i j => by
  have h1 : ContMDiff (𝓘(ℝ, Q).prod I) (𝓘(ℝ, P).prod I) ∞ fun z : Q × M => (φ z.1, z.2) :=
    (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (hG k i j).comp h1.contMDiffOn fun _ hz => ⟨mem_univ _, hz.2⟩

/-- The entries of a rotation are at most one. -/
theorem abs_turn_apply_le (T : MetricFrame I M n) (k : T.Index) (x : M) (i j : Fin n) :
    |T.turn k x i j| ≤ 1 := by
  have h1 := congrFun (congrFun (T.turn_mul_transpose k x) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : T.turn k x i j ^ 2 ≤ 1 := by
    rw [← h1]
    refine (le_of_eq ?_).trans (Finset.single_le_sum (f := fun j =>
      T.turn k x i j * (T.turn k x)ᵀ j i) (fun j _ => mul_self_nonneg _) (Finset.mem_univ j))
    rw [Matrix.transpose_apply, pow_two]
  exact abs_le_one_iff_mul_self_le_one.2 (by rwa [← pow_two])

/-- Fields of matrices which are small in a gauge are small. -/
private theorem abs_apply_le (T : MetricFrame I M n) (k : T.Index) (x : M)
    {Z : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a b, |(T.turn k x * Z * (T.turn k x)ᵀ) a b| ≤ δ / (n * n + 1)) (i j : Fin n) :
    |Z i j| ≤ δ := by
  set Y := T.turn k x * Z * (T.turn k x)ᵀ with hY
  have h1 : Z = (T.turn k x)ᵀ * Y * T.turn k x := by
    calc Z = ((T.turn k x)ᵀ * T.turn k x) * Z * ((T.turn k x)ᵀ * T.turn k x) := by
          rw [transpose_mul_of_mem (T.turn_mem k x), one_mul, mul_one]
      _ = _ := by simp only [hY, Matrix.mul_assoc]
  have h2 : Z i j = ∑ a, ∑ b, T.turn k x b i * Y b a * T.turn k x a j := by
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)).trans
      (b := ∑ _a : Fin n, ∑ _b : Fin n, δ / (n * n + 1)) ?_)
  · rw [abs_mul, abs_mul]
    have h3 := h b a
    have h4 := T.abs_turn_apply_le k x b i
    have h5 := T.abs_turn_apply_le k x a j
    calc _ ≤ 1 * (δ / (n * n + 1)) * 1 := by gcongr
      _ = _ := by ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- **The metrics of a family are close to each other** on compact sets. -/
theorem IsSmoothFamily.eventually_abs_mul_inv_sub_le (hG : IsSmoothFamily G) {K : Set M}
    (hK : IsCompact K) (s₀ : P) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ i j,
      |((G s).toFun x * ((G s₀).toFun x)⁻¹) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ := by
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  set k := T.index x
  have hk : T.source k ∈ 𝓝 x := (T.isOpen_source k).mem_nhds (T.mem_source_index x)
  have hδ' : 0 < δ / (n * n + 1) := by positivity
  -- the quotient in the gauge
  have h0 (s : P) (y : M) : T.turn k y * ((G s).toFun y * ((G s₀).toFun y)⁻¹ - 1) * (T.turn k y)ᵀ =
      (G s).turned k y * (G s₀).inv.turned k y - 1 := by
    have h1 : (G s₀).inv.turned k y = T.turn k y * ((G s₀).toFun y)⁻¹ * (T.turn k y)ᵀ := rfl
    rw [h1, mul_sub, sub_mul, mul_one, T.turn_mul_transpose]
    congr 1
    calc _ = T.turn k y * (G s).toFun y * (1 : Matrix (Fin n) (Fin n) ℝ) * ((G s₀).toFun y)⁻¹ *
          (T.turn k y)ᵀ := by simp only [Matrix.mul_assoc, one_mul]
      _ = _ := by
          rw [← transpose_mul_of_mem (T.turn_mem k y), Stretch.turned]
          simp only [Matrix.mul_assoc]
  have h1 : ∀ᶠ z : P × M in 𝓝 (s₀, x), ∀ a b, |(T.turn k z.2 * ((G z.1).toFun z.2 *
      ((G s₀).toFun z.2)⁻¹ - 1) * (T.turn k z.2)ᵀ) a b| < δ / (n * n + 1) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    have h2 (a b) : ContinuousAt (fun z : P × M => (G z.1).turned k z.2 a b) (s₀, x) :=
      ((hG k a b).contMDiffAt (x := (s₀, x)) (prod_mem_nhds univ_mem hk)).continuousAt
    have h3 (a b) : ContinuousAt (fun z : P × M => (G s₀).inv.turned k z.2 a b) (s₀, x) :=
      ContinuousAt.comp (g := fun y => (G s₀).inv.turned k y a b)
        (((G s₀).inv.contMDiffOn_turned k a b).contMDiffAt hk).continuousAt continuousAt_snd
    have h4 : ContinuousAt (fun z : P × M => ∑ c, (G z.1).turned k z.2 a c *
        (G s₀).inv.turned k z.2 c b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) (s₀, x) :=
      ContinuousAt.sub (tendsto_finsetSum _ fun c _ => (h2 a c).mul (h3 c b)) continuousAt_const
    have h5 (z : P × M) : (T.turn k z.2 * ((G z.1).toFun z.2 * ((G s₀).toFun z.2)⁻¹ - 1) *
        (T.turn k z.2)ᵀ) a b = ∑ c, (G z.1).turned k z.2 a c * (G s₀).inv.turned k z.2 c b -
          (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
      rw [h0, Matrix.sub_apply, Matrix.mul_apply]
    have h6 := h5 (s₀, x)
    rw [Matrix.mul_nonsing_inv _ ((G s₀).det_pos x).ne'.isUnit, sub_self, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_apply] at h6
    simp only [h5]
    exact h4.abs.eventually_lt_const (lt_of_eq_of_lt (abs_eq_zero.2 h6.symm) hδ')
  filter_upwards [h1] with z hz i j
  exact T.abs_apply_le k z.2 hδ.le (fun a b => (hz a b).le) i j

end MetricFrame

section Curvature

variable {T : MetricFrame I M 4} {G : P → T.Stretch} (F : QuaternionBundle T)

/-- The components of the curvature are bounded by the density of the energy. -/
theorem QuaternionBundle.norm_curvature_le_sqrt [FiniteDimensional ℝ E]
    (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (i j : Fin 4) (x : M) :
    ‖F.curvature A i j x‖ ≤ √(F.energyDensity A x) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : i = j ∨ ∃ m : Fin 3, i = 0 ∧ j = m.succ ∨ i = m.succ ∧ j = 0 ∨
      i = (m + 1).succ ∧ j = (m + 2).succ ∨ i = (m + 2).succ ∧ j = (m + 1).succ := by
    revert i j
    decide
  have h2 (i j : Fin 4) : ‖F.curvature A i j x‖ ^ 2 = ‖F.curvature A j i x‖ ^ 2 := by
    rw [F.curvature_swap A i j, norm_neg]
  have h3 (m : Fin 3) : ‖F.curvature A 0 m.succ x‖ ^ 2 +
      ‖F.curvature A (m + 1).succ (m + 2).succ x‖ ^ 2 ≤ F.energyDensity A x :=
    Finset.single_le_sum (f := fun m : Fin 3 => ‖F.curvature A 0 m.succ x‖ ^ 2 +
      ‖F.curvature A (m + 1).succ (m + 2).succ x‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ m)
  rcases h1 with rfl | ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have h := F.curvature_swap A i i x
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
    rw [h, norm_zero, zero_pow two_ne_zero]
    exact F.energyDensity_nonneg A x
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h3 m)
  · rw [h2]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h3 m)
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h3 m)
  · rw [h2]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (h3 m)

/-- **The curvature of a connection for the metrics of a family.**  Its components along the frames
are close to each other on compact sets, in terms of the curvature. -/
theorem MetricFrame.IsSmoothFamily.eventually_norm_curvature_sub_le [FiniteDimensional ℝ E]
    (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K) (s₀ : P) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ],
      F.forms.IsSmoothAt A x → ∀ i j, ‖(F.stretch (G s)).curvature ((G s).components A) i j x -
        (F.stretch (G s₀)).curvature ((G s₀).components A) i j x‖ ≤
          δ * √((F.stretch (G s₀)).energyDensity ((G s₀).components A) x) := by
  have hδ' : 0 < min 1 (δ / 48) := by positivity
  filter_upwards [hG.eventually_abs_mul_inv_sub_le hK s₀ hδ'] with s hs x hx A hA i j
  set R := (G s).toFun x * ((G s₀).toFun x)⁻¹
  set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b =>
    (F.stretch (G s₀)).curvature ((G s₀).components A) a b x
  have hR : PropertyP.IsNearOne R (min 1 (δ / 48)) := fun i j => hs x hx i j
  have h1 : (F.stretch (G s)).curvature ((G s).components A) i j x = PropertyP.rotated R Φ i j := by
    have h2 : Φ = PropertyP.rotated ((G s₀).toFun x) fun a b => F.curvature A a b x :=
      funext fun a => funext fun b => F.curvature_stretch (G s₀) hA a b
    rw [F.curvature_stretch (G s) hA, h2, PropertyP.rotated_rotated, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((G s₀).det_pos x).ne'.isUnit, mul_one]
  rw [h1]
  refine (hR.norm_rotated_sub_le (min_le_left _ _) Φ i j).trans ?_
  have h3 : ∑ k, ∑ l, ‖Φ k l‖ ≤
      16 * √((F.stretch (G s₀)).energyDensity ((G s₀).components A) x) := by
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      (F.stretch (G s₀)).norm_curvature_le_sqrt ((G s₀).components A) k l x).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc _ ≤ 3 * (δ / 48) * (16 * √((F.stretch (G s₀)).energyDensity ((G s₀).components A) x)) := by
        gcongr
        exact min_le_right _ _
    _ = _ := by ring

end Curvature

end FurtherProofs.InstantonKnot
