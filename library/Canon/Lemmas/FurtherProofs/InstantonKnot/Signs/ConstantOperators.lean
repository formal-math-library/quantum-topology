/-
Operators over a cylinder whose terms do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved

/-!
# Constant operators over a cylinder

If the terms of an operator over a cylinder do not depend on the time, its kernel and the orthogonal
complement of its range are mapped to themselves when the cylinder is moved in time.  Square
integrable functions which are moved far away are orthogonal to all others in the limit, and so a
subspace of this kind is zero if its dimension is finite.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.tendsto_inner_moveLp`
* `FurtherProofs.InstantonKnot.MetricBundle.isInvertible_lineOperator_const`: constant Fredholm
  operators are invertible.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- A subspace of finite dimension is zero if isometries map it to itself and move its elements
weakly to zero. -/
private theorem eq_bot_of_tendsto_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Submodule ℝ X} [FiniteDimensional ℝ K] {U : ℝ → X ≃ₗᵢ[ℝ] X}
    (hU : ∀ c, ∀ x ∈ K, U c x ∈ K) (h : ∀ x y, Tendsto (fun c => ⟪U c x, y⟫) atTop (𝓝 0)) :
    K = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  let b := stdOrthonormalBasis ℝ K
  have h1 (c : ℝ) : ∑ i, ⟪U c x, (b i : X)⟫ ^ 2 = ‖x‖ ^ 2 := by
    have h2 := b.sum_sq_norm_inner_left ⟨U c x, hU c x hx⟩
    simpa using h2
  have h2 : Tendsto (fun c => ∑ i, ⟪U c x, (b i : X)⟫ ^ 2) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum (Finset.univ) fun i _ => (h x (b i : X)).pow 2
    simpa using h3
  simp only [h1] at h2
  simpa using tendsto_nhds_unique tendsto_const_nhds h2

/-- A Fredholm operator is invertible if it commutes with isometries which move all elements weakly
to zero. -/
private theorem isInvertible_of_tendsto_inner {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {D : X →L[ℝ] Y}
    (hD : D.IsFredholm) {j : X →L[ℝ] Z} (hj : Function.Injective j) {U : ℝ → X → X}
    {V : ℝ → Y ≃ₗᵢ[ℝ] Y} {V' : ℝ → Z ≃ₗᵢ[ℝ] Z} (hU : ∀ c, Function.Surjective (U c))
    (h : ∀ c x, D (U c x) = V c (D x)) (h' : ∀ c x, j (U c x) = V' c (j x))
    (hV : ∀ x y, Tendsto (fun c => ⟪V c x, y⟫) atTop (𝓝 0))
    (hV' : ∀ x y, Tendsto (fun c => ⟪V' c x, y⟫) atTop (𝓝 0)) : D.IsInvertible := by
  have h1 : D.ker = ⊥ := by
    have := hD.finite_ker
    have h2 : D.ker.map (j : X →ₗ[ℝ] Z) = ⊥ := by
      refine eq_bot_of_tendsto_inner (U := V') (fun c x hx => ?_) hV'
      obtain ⟨x, hx, rfl⟩ := hx
      refine ⟨U c x, ?_, h' c x⟩
      show D (U c x) = 0
      rw [h, show D x = 0 from hx, map_zero]
    refine (Submodule.eq_bot_iff _).2 fun x hx => hj ?_
    exact ((Submodule.eq_bot_iff _).1 h2 _ ⟨x, hx, rfl⟩).trans (map_zero _).symm
  have h2 : D.range = ⊤ := by
    have := hD.isClosed_range.completeSpace_coe
    have h3 : FiniteDimensional ℝ D.rangeᗮ :=
      .of_fg (hD.finite_coker.fg_of_isCompl D.range.isCompl_orthogonal)
    refine Submodule.orthogonal_eq_bot_iff.1 (eq_bot_of_tendsto_inner (U := V)
      (fun c x hx => (Submodule.mem_orthogonal _ _).2 ?_) hV)
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := hU c y
    show ⟪D (U c y), _⟫ = 0
    rw [h, LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨y, rfl⟩
  exact ⟨.ofBijective D h1 h2, ContinuousLinearEquiv.coe_ofBijective D h1 h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Functions which are moved far away** are orthogonal in the limit. -/
theorem MetricFrame.End.tendsto_inner_moveLp (f g : Lp W 2 Ψ.frame.cylinder.volume) :
    Tendsto (fun c => ⟪Ψ.moveLp W c f, g⟫) atTop (𝓝 0) := by
  have hs : Measurable fun p : ℝ × Ψ.Slice => p.1 := measurable_fst
  have hs' : Measurable fun p : ℝ × Ψ.Slice => -p.1 := measurable_fst.neg
  have h2 : Tendsto (fun c : ℝ => c / 2) atTop atTop := Tendsto.atTop_div_const two_pos tendsto_id
  have h3 := (tendsto_tailLp hs f).comp h2
  have h4 := (tendsto_tailLp hs' g).comp h2
  have h5 := (h4.mul ((tendsto_const_nhds (x := ‖f‖)).add h3)).add (h3.mul_const ‖g‖)
  rw [zero_mul, zero_mul, zero_add] at h5
  refine squeeze_zero_norm (fun c => ?_) h5
  have h6 : ∀ᵐ p ∂Ψ.frame.cylinder.volume, -p.1 < c / 2 →
      Ψ.moveLp W c (f - tailLp hs (c / 2) f) p = 0 := by
    have h := Ψ.frame.isIdentification_translate c
    filter_upwards [h.coeFn_lpEquiv rfl rfl (f - tailLp hs (c / 2) f),
      h.ae_comp (Lp.coeFn_sub f (tailLp hs (c / 2) f)), h.ae_comp (coeFn_tailLp hs (c / 2) f)]
      with p h1 h2 h3 hp
    refine h1.trans ((h2 (mem_univ p)).trans ?_)
    rw [Pi.sub_apply, h3 (mem_univ p), indicator_of_mem, sub_self]
    show c / 2 ≤ p.1 + c
    linarith
  have h7 := abs_inner_le_tailLp hs' (c / 2) g h6
  rw [LinearIsometryEquiv.norm_map] at h7
  have h8 := abs_real_inner_le_norm (Ψ.moveLp W c (tailLp hs (c / 2) f)) g
  rw [LinearIsometryEquiv.norm_map] at h8
  have h9 : ⟪Ψ.moveLp W c f, g⟫ = ⟪g, Ψ.moveLp W c (f - tailLp hs (c / 2) f)⟫ +
      ⟪Ψ.moveLp W c (tailLp hs (c / 2) f), g⟫ := by
    rw [real_inner_comm g (Ψ.moveLp W c (tailLp hs (c / 2) f)), ← inner_add_right, ← map_add,
      sub_add_cancel, real_inner_comm]
  rw [h9]
  exact (abs_add_le _ _).trans (add_le_add (h7.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (norm_nonneg _))) h8)

variable {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

open MetricFrame.End (moveLp moveJets)

/-- **Constant operators are invertible** if they are Fredholm operators. -/
theorem MetricBundle.isInvertible_lineOperator_const [FiniteDimensional ℝ W]
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : (F.lineOperator F' γ L L' (.const ℝ β)).IsFredholm) :
    (F.lineOperator F' γ L L' (.const ℝ β)).IsInvertible := by
  have h1 (c : ℝ) (G : F'.jets) : F.lineOperator F' γ L L' (.const ℝ β) (moveJets hF' c G) =
      Ψ.moveLp W c (F.lineOperator F' γ L L' (.const ℝ β) G) :=
    MetricBundle.lineOperator_moveJets hF' c (.const ℝ β) G
  have h2 (c : ℝ) (G : F'.jets) : F'.jetValue (moveJets hF' c G) = Ψ.moveLp V' c (F'.jetValue G) :=
    (hF' c).jetValue_jetEquiv rfl rfl G
  exact isInvertible_of_tendsto_inner h F'.injective_jetValue
    (U := fun c => moveJets hF' c) (V := fun c => Ψ.moveLp W c) (V' := fun c => Ψ.moveLp V' c)
    (fun c => (moveJets hF' c).surjective) h1 h2 MetricFrame.End.tendsto_inner_moveLp
      MetricFrame.End.tendsto_inner_moveLp

end FurtherProofs.InstantonKnot
