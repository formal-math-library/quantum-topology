/-
Charts at the crossings of two transverse systems of curves.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Darts
import Canon.Lemmas.Skein.Cut.CupNormChart

/-!
# Charts at the crossings

At every crossing of two transverse systems of curves there is an embedding of the oriented plane
in which the four darts are the four half axes, in their order, at one common scale.  The squares
of radius `4` meet the two systems in the axes only, and those of different crossings are disjoint.

## Main results

* `FurtherProofs.ClosedPositivity.axis`: the unit vectors of the half axes.
* `FurtherProofs.ClosedPositivity.CornerCharts`: the charts.
* `FurtherProofs.ClosedPositivity.CrossingMap.exists_cornerCharts`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Surface Goldman Filter Function

noncomputable section

namespace FurtherProofs.ClosedPositivity

/-- The unit vectors of the half axes of the plane, counterclockwise. -/
def axis : ZMod 4 → EuclideanSpace ℝ (Fin 2) :=
  (![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]] : Fin 4 → EuclideanSpace ℝ (Fin 2))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}
  {C : Type*} {o : Manifold.Orientation (𝓡∂ 2) F}

/-- A crossing chart of a diagram, shrunk towards the crossing. -/
theorem _root_.Goldman.IsCrossingChart.shrink {k : ℕ} {γ : Fin k → ℝ → F} {i₁ i₂ : Fin k}
    {t₁ t₂ σ a l : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}
    (h : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (hl : 0 < l) (hl1 : l ≤ 1) :
    IsCrossingChart o γ i₁ t₁ i₂ t₂ σ (l * a) fun q => Γ (l • q) := by
  have ha := h.pos
  have hla : l * a ≤ a := by nlinarith
  have hsmall : ∀ {r : ℝ}, |r| ≤ 4 → |l * r| ≤ 4 := fun {r} hr => by
    rw [abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg r]
  refine {
    contMDiff := h.contMDiff.comp (contDiff_const_smul l).contMDiff
    injective := h.injective.comp (smul_right_injective _ hl.ne')
    preserves := fun q => (h.preserves _).comp (Skein.preserves_smul_plane hl q)
      (h.contMDiff.mdifferentiable (by simp) _)
      ((contDiff_const_smul l).contMDiff.mdifferentiable (n := ∞) (by simp) _)
    pos := mul_pos hl ha
    small := by linarith [h.small]
    abs_sign := h.abs_sign
    axis_fst := fun u hu => ?_
    axis_snd := fun u hu => ?_
    box := fun j s q hq heq => ?_
    windows := fun d d' hd hd' => h.windows d d' (by linarith) (by linarith)
    only_fst := fun d j s hd => h.only_fst d j s (by linarith)
    only_snd := fun d j s hd => h.only_snd d j s (by linarith) }
  · rw [show t₁ + l * a * u = t₁ + a * (l * u) by ring, h.axis_fst _ (hsmall hu)]
    congr 1
    ext k; fin_cases k <;> simp
  · rw [show t₂ + σ * (l * a) * u = t₂ + σ * a * (l * u) by ring, h.axis_snd _ (hsmall hu)]
    congr 1
    ext k; fin_cases k <;> simp
  · have h1 := h.box j s (l • q) (fun k => hsmall (hq k)) heq
    rw [show t₁ + l * a * q 0 = t₁ + a * (l * q 0) by ring,
      show t₂ + σ * (l * a) * q 1 = t₂ + σ * a * (l * q 1) by ring]
    exact h1.imp (And.imp_left fun h2 => (mul_eq_zero.1 h2).resolve_left hl.ne')
      (And.imp_left fun h2 => (mul_eq_zero.1 h2).resolve_left hl.ne')

/-- Embeddings of the plane at the crossings of two systems of curves. -/
structure CornerCharts (M : CrossingMap o x y C) where
  /-- The scale. -/
  scale : ℝ
  /-- The chart at a crossing. -/
  chart : C → EuclideanSpace ℝ (Fin 2) → F
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The scale is small against the edges. -/
  scale_le : ∀ d, 8 * scale ≤ M.len d
  /-- The charts show the crossings: `x` is the first axis and `y` the second one. -/
  isCrossingChart : ∀ c, IsCrossingChart o (Fin.append x y) (Fin.castAdd n (M.upper c).1)
    (M.upper c).2 (Fin.natAdd m (M.lower c).1) (M.lower c).2 (M.sign o c) scale (chart c)
  /-- The squares of different crossings are disjoint. -/
  eq_of_eq : ∀ c c' q q', (∀ k, |q k| ≤ 4) → (∀ k, |q' k| ≤ 4) → chart c q = chart c' q' → c = c'

namespace CornerCharts

variable {M : CrossingMap o x y C} (K : CornerCharts M) (c : C)

/-- The charts are smooth. -/
theorem contMDiff : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (K.chart c) :=
  (K.isCrossingChart c).contMDiff

/-- The charts are injective. -/
theorem injective : Injective (K.chart c) :=
  (K.isCrossingChart c).injective

/-- The darts are the half axes. -/
theorem chart_axis (k : ZMod 4) (u : ℝ) (h0 : 0 ≤ u) (h4 : u ≤ 4) :
    K.chart c (u • axis k) = M.ray o (c, k) (K.scale * u) := by
  have hu : |u| ≤ 4 := by rwa [abs_of_nonneg h0]
  have hun : |-u| ≤ 4 := by rwa [abs_neg]
  have hsm : ∀ v w : ℝ, u • (!₂[v, w] : EuclideanSpace ℝ (Fin 2)) = !₂[u * v, u * w] :=
    fun v w => by ext k; fin_cases k <;> simp
  have h1 := (K.isCrossingChart c).axis_fst
  have h2 := (K.isCrossingChart c).axis_snd
  rw [Fin.append_left] at h1
  rw [Fin.append_right] at h2
  rcases dart_cases k with rfl | rfl | rfl | rfl
  · show K.chart c (u • !₂[1, 0]) = x _ _
    rw [hsm, mul_one, mul_zero, ← h1 _ hu]
  · show K.chart c (u • !₂[0, 1]) = y _ _
    rw [hsm, mul_one, mul_zero, ← h2 _ hu]
    exact congrArg _ (by ring)
  · show K.chart c (u • !₂[-1, 0]) = x _ _
    rw [hsm, mul_neg_one, mul_zero, ← h1 _ hun]
    exact congrArg _ (by ring)
  · show K.chart c (u • !₂[0, -1]) = y _ _
    rw [hsm, mul_neg_one, mul_zero, ← h2 _ hun]
    exact congrArg _ (by ring)

/-- The squares meet the curves in the axes only. -/
theorem axis_of_eq (q : EuclideanSpace ℝ (Fin 2)) (i : Fin (m + n)) (s : ℝ) (hq : ∀ k, |q k| ≤ 4)
    (heq : Fin.append x y i s = K.chart c q) : q 0 = 0 ∨ q 1 = 0 :=
  ((K.isCrossingChart c).box i s q hq heq).symm.imp And.left And.left

end CornerCharts

/-- **Charts at the crossings** exist. -/
theorem CrossingMap.exists_cornerCharts [Finite C] [T2Space F] (M : CrossingMap o x y C)
    (h : IsTransversePair x y) : Nonempty (CornerCharts M) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hmeet : ∀ c, Fin.append x y (Fin.castAdd n (M.upper c).1) (M.upper c).2 =
      Fin.append x y (Fin.natAdd m (M.lower c).1) (M.lower c).2 := fun c => by
    rw [Fin.append_left, Fin.append_right, M.meet]
  have hne : ∀ c, ¬ SameParam (Fin.castAdd n (M.upper c).1) (M.upper c).2
      (Fin.natAdd m (M.lower c).1) (M.lower c).2 := fun c hs => by
    have := congrArg Fin.val hs.1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  -- a common scale
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ c, ∃ Γ, Goldman.IsCrossingChart o (Fin.append x y)
      (Fin.castAdd n (M.upper c).1) (M.upper c).2 (Fin.natAdd m (M.lower c).1) (M.lower c).2
      (M.sign o c) a Γ := eventually_all.2 fun c => by
    obtain ⟨a₀, ha₀, hΓ⟩ := h.isDiagram.exists_crossingChart o hdim (hmeet c) (hne c)
    filter_upwards [Ioc_mem_nhdsGT ha₀] with a ha
    obtain ⟨Γ, hΓ⟩ := hΓ a ha.1 ha.2
    refine ⟨Γ, ?_⟩
    rw [Fin.append_left, Fin.append_right] at hΓ
    exact hΓ
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ d, 8 * a ≤ M.len d := eventually_all.2 fun d => by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < M.len d / 8 by linarith [M.len_pos d])] with a ha
    linarith [ha.2]
  obtain ⟨a, hΓ, ha8, ha⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  choose Γ hΓ using hΓ
  have ha : 0 < a := ha
  have hzero : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext k; fin_cases k <;> simp
  have hΓ0 : ∀ c, Γ c 0 = M.point c := fun c => by
    have h3 := (hΓ c).axis_fst 0 (by norm_num)
    rw [mul_zero, add_zero, hzero, Fin.append_left] at h3
    exact h3.symm
  -- smaller squares are disjoint
  obtain ⟨U, hU, hUd⟩ := (finite_range M.point).t2_separation
  have h3 : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ c, ∀ q : EuclideanSpace ℝ (Fin 2), (∀ k, |q k| ≤ 4) →
      Γ c (l • q) ∈ U (M.point c) := eventually_all.2 fun c => by
    have h4 : Γ c ⁻¹' U (M.point c) ∈ 𝓝 0 :=
      (hΓ c).contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((hU _).2.mem_nhds (by rw [hΓ0]; exact (hU _).1))
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 h4
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / 8 by linarith)] with l hl q hq
    refine hball ?_
    have h5 : ‖q‖ ≤ 8 := by
      have h6 : q = q 0 • EuclideanSpace.single 0 1 + q 1 • EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hq 0, hq 1]
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
    nlinarith [hl.1, hl.2]
  obtain ⟨l, hl, hl1⟩ := (h3.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨{
    scale := l * a
    chart := fun c q => Γ c (l • q)
    scale_pos := mul_pos hl1.1 ha
    scale_le := fun d => by nlinarith [ha8 d, hl1.2]
    isCrossingChart := fun c => (hΓ c).shrink hl1.1 hl1.2
    eq_of_eq := fun c c' q q' hq hq' heq => ?_ }⟩
  by_contra hcc
  have h4 := hUd (mem_range_self c) (mem_range_self c') fun h5 => hcc (M.injective h5)
  exact disjoint_left.1 h4 (hl c q hq) (heq ▸ hl c' q' hq')

end FurtherProofs.ClosedPositivity
