/-
The ends of the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.SlabChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder

/-!
# The ends of the product of the line with a closed manifold

The part of the product of the line with a closed three-manifold after a time is a product end.
Exponential functions of the distance from the slice at the time zero are in all spaces `L^p`.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_isProductEnd`: the end.
* `FurtherProofs.PropertyP.IsProductPart.hasFormLimit`,
  `FurtherProofs.PropertyP.IsProductPart.hasExpLimit`: connections which are exponentially close
  to a connection which is constant far out.
* `FurtherProofs.PropertyP.IsProductPart.memLp_exp`: exponential functions.
* `FurtherProofs.PropertyP.IsProductPart.memLp_exp_smul`: functions which decay exponentially.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ σ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The part of a product after a time** is a product end. -/
theorem IsProductPart.exists_isProductEnd [Nonempty N] (h : IsProductPart G f e univ τ R j)
    (b : ℝ) : ∃ j' : OpenPartialHomeomorph (ℝ × N) M,
      IsProductEnd G f e (fun x => τ x - b) R j' ∧ ⇑j' = fun p => j (p.1 + b, p.2) := by
  obtain ⟨j', h', hj'⟩ := ((h.isCylinder.shift (-b)).mono
    (subset_univ (Ioi 0))).exists_isProductPart isOpen_Ioi h.contMDiff_turn h.turn_mem
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at h' hj'
  exact ⟨j', h'.isProductEnd, hj'⟩

/-- The distance from the limit of a connection which is constant far out. -/
theorem IsProductPart.exists_norm_sub_le (h : IsProductPart G f e univ τ R j) {b : ℝ}
    {j' : OpenPartialHomeomorph (ℝ × N) M} (h' : IsProductEnd G f e (fun x => τ x - b) R j')
    (hj' : ⇑j' = fun p => j (p.1 + b, p.2)) {A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Fin 3 → N → ℍ[ℝ]}
    (hγ : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) : ∃ T : ℝ, ∀ x, T ≤ τ x → b < τ x →
      ∀ (A : Fin 4 → M → ℍ[ℝ]) i, ‖A i x - ∑ l : Fin 3, R (j'.symm x).2 l.succ i •
        γ l (j'.symm x).2‖ ≤ ‖toForm (A - A₀) x‖ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hγ
  refine ⟨T, fun x hx hx0 A i => ?_⟩
  obtain ⟨y, hy⟩ := h'.exists_eq (sub_pos.2 hx0)
  have hy' : j'.symm x = (τ x - b, y) := by
    conv_lhs => rw [← hy, j'.left_inv (h'.mem_source (p := (τ x - b, y)) (sub_pos.2 hx0))]
  have h3 := h.apply_eq_of_isConstantAt (hT (τ x) hx) y i
  have h4 : j (τ x, y) = x := by
    rw [hj'] at hy
    simpa using hy
  rw [h4] at h3
  rw [hy', ← h3]
  exact PiLp.norm_apply_le (toForm (A - A₀) x) i

/-- Connections which are exponentially close to a connection which is constant far out. -/
theorem IsProductPart.hasFormLimit (h : IsProductPart G f e univ τ R j) {b : ℝ}
    {j' : OpenPartialHomeomorph (ℝ × N) M} (h' : IsProductEnd G f e (fun x => τ x - b) R j')
    (hj' : ⇑j' = fun p => j (p.1 + b, p.2)) {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Fin 3 → N → ℍ[ℝ]}
    (hγ : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) {m D : ℝ} (hm : 0 < m)
    (hA : ∀ z, ‖toForm (A - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|))) :
    HasFormLimit (fun x => τ x - b) R j' A γ := fun ε hε => by
  have h1 : Tendsto (fun t => D * Real.exp (-(m * |t|))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_abs_atTop_atTop.const_mul_atTop hm))).const_mul D)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  obtain ⟨T', hT'⟩ := h.exists_norm_sub_le h' hj' hγ
  refine ⟨max 0 (max T T' - b), fun x hx i => ?_⟩
  have h2 : max T T' ≤ τ x := by linarith [(le_max_right 0 (max T T' - b)).trans_lt hx]
  exact (hT' x ((le_max_right _ _).trans h2) (sub_pos.1 ((le_max_left _ _).trans_lt hx)) A i).trans
    ((hA x).trans (hT _ ((le_max_left _ _).trans h2)))

/-- The same for the exponential convergence. -/
theorem IsProductPart.hasExpLimit [CompactSpace N] (h : IsProductPart G f e univ τ R j) {b : ℝ}
    {j' : OpenPartialHomeomorph (ℝ × N) M} (h' : IsProductEnd G f e (fun x => τ x - b) R j')
    (hj' : ⇑j' = fun p => j (p.1 + b, p.2)) {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Fin 3 → N → ℍ[ℝ]}
    (hA : ∀ i, Continuous (A i)) (hγ : ∀ i, Continuous (γ i))
    (hγ' : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) {m D : ℝ} (hm : 0 < m)
    (hAA₀ : ∀ z, ‖toForm (A - A₀) z‖ ≤ D * Real.exp (-(m * |τ z|))) :
    HasExpLimit (fun x => τ x - b) R j' A γ := by
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le h' hj' hγ'
  refine h'.hasExpLimit (T := max 1 (max T 0 - b)) (K := D * Real.exp (-(m * b))) hA hγ hm
    fun x hx i => ?_
  have hx0 : 0 < τ x - b := one_pos.trans_le ((le_max_left _ _).trans hx)
  have hx1 : max T 0 ≤ τ x := by linarith [(le_max_right _ _).trans hx]
  refine (hT x ((le_max_left _ _).trans hx1) (sub_pos.1 hx0) A i).trans ((hAA₀ x).trans_eq ?_)
  rw [abs_of_nonneg ((le_max_right _ _).trans hx1), mul_assoc, ← Real.exp_add]
  ring_nf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]

/-- **Exponential functions** of the distance from the slice at the time zero. -/
theorem IsProductPart.memLp_exp (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    MemLp (fun x => Real.exp (-r * |τ x|)) p (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hτ := h.contMDiff_time.continuous
  have h1 : (frameVolume e).map τ ≤ (frameVolume f univ).toNNReal • volume := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply hτ.measurable hS, h.frameVolume_preimage hf he hτ.measurable hS
      (subset_univ _), Measure.smul_apply, ENNReal.smul_def,
      ENNReal.coe_toNNReal (measure_ne_top _ _), smul_eq_mul, mul_comm]
  obtain ⟨C, hC⟩ := exists_eLpNorm_exp_le hτ.measurable h1 hr hp0 hp
  have hc : Continuous fun x => Real.exp (-r * |τ x|) := by fun_prop
  exact ⟨hc.aestronglyMeasurable, by simpa using (hC 0).trans_lt ENNReal.coe_lt_top⟩

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The time of both ends. -/
theorem IsTimeUnion.le_abs_add_one (h : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (x : M) : σ x ≤ |τ x| + 1 := by
  by_contra! h1
  rcases h.pos_or_pos x (by linarith [abs_nonneg (τ x)]) with h2 | h2
  · linarith [h.left x h2, le_abs_self (τ x)]
  · linarith [h.right x h2, neg_le_abs (τ x)]

/-- **Functions which decay exponentially** are in `L^p` with a weight which grows more slowly. -/
theorem IsProductPart.memLp_exp_smul (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ) (hσ : Continuous σ) {m δ : ℝ}
    (hδ : 0 ≤ δ) (hδm : δ < m) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : M → V}
    (hw : AEStronglyMeasurable w (frameVolume e)) {D : ℝ}
    (hD : ∀ x, ‖w x‖ ≤ D * Real.exp (-(m * |τ x|))) :
    MemLp (fun x => Real.exp (δ * σ x) • w x) p (frameVolume e) := by
  have hc : Continuous fun x => Real.exp (δ * σ x) := by fun_prop
  refine ((h.memLp_exp hf he (sub_pos.2 hδm) hp0 hp).const_mul (|D| * Real.exp δ)).of_le
    (hc.aestronglyMeasurable.smul hw) (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left ((hD x).trans (mul_le_mul_of_nonneg_right (le_abs_self D)
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg D)
  linarith [mul_le_mul_of_nonneg_left (hσt.le_abs_add_one x) hδ]

end FurtherProofs.PropertyP
