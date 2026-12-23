/-
Indices over two orbifolds which are changed in a common part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.CutDirac
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.InnerPart
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CutField
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ThreePieces

/-!
# The change of the index is local

The bundles over two orbifolds with cylindrical ends are changed in a compact set which is a part of
both of them, in the same way.  Then the parts of their numbers which do not depend on the limits
change by the same amount: the old and the new bundles consist of the same inner and outer pieces.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.innerPart_sub_innerPart`: the theorem.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open FurtherProofs.InstantonKnot (Exchange imaginarySymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {j : OpenPartialHomeomorph M L}

section Pieces

variable {n : ℕ} {T T' : MetricFrame I M n} {S S' : MetricFrame I₁ L n} {α β γ δ : ℝ}
  {θ χ ψ : M → ℝ} {θ₁ χ₁ ψ₁ : L → ℝ}

/-- Functions which correspond to each other and are one near a compact set. -/
private theorem exists_bumps [I.Boundaryless] [I₁.Boundaryless] [T2Space M] [T2Space L] {D : Set M}
    (h : T.IsIdentification S j) (hD : IsCompact D) (hDj : D ⊆ j.source) :
    ∃ δ θ θ₁, T.IsSharedCutoff S j δ θ θ₁ ∧ HasCompactSupport θ ∧ HasCompactSupport θ₁ ∧
      (∀ᶠ x in 𝓝ˢ D, θ x = 1) ∧ ∀ᶠ y in 𝓝ˢ (j '' D), θ₁ y = 1 := by
  have := locallyCompactSpace_quotient I M
  obtain ⟨C, hC, hDC, hCj⟩ := exists_compact_between hD j.open_source hDj
  obtain ⟨θ, hθ, hθ1, hθ0, h01⟩ := exists_isSmoothFunction_one_nhds I hD.isClosed hDC
  have hc : HasCompactSupport θ := .intro hC hθ0
  obtain ⟨δ, θ₁, e⟩ := h.exists_isSharedCutoff hθ hc
    ((closure_minimal (Function.support_subset_iff'.2 hθ0) hC.isClosed).trans hCj)
    fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  refine ⟨δ, θ, θ₁, e, hc, .intro (hC.image_of_continuousOn (j.continuousOn.mono hCj))
    fun y hy => ?_, hθ1, eventually_nhdsSet_iff_forall.2 ?_⟩
  · by_cases hy' : y ∈ j.target
    · rw [← j.right_inv hy', e.apply_eq _ (j.map_target hy')]
      exact hθ0 _ fun hyC => hy ⟨_, hyC, j.right_inv hy'⟩
    · exact e.symm.eq_zero hy'
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := j.map_source (hDj hx)
    have h2 : ∀ᶠ z in 𝓝 (j.symm (j x)), θ z = 1 := by
      rw [j.left_inv (hDj hx)]
      exact hθ1.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [j.open_target.mem_nhds hx', (j.symm.continuousAt hx').eventually h2]
      with z hz h3
    rw [← j.right_inv hz, e.apply_eq _ (j.map_target hz), h3]

/-- The cosine of a function which is one near `K` and has compact support. -/
private theorem exists_isSharedCutoff_cos [I.Boundaryless] {K : Set M} (hK : IsClosed K)
    (h : T.IsIdentification T' (.ofSet Kᶜ hK.isOpen_compl)) (hθ : IsSmoothFunction I θ)
    (hc : HasCompactSupport θ) (h1 : ∀ᶠ x in 𝓝ˢ K, θ x = 1) :
    ∃ δ, T.IsSharedCutoff T' (.ofSet Kᶜ hK.isOpen_compl) δ
      (fun x => Real.cos (Real.pi / 2 * θ x)) fun x => Real.cos (Real.pi / 2 * θ x) := by
  obtain ⟨C, hC⟩ := (MetricBundle.isBoundedCutoff_of_hasCompactSupport T' hθ hc).exists_bound
  have hp : ContDiff ℝ ∞ fun t : ℝ => Real.cos (Real.pi / 2 * t) := by fun_prop
  have ht : tsupport (fun x => Real.cos (Real.pi / 2 * θ x)) ⊆ Kᶜ := fun x hx hxK => by
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hxK)] with z hz
    simp [hz]
  refine ⟨√n * (Real.pi / 2 * |C|), h, hp.comp_contMDiff hθ, hp.comp_contMDiff hθ, ht, ht,
    fun _ _ => rfl, fun _ => Real.abs_cos_le_one _, by positivity, fun y => ?_⟩
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  refine (Finset.sum_le_card_nsmul _ _ ((Real.pi / 2 * |C|) ^ 2) fun i _ => ?_).trans_eq (by simp)
  rw [T'.frameDeriv_fun_comp hθ (hp.differentiable (by simp) _), sq_le_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2 * |C|)]
  refine mul_le_mul ?_ (((hC y).2 i).trans (le_abs_self C)) (abs_nonneg _) (by positivity)
  rw [deriv_comp_mul_left, Real.deriv_cos, smul_eq_mul, abs_mul, abs_neg,
    abs_of_pos Real.pi_div_two_pos]
  exact mul_le_of_le_one_right Real.pi_div_two_pos.le (Real.abs_sin_le_one _)

omit [OrbifoldSpace I M] in
private theorem hasCompactSupport_sin (hc : HasCompactSupport θ) :
    HasCompactSupport fun x => Real.sin (Real.pi / 2 * θ x) :=
  hc.comp_left (g := fun t => Real.sin (Real.pi / 2 * t)) (by simp)

/-- The sine of a function with compact support which lives on both orbifolds. -/
private theorem exists_isSharedCutoff_sin [I₁.Boundaryless] [T2Space L]
    (h : T.IsSharedCutoff S j δ θ θ₁) (h' : T'.IsIdentification S' j) (hc : HasCompactSupport θ) :
    ∃ δ, T'.IsSharedCutoff S' j δ (fun x => Real.sin (Real.pi / 2 * θ x))
      fun y => Real.sin (Real.pi / 2 * θ₁ y) := by
  have hp : ContDiff ℝ ∞ fun t : ℝ => Real.sin (Real.pi / 2 * t) := by fun_prop
  obtain ⟨δ, ψ, hψ⟩ := h'.exists_isSharedCutoff (χ := fun x => Real.sin (Real.pi / 2 * θ x))
    (hp.comp_contMDiff h.contMDiff)
    (hasCompactSupport_sin hc)
    ((closure_mono fun x (hx : _ ≠ _) (h0 : θ x = 0) => hx (by simp [h0])).trans
      h.tsupport_subset)
    fun x => Real.abs_sin_le_one _
  refine ⟨δ, (congrArg (T'.IsSharedCutoff S' j δ _) (funext fun y => ?_)).mp hψ⟩
  by_cases hy : y ∈ j.target
  · rw [← j.right_inv hy, hψ.apply_eq _ (j.map_target hy), h.apply_eq _ (j.map_target hy)]
  · rw [hψ.symm.eq_zero hy, h.symm.eq_zero hy, mul_zero, Real.sin_zero]

/-- The products of two cut-offs on one orbifold. -/
private theorem mul_eq (c : T.IsSharedCutoff S j γ ψ ψ₁) (hj : ∀ x ∈ j.source, χ₁ (j x) = χ x)
    (x : M) : χ x * ψ x = ψ x * χ₁ (j x) := by
  by_cases hx : x ∈ j.source
  · rw [hj x hx, mul_comm]
  · rw [c.eq_zero hx, mul_zero, zero_mul]

/-- The products of two cut-offs on the other orbifold. -/
private theorem mul_eq_symm (c : T.IsSharedCutoff S j γ ψ ψ₁)
    (hj : ∀ x ∈ j.source, χ₁ (j x) = χ x) (y : L) : ψ₁ y * χ (j.symm y) = χ₁ y * ψ₁ y :=
  (mul_eq c.symm (fun y hy => by rw [← hj _ (j.map_target hy), j.right_inv hy]) y).symm

variable [I.Boundaryless] [I₁.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] {O : Set M}
  {hO : IsOpen O} {O₁ : Set L} {hO₁ : IsOpen O₁} {V W : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {G : MetricBundle S V} {G' : MetricBundle S' V}
  {σ : Fin n → V →L[ℝ] W} {f f' : M → V →L[ℝ] W} {g : L → V →L[ℝ] W}

section Exchange

variable (a : T.IsSharedCutoff T' (.ofSet O hO) α χ χ)
  (b : S'.IsSharedCutoff S (.ofSet O₁ hO₁) β χ₁ χ₁) (c : T.IsSharedCutoff S j γ ψ ψ₁)
  (d : T'.IsSharedCutoff S' j δ ψ ψ₁) (h : ∀ x, χ x ^ 2 + ψ x ^ 2 = 1)
  (h₁ : ∀ y, χ₁ y ^ 2 + ψ₁ y ^ 2 = 1) (hj : ∀ x ∈ j.source, χ₁ (j x) = χ x)

variable (W) in
/-- The pieces of square integrable functions. -/
private def lpExchange : Exchange ℝ (Lp W 2 T'.volume) (Lp W 2 S.volume) (Lp W 2 T.volume)
    (Lp W 2 S'.volume) where
  outer₁₃ := a.cutLp W
  outer₃₁ := a.symm.cutLp W
  outer₂₄ := b.cutLp W
  outer₄₂ := b.symm.cutLp W
  inner₁₄ := d.symm.cutLp W
  inner₄₁ := d.cutLp W
  inner₂₃ := c.cutLp W
  inner₃₂ := c.symm.cutLp W
  add₁ := a.cutLp_symm_cutLp_add d.symm h
  add₂ := b.cutLp_symm_cutLp_add c h₁
  add₃ := a.symm.cutLp_symm_cutLp_add c.symm h
  add₄ := b.symm.cutLp_symm_cutLp_add d h₁
  comm₁₂ := a.cutLp_cutLp_congr c.symm d.symm b.symm (mul_eq_symm c hj) fun _ _ => rfl
  comm₂₁ := c.cutLp_cutLp_congr a.symm b d (mul_eq c hj) fun _ _ => rfl
  comm₃₄ := a.symm.cutLp_cutLp_congr d.symm c.symm b (mul_eq_symm c hj) fun _ _ => rfl
  comm₄₃ := d.cutLp_cutLp_congr a b.symm c (mul_eq c hj) fun _ _ => rfl

/-- The pieces of sections of class `L²_1`. -/
private def jetExchange [T2Space M] [T2Space L] (hF : F.IsIdentification F' (.ofSet O hO))
    (hG : G'.IsIdentification G (.ofSet O₁ hO₁)) (hFG : F.IsIdentification G j)
    (hFG' : F'.IsIdentification G' j) : Exchange ℝ F'.jets G.jets F.jets G'.jets where
  outer₁₃ := a.cutJets hF
  outer₃₁ := a.symm.cutJets hF.symm
  outer₂₄ := b.cutJets hG
  outer₄₂ := b.symm.cutJets hG.symm
  inner₁₄ := d.symm.cutJets hFG'.symm
  inner₄₁ := d.cutJets hFG'
  inner₂₃ := c.cutJets hFG
  inner₃₂ := c.symm.cutJets hFG.symm
  add₁ := a.cutJets_symm_cutJets_add hF d.symm hFG'.symm h
  add₂ := b.cutJets_symm_cutJets_add hG c hFG h₁
  add₃ := a.symm.cutJets_symm_cutJets_add hF.symm c.symm hFG.symm h
  add₄ := b.symm.cutJets_symm_cutJets_add hG.symm d hFG' h₁
  comm₁₂ := a.cutJets_cutJets_congr c.symm d.symm b.symm _ _ _ _ (mul_eq_symm c hj) fun _ _ => rfl
  comm₂₁ := c.cutJets_cutJets_congr a.symm b d _ _ _ _ (mul_eq c hj) fun _ _ => rfl
  comm₃₄ := a.symm.cutJets_cutJets_congr d.symm c.symm b _ _ _ _ (mul_eq_symm c hj) fun _ _ => rfl
  comm₄₃ := d.cutJets_cutJets_congr a b.symm c _ _ _ _ (mul_eq c hj) fun _ _ => rfl

end Exchange

/-- Functions which vanish where a cut-off lives are cut off to zero. -/
private theorem cutLp_eq_zero (c : T.IsSharedCutoff S j γ ψ ψ₁) {f : Lp W 2 S.volume}
    (hf : ∀ᵐ y ∂S.volume, y ∈ tsupport ψ₁ → f y = 0) : c.cutLp W f = 0 := by
  refine Lp.ext ?_
  filter_upwards [c.coeFn_cutLp f, c.toIsIdentification.ae_comp hf, Lp.coeFn_zero W 2 T.volume]
    with x h1 h2 h3
  rw [h1, h3, Pi.zero_apply]
  by_cases hx : ψ x = 0
  · rw [hx, zero_smul]
  · have hxj : x ∈ j.source := by_contra fun h => hx (c.eq_zero h)
    rw [h2 hxj (subset_tsupport _ (by rwa [Function.mem_support, c.apply_eq x hxj])), smul_zero]

variable [T2Space M]

/-- Operators commute with a cut-off with compact support up to compact operators. -/
private theorem isCompactOperator_inner [T2Space L] (c : T.IsSharedCutoff S j γ ψ ψ₁)
    (hc : HasCompactSupport ψ₁) (hFG : F.IsIdentification G j) (hf : MemLp f ∞ T.volume)
    (hg : MemLp g ∞ S.volume) :
    IsCompactOperator (F.diracOperator σ (fieldMulL T.volume f hf) ∘L c.cutJets hFG -
      c.cutLp W ∘L G.diracOperator σ (fieldMulL S.volume g hg)) := by
  refine c.isCompactOperator_diracOperator_sub hFG hc
    (fun y hy i => S.frameDeriv_eq_zero_of_notMem_tsupport i hy) hc fun J w hJ hw => ?_
  have h0 : ∀ᵐ y ∂S.volume, y ∈ tsupport ψ₁ → G.jetValue J y = 0 := by
    filter_upwards [hJ.fst_ae_eq] with y h1 hy using h1.trans (hw y hy)
  rw [cutLp_eq_zero c h0, map_zero, cutLp_eq_zero c]
  filter_upwards [coeFn_fieldMulL hg (G.jetValue J), h0] with y h1 h2 hy
  rw [h1, h2 hy, map_zero]

/-- Operators with the same terms of order zero commute with a cut-off which is constant far out up
to compact operators. -/
private theorem isCompactOperator_outer (a : T.IsSharedCutoff T' (.ofSet O hO) α
      (fun x => Real.cos (Real.pi / 2 * θ x)) fun x => Real.cos (Real.pi / 2 * θ x))
    (hc : HasCompactSupport θ) (hF : F.IsIdentification F' (.ofSet O hO))
    (hf : MemLp f ∞ T.volume) (hf' : MemLp f' ∞ T'.volume) (h : ∀ x, f x = f' x) :
    IsCompactOperator (F.diracOperator σ (fieldMulL T.volume f hf) ∘L a.cutJets hF -
      a.cutLp W ∘L F'.diracOperator σ (fieldMulL T'.volume f' hf')) := by
  refine a.isCompactOperator_diracOperator_sub hF hc (fun x hx i => ?_) isCompact_empty
    fun _ _ _ _ => (a.cutLp_fieldMulL hf' hf (fun x _ _ => h x) _).symm
  refine (T'.frameDeriv_congr i (g := fun _ => 1) ?_).trans (T'.frameDeriv_fun_const i 1 x)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
  simp [hy]

end Pieces

namespace QuaternionBundle

variable [I.Boundaryless] [I₁.Boundaryless] {T T' : MetricFrame I M 4} {S S' : MetricFrame I₁ L 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {G : QuaternionBundle S}
  {G' : QuaternionBundle S'} {D : Set M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {δ : ℝ}

/-- The charge densities of the reference connections correspond to each other. -/
private theorem chargeDensity_zero_comp (h : F.toMetricBundle.IsIdentification G.toMetricBundle j)
    {x : M} (hx : x ∈ j.source) : F.chargeDensity 0 x = G.chargeDensity 0 (j x) :=
  chargeDensity_comp (A := 0) h hx (isConnection_zero.1.isDiffAt _)

/-- The fields which belong to the weights on the ends are the same. -/
private theorem symbolAt_eq {C : Set M} (h : F'.IsRelative F C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (δ : ℝ) (x : M) :
    T'.symbolAt imaginarySymbol (fun x => δ * signedTime (h.ends W hW).time
      (fun k => ((h.ends W hW).toEnd k).toEnd) x) x =
    T.symbolAt imaginarySymbol (fun x => δ * signedTime W.time
      (fun k => (W.toEnd k).toEnd) x) x :=
  Finset.sum_congr rfl fun i _ => congrArg (· • imaginarySymbol i)
    (h.isIdentification_frame.frameDeriv_comp (mem_univ x) i
      ((W.isEndSystem.isExponent_signedTime.const_mul δ).contMDiff.isDiffFunctionAt _))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The charge density of the reference connection is integrable. -/
private theorem integrable_chargeDensity_zero (W : F.Ends N ε) :
    Integrable (F.chargeDensity 0) T.volume :=
  (continuous_chargeDensity isConnection_zero).integrable_of_hasCompactSupport
    (.intro (W.isEndSystem.isCompact_le 1) fun _ hp => W.chargeDensity_zero (not_le.1 hp))

variable [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₁' : Type*} [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [FiniteDimensional ℝ E₁']
  [MeasurableSpace E₁'] [BorelSpace E₁'] {H₁' : Type*} [TopologicalSpace H₁']
  {J₁ : ModelWithCorners ℝ E₁' H₁'} [J₁.Boundaryless] {κ₁ : Type*} {N₁ : κ₁ → SliceDatum J₁}
  {ε₁ : κ₁ → ℝ} {V : G.Ends N₁ ε₁}

/-- The charges of the reference connections change by the same amount. -/
private theorem charge_sub_charge (hDj : D ⊆ j.source) (h : F'.IsRelative F Dᶜ)
    (hW : ∀ x, 0 < W.time x → x ∈ Dᶜ) (h₁ : G'.IsRelative G (j '' D)ᶜ)
    (hV : ∀ x, 0 < V.time x → x ∈ (j '' D)ᶜ)
    (hj : F.toMetricBundle.IsIdentification G.toMetricBundle j)
    (hj' : F'.toMetricBundle.IsIdentification G'.toMetricBundle j) :
    F'.charge 0 - F.charge 0 = G'.charge 0 - G.charge 0 := by
  obtain ⟨K, hK, -, hKD, e⟩ := h.exists_isIdentification
  obtain ⟨K₁, hK₁, -, hK₁D, e₁⟩ := h₁.exists_isIdentification
  have h0 (x : M) (hx : x ∉ j.source) : F'.chargeDensity 0 x - F.chargeDensity 0 x = 0 :=
    sub_eq_zero.2 (chargeDensity_zero_comp e fun hxK =>
      hx (hDj (not_not.1 (disjoint_left.1 hKD hxK))))
  have h0' (y : L) (hy : y ∉ j.target) : G'.chargeDensity 0 y - G.chargeDensity 0 y = 0 :=
    sub_eq_zero.2 (chargeDensity_zero_comp e₁ fun hyK =>
      hy (image_subset_iff.2 (fun x hx => j.map_source (hDj hx))
        (not_not.1 (disjoint_left.1 hK₁D hyK))))
  have hF := integrable_chargeDensity_zero W
  have hF' := integrable_chargeDensity_zero (h.ends W hW)
  have hG := integrable_chargeDensity_zero V
  have hG' := integrable_chargeDensity_zero (h₁.ends V hV)
  rw [h.isIdentification_frame.volume_eq] at hF'
  rw [h₁.isIdentification_frame.volume_eq] at hG'
  show _ * _ - _ * _ = _ * _ - _ * _
  rw [← mul_sub, ← mul_sub, h.isIdentification_frame.volume_eq,
    h₁.isIdentification_frame.volume_eq, ← integral_sub hF' hF, ← integral_sub hG' hG,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0']
  exact congrArg _ ((setIntegral_congr_fun j.open_source.measurableSet fun x hx =>
    congrArg₂ (· - ·) (chargeDensity_zero_comp hj' hx) (chargeDensity_zero_comp hj hx)).trans
      (hj.toIsIdentification.integral_comp (hG'.sub hG).1))

variable [Finite κ] [Finite κ₁]

/-- The equation with the usual weight is Fredholm. -/
private theorem isFredholm_signedTime (W : F.Ends N ε) (hN : ∀ k, (N k).HasGap δ) :
    (F.imaginaryForms.diracOperator imaginarySymbol (T.weightTerm imaginarySymbol
      (W.isEndSystem.isExponent_signedTime.const_mul δ))).IsFredholm :=
  W.isFredholm_weightTerm hN _ (W.isEndSystem.hasSlope_const_mul_signedTime δ)

/-- **The change of the index is local**: bundles over two orbifolds are changed in a compact set
which is a part of both of them, in the same way. -/
theorem Ends.innerPart_sub_innerPart (hD : IsCompact D) (hDj : D ⊆ j.source)
    (h : F'.IsRelative F Dᶜ) (hW : ∀ x, 0 < W.time x → x ∈ Dᶜ) (h₁ : G'.IsRelative G (j '' D)ᶜ)
    (hV : ∀ x, 0 < V.time x → x ∈ (j '' D)ᶜ)
    (hj : F.toMetricBundle.IsIdentification G.toMetricBundle j)
    (hj' : F'.toMetricBundle.IsIdentification G'.toMetricBundle j) (hN : ∀ k, (N k).HasGap δ)
    (hN₁ : ∀ k, (N₁ k).HasGap δ) :
    (h.ends W hW).innerPart δ - W.innerPart δ = (h₁.ends V hV).innerPart δ - V.innerPart δ := by
  obtain ⟨K, hK, -, hKD, hF⟩ := h.exists_isIdentification
  obtain ⟨K₁, hK₁, -, hK₁D, hG⟩ := h₁.exists_isIdentification
  obtain ⟨_, θ, θ₁, e, hc, hc₁, hθ, hθ₁⟩ := exists_bumps hj.toIsIdentification hD hDj
  obtain ⟨_, a⟩ := exists_isSharedCutoff_cos hK hF.symm.toIsIdentification e.contMDiff hc
    (hθ.filter_mono (nhdsSet_mono fun x hx => not_not.1 (disjoint_left.1 hKD hx)))
  obtain ⟨_, b⟩ := exists_isSharedCutoff_cos hK₁ hG.toIsIdentification e.contMDiff' hc₁
    (hθ₁.filter_mono (nhdsSet_mono fun x hx => not_not.1 (disjoint_left.1 hK₁D hx)))
  obtain ⟨_, c⟩ := exists_isSharedCutoff_sin e hj.toIsIdentification hc
  obtain ⟨_, d⟩ := exists_isSharedCutoff_sin e hj'.toIsIdentification hc
  have e₁ : F.imaginaryForms.IsIdentification F'.imaginaryForms (.ofSet Kᶜ hK.isOpen_compl) :=
    hF.symm.forms.restrict _ _
  have e₂ : G'.imaginaryForms.IsIdentification G.imaginaryForms (.ofSet K₁ᶜ hK₁.isOpen_compl) :=
    hG.forms.restrict _ _
  have e₃ : F.imaginaryForms.IsIdentification G.imaginaryForms j := hj.forms.restrict _ _
  have e₄ : F'.imaginaryForms.IsIdentification G'.imaginaryForms j := hj'.forms.restrict _ _
  have h1 (x : M) (hx : x ∈ j.source) :
      Real.cos (Real.pi / 2 * θ₁ (j x)) = Real.cos (Real.pi / 2 * θ x) := by
    rw [e.apply_eq x hx]
  have h2 := (jetExchange a b c d (fun x => Real.cos_sq_add_sin_sq _)
      (fun y => Real.cos_sq_add_sin_sq _) h1 e₁ e₂ e₃ e₄).index_add_index
    (lpExchange _ a b c d (fun x => Real.cos_sq_add_sin_sq _)
      (fun y => Real.cos_sq_add_sin_sq _) h1)
    (isFredholm_signedTime (h.ends W hW) hN) (isFredholm_signedTime V hN₁)
    (isFredholm_signedTime W hN) (isFredholm_signedTime (h₁.ends V hV) hN₁)
    (isCompactOperator_outer a hc e₁ _ _ fun x => (symbolAt_eq h hW δ x).symm)
    (isCompactOperator_inner d.symm (hasCompactSupport_sin hc) e₄.symm _ _)
    (isCompactOperator_inner c (hasCompactSupport_sin hc₁) e₃ _ _)
    (isCompactOperator_outer b hc₁ e₂ _ _ (symbolAt_eq h₁ hV δ))
  have h3 := congrArg (Int.cast (R := ℝ)) h2
  rw [Int.cast_add, Int.cast_add] at h3
  rw [innerPart, innerPart, innerPart, innerPart]
  linear_combination h3 - 4 * charge_sub_charge hDj h hW h₁ hV hj hj'

end QuaternionBundle

end FurtherProofs.Orbifold
