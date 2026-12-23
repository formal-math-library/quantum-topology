/-
Signs of complex linear operators over a cylinder, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSigns

/-!
# Signs of complex linear operators over a cylinder over orbifolds

A complex structure on the fibres of a bundle over a cylinder respects cuts if it does not depend on
the time.  So if the constant operators over the cylinder are complex linear, coherent signs are the
complex ones, up to one sign for each limit.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isMultiple_complexSigns`: coherent signs.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (BorderFunction IsMultiple Multiplies Orients complexSigns exists_isMultiple_mul translate)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- A complex structure is an isomorphism. -/
private def complexEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}
    (h : J ∘L J = -.id ℝ E) : E ≃L[ℝ] E :=
  have h1 (x : E) : J (J x) = -x := DFunLike.congr_fun h x
  .equivOfInverse J (-J) (fun x => by simp [h1]) fun x => by simp [h1]

/-- An operator which goes over from one complex linear operator to another one. -/
private theorem isAlmostComplex_of_cut {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
    {B₀ B₁ B K : E →L[ℝ] F} {C : F →L[ℝ] F} (h₀ : B₀ ∘L J = J' ∘L B₀) (h₁ : B₁ ∘L J = J' ∘L B₁)
    (hC : ∀ w, C (J' w) = J' (C w)) (hB : ∀ u, B u - B₁ u = C (B₀ u - B₁ u))
    (hK : K - B ∈ approximable E F) : IsAlmostComplex J J' K := by
  refine IsAlmostComplex.of_sub_mem ?_ hK
  suffices h2 : B ∘L J = J' ∘L B by
    rw [IsAlmostComplex, h2, sub_self]
    exact zero_mem _
  refine ContinuousLinearMap.ext fun u => ?_
  have h2 : B₀ (J u) = J' (B₀ u) := DFunLike.congr_fun h₀ u
  have h3 : B₁ (J u) = J' (B₁ u) := DFunLike.congr_fun h₁ u
  have h4 := hB (J u)
  rw [h2, h3, ← map_sub, hC, ← hB, map_sub, sub_left_inj] at h4
  exact h4

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {j : OpenPartialHomeomorph (ℝ × N) (ℝ × N)} {δ : ℝ} {χ χ' : ℝ × N → ℝ} {θ : ℝ → ℝ}
  {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- Slice terms which are cut off by a function of the time. -/
private theorem sliceTerm_eq_cutLp (h : T.cylinder.IsSharedCutoff T.cylinder j δ χ χ')
    (hj : F.cylinder.IsIdentification F.cylinder j) (hj0 : ∀ p ∈ j.source, j p = p)
    (hθ : Continuous θ) (hθ1 : ∀ t, |θ t| ≤ 1) (hχ : ∀ p, χ p = θ p.1)
    (hb : ∀ t, b' t = θ t • b t) (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm b' f = h.cutLp V (F.sliceTerm b f) := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm b' f, F.coeFn_sliceEquiv_sliceTerm b f,
    MetricBundle.coeFn_sliceEquiv_cutLp (c := 0) h hj
      (fun p hp => (hj0 p hp).trans (by rw [add_zero])) hθ hθ1 hχ (F.sliceTerm b f)] with t h1 h2 h3
  rw [h1, h3, add_zero, h2, hb]
  rfl

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {Ψ : T.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
  {A : F'.jets →L[ℝ] F'.jets}
  {A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
  {Y : Ψ.Slice → V' →L[ℝ] V'} {Y' : Ψ.Slice → W →L[ℝ] W}
  (hA : ∀ u, F'.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (F'.jetValue u p))
  (hA' : ∀ f, A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y' p.2 (f p))
  (hAA : A ∘L A = -.id ℝ F'.jets) (hAA' : A' ∘L A' = -.id ℝ _)

open MetricFrame.End (laterPieces)

private theorem continuous_neckLeft (c : ℝ) :
    Continuous fun t => neckLeft ((c * t + 2 * 0) / 1 - 1) :=
  contDiff_neckLeft.continuous.comp (by fun_prop)

/-- The path from `β₀` to `β₁` over a cylinder which is cut in a neck. -/
private def neckPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) (β₀ β₁ : X) :
    ℝ →ᵇ X :=
  .ofNormedAddCommGroup (fun t => β₁ + neckLeft ((c * t + 2 * 0) / 1 - 1) • (β₀ - β₁))
    (continuous_const.add ((continuous_neckLeft c).smul continuous_const)) (‖β₁‖ + ‖β₀ - β₁‖)
    fun _ => (norm_add_le _ _).trans (add_le_add_right ((norm_smul _ _).trans_le
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))) _)

/-- The first piece of a cylinder which is cut in a neck. -/
private def cutFirst (Ψ : T.End J) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume :=
  (Ψ.laterNeck 0 one_pos).isSharedCutoff.cutLp W

omit [FiniteDimensional ℝ W] in
private theorem lineOperator_neckPath_sub
    (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) (u : F'.jets) :
    F.lineOperator F' γ L L' (neckPath Ψ.sign β₀ β₁) u - F.lineOperator F' γ L L' (.const ℝ β₁) u =
      cutFirst Ψ W (F.lineOperator F' γ L L' (.const ℝ β₀) u -
        F.lineOperator F' γ L L' (.const ℝ β₁) u) := by
  rw [MetricBundle.lineOperator_sub_apply, MetricBundle.lineOperator_sub_apply]
  refine Eq.trans ?_ ((Ψ.laterNeck 0 one_pos).isSharedCutoff.cutLp_compLpL L' _).symm
  exact congrArg _ (sliceTerm_eq_cutLp _ (F.cylinder.isIdentification_ofSet _) (fun p _ => rfl)
    (continuous_neckLeft Ψ.sign) (fun _ => Real.abs_cos_le_one _) (fun _ => rfl)
    (fun t => add_sub_cancel_left _ _) _)

omit [I.Boundaryless] [FiniteDimensional ℝ W] in
private theorem lineOperator_neckPath_mem
    (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.lineOperator F' γ L L' (neckPath Ψ.sign β₀ β₁) ∈ F.lineOperators F' γ L L' β₀ β₁ := by
  have h1 (t : ℝ) : (Ψ.sign * (Ψ.sign * t) + 2 * 0) / 1 - 1 = t - 1 := by
    linear_combination t * Ψ.sign_mul_self
  refine ⟨_, tendsto_const_nhds.congr' ((eventually_le_atBot (1 / 2)).mono fun t ht => ?_),
    tendsto_const_nhds.congr' ((eventually_ge_atTop (3 / 2)).mono fun t ht => ?_), rfl⟩
  · refine (add_sub_cancel β₁ β₀).symm.trans (congrArg (β₁ + ·) ?_)
    rw [h1, neckLeft_eq_one (by linarith), one_smul]
  · refine (add_zero β₁).symm.trans (congrArg (β₁ + ·) ?_)
    rw [h1, neckLeft_eq_zero (by linarith), zero_smul]

include hA hA' hAA hAA'

omit [FiniteDimensional ℝ W] in
/-- Cutting and glueing in a neck is complex linear. -/
private theorem isComplex_laterPieces (a : ℝ) (r : Ioi (0 : ℝ)) :
    (laterPieces W hF' a r).IsComplex A A' (A.prodMap A) (A'.prodMap A') := by
  have h3 := MetricFrame.End.isCarried_laterPieces hF' (a₀ := complexEquiv hAA)
    (b₀ := complexEquiv hAA') hA hA' a r
  exact ⟨h3.cut, h3.cutF, h3.glue, h3.glueF⟩

include hF' in
/-- Operators whose limits are complex linear are almost complex linear. -/
theorem MetricBundle.isAlmostComplex_of_mem_lineOperators
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : F.lineOperator F' γ L L' (.const ℝ β₀) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ β₀))
    (h₁ : F.lineOperator F' γ L L' (.const ℝ β₁) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ β₁))
    {K : F'.jets →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hK : K ∈ F.lineOperators F' γ L L' β₀ β₁) : IsAlmostComplex A A' K := by
  have h3 := isComplex_laterPieces hF' hA hA' hAA hAA' 0 ⟨1, mem_Ioi.2 one_pos⟩
  exact isAlmostComplex_of_cut h₀ h₁ (C := cutFirst Ψ W)
    (fun w => congrArg Prod.fst (h3.cutF_comm w)) (lineOperator_neckPath_sub β₀ β₁)
    (MetricBundle.sub_mem_approximable_of_mem_lineOperators (lineOperator_neckPath_mem β₀ β₁) hK)

/-- **Coherent signs of complex linear operators** over a cylinder are the complex signs, up to one
sign for each limit. -/
theorem MetricBundle.exists_isMultiple_complexSigns {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hi : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible)
    (hβ : ∀ s, F.lineOperator F' γ L L' (.const ℝ (β s)) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ (β s)))
    {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
    (hσ : ∀ s t, Orients (F.lineOperators F' γ L L' (β s) (β t)) (σ s t))
    (hσ' : ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (laterPieces W hF' a) 1
      (F.lineOperators F' γ L L' (β r) (β t)) (σ r t)
      (F.lineOperators F' γ L L' (β r) (β s)) (σ r s)
      (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (F.lineOperators F' γ L L' (β s) (β t)) (σ s t) (complexSigns A A') := by
  have hc (s t : 𝓛) : ∀ K ∈ F.lineOperators F' γ L L' (β s) (β t), IsAlmostComplex A A' K :=
    fun K hK => isAlmostComplex_of_mem_lineOperators hF' hA hA' hAA hAA' (hβ s) (hβ t) hK
  have hG := isGlueing_lineOperators hF' hi
  exact exists_isMultiple_mul (Y := fun a : Ioi (0 : ℝ) => laterPieces W hF' a)
    (fun r s t => .of_forall fun a => hG a r s t) hσ
    (fun s t => (hG 0 s s t).second.orients_complexSigns hAA hAA' (hc s t)) hσ'
    fun r s t => .of_forall fun a => (hG a r s t).isExhausting.exists_complexSigns_eq
      (.of_forall fun b => isComplex_laterPieces hF' hA hA' hAA hAA' _ _) (fun _ => hAA)
      (fun _ => hAA') hAA hAA' hAA hAA' (fun _ => hc r t) (hc r s) (hc s t)

end FurtherProofs.Orbifold
