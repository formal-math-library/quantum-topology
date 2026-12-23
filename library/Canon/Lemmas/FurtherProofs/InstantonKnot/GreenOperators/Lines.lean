/-
Classes of operators over a cylinder are carried to classes of operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitCarried

/-!
# Operators over a cylinder on paths

The unknowns of operators over a cylinder are carried to paths by one such operator, and the values
are paths of sections over the slice.  So the operators over the cylinder with given limits become
operators which differ from the identity by a bounded term.  If the cylinder is cut, the values are
cut like paths, and the unknowns are so in the limit.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.jetPaths`: the unknowns as paths.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.carriedClass_lineOperators`: operators with given
  limits.
* `FurtherProofs.InstantonKnot.MetricBundle.eventually_isNearlyCarried`: the unknowns are cut like
  paths in the limit.
* `FurtherProofs.InstantonKnot.MetricBundle.isSignedLine_carried`: **coherent signs** are carried
  to operators on paths.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Operators whose limits are moved by `β`. -/
theorem mem_greenOperators_sub_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R K : SquarePaths H →L[ℝ] SquarePaths H} {σ : ℝ} {β β₀ β₁ : H →L[ℝ] H} :
    K ∈ greenOperators σ R (β₀ - β) (β₁ - β) ↔ ∃ b : ℝ →ᵇ H →L[ℝ] H,
      Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀) ∧ Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁) ∧
        K = greenOperator R (b - .const ℝ β) := by
  constructor
  · rintro ⟨b, h₀, h₁, rfl⟩
    have h₀' := h₀.add_const β
    have h₁' := h₁.add_const β
    rw [sub_add_cancel] at h₀' h₁'
    exact ⟨b + BoundedContinuousFunction.const ℝ β, h₀', h₁', by rw [add_sub_cancel_right]⟩
  · rintro ⟨b, h₀, h₁, rfl⟩
    exact ⟨b - BoundedContinuousFunction.const ℝ β, h₀.sub_const β, h₁.sub_const β, rfl⟩

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {e : V ≃L[ℝ] W}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (hβ : (F.lineOperator F' γ L e (.const ℝ β)).IsInvertible)

/-- The unknowns of operators over the cylinder as paths, by the values of one operator. -/
def jetPaths : F'.jets ≃L[ℝ] SquarePaths (Completion (SmoothSection F)) :=
  hβ.choose.trans (F.valuePaths e)

theorem jetPaths_apply (G : F'.jets) :
    jetPaths hβ G = F.valuePaths e (F.lineOperator F' γ L e (.const ℝ β) G) :=
  congrArg (F.valuePaths e) (DFunLike.congr_fun hβ.choose_spec G)

/-- Operators over the cylinder on paths. -/
private theorem comp_jetPaths_eq_iff
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {K : SquarePaths (Completion (SmoothSection F)) →L[ℝ]
      SquarePaths (Completion (SmoothSection F))} :
    (F.valuePaths e).symm.toContinuousLinearMap ∘L K ∘L (jetPaths hβ).toContinuousLinearMap =
      F.lineOperator F' γ L e b ↔ K = greenOperator (F.lineGreen F' γ L e β) (b - .const ℝ β) := by
  have h1 (G) : greenOperator (F.lineGreen F' γ L e β) (b - .const ℝ β) (jetPaths hβ G) =
      F.valuePaths e (F.lineOperator F' γ L e b G) := by
    rw [jetPaths_apply, greenOperator_lineGreen hβ]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨G, rfl⟩ := (jetPaths hβ).surjective f
    rw [h1, ← h]
    exact ((F.valuePaths e).apply_symm_apply _).symm
  · rintro rfl
    exact ContinuousLinearMap.ext fun G => (F.valuePaths e).symm_apply_eq.2 (h1 G)

/-- **Operators over the cylinder with given limits** on paths. -/
theorem carriedClass_lineOperators
    (β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    carriedClass (jetPaths hβ) (F.valuePaths e) (F.lineOperators F' γ L e β₀ β₁) =
      greenOperators Ψ.sign (F.lineGreen F' γ L e β) (β₀ - β) (β₁ - β) := by
  refine Set.ext fun K => Iff.trans ?_ mem_greenOperators_sub_iff.symm
  exact exists_congr fun b => and_congr_right' (and_congr_right' (comp_jetPaths_eq_iff hβ))

include hβ in
/-- **Invertible limits** on paths. -/
theorem isInvertible_greenOperator
    {β' : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : (F.lineOperator F' γ L e (.const ℝ β')).IsInvertible) :
    (greenOperator (F.lineGreen F' γ L e β) (.const ℝ (β' - β))).IsInvertible := by
  obtain ⟨K, hK⟩ := h
  refine ⟨((jetPaths hβ).symm.trans K).trans (F.valuePaths e),
    (comp_jetPaths_eq_iff hβ (b := .const ℝ β')).1 ?_⟩
  rw [← hK]
  ext G
  simp

section Pieces

open MetricFrame.End (laterPieces)

variable (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (a : ℝ) (r : Ioi (0 : ℝ))

/-- The values are cut like paths. -/
private theorem cutF_valuePaths (f : Lp W 2 Ψ.frame.cylinder.volume) :
    (timePieces Ψ.sign_mul_self a r).cutF (F.valuePaths e f) =
      (F.valuePaths e).prodCongr (F.valuePaths e) ((laterPieces W hF' a r).cutF f) := by
  refine (Prod.ext ?_ ?_).symm
  · refine sliceEquiv_compLpL_cutLp (Ψ.laterNeck a r.2).isSharedCutoff
      (F.cylinder.isIdentification_ofSet _) (fun p _ => ?_) (abs_neckPath_le _ _) (fun p => ?_)
        (e.symm : W →L[ℝ] V) f
    · rw [add_zero]
      rfl
    · rw [neckPath_apply]
      congr 1
      ring
  · refine sliceEquiv_compLpL_cutLp (Ψ.laterNeck a r.2).swap.isSharedCutoff
      ((F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const))
        (fun p _ => rfl) (abs_neckPath_le _ _) (fun p => ?_) (e.symm : W →L[ℝ] V) f
    rw [neckPath_apply]
    congr 1
    ring

/-- The values are glued like paths. -/
private theorem glueF_valuePaths
    (w : Lp W 2 Ψ.frame.cylinder.volume × Lp W 2 Ψ.frame.cylinder.volume) :
    (timePieces Ψ.sign_mul_self a r).glueF ((F.valuePaths e).prodCongr (F.valuePaths e) w) =
      F.valuePaths e ((laterPieces W hF' a r).glueF w) := by
  have hr : (r : ℝ) ≠ 0 := ne_of_gt r.2
  refine ((map_add (F.valuePaths e) _ _).trans (congrArg₂ (· + ·) ?_ ?_)).symm
  · refine sliceEquiv_compLpL_cutLp (Ψ.laterNeck a r.2).isSharedCutoff.symm
      (F.cylinder.isIdentification_ofSet _).symm (fun p _ => ?_) (abs_neckPath_le _ _) (fun p => ?_)
        (e.symm : W →L[ℝ] V) w.1
    · rw [add_zero]
      rfl
    · rw [neckPath_apply]
      change neckLeft ((Ψ.sign * p.1 + 2 * a - r) / r) = _
      congr 1
      field_simp
      ring
  · refine sliceEquiv_compLpL_cutLp (Ψ.laterNeck a r.2).swap.isSharedCutoff.symm
      ((F.isIdentification_translate _).restrOpen (isOpen_lt (by fun_prop) continuous_const)).symm
        (fun p _ => rfl) (abs_neckPath_le _ _) (fun p => ?_) (e.symm : W →L[ℝ] V) w.2
    rw [neckPath_apply]
    change neckLeft (-(Ψ.sign * p.1 + 2 * a - r) / r) = _
    congr 1
    field_simp
    ring

/-- **The values are cut and glued** like paths. -/
theorem isCarried_valuePaths : (laterPieces W hF' a r).values.IsCarried
    (timePieces Ψ.sign_mul_self a r) (F.valuePaths e) (F.valuePaths e)
      ((F.valuePaths e).prodCongr (F.valuePaths e)) ((F.valuePaths e).prodCongr (F.valuePaths e)) :=
  ⟨cutF_valuePaths hF' a r, cutF_valuePaths hF' a r, glueF_valuePaths hF' a r,
    glueF_valuePaths hF' a r⟩

/-- **The unknowns are cut and glued** like paths in the limit. -/
theorem eventually_isNearlyCarried {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, (laterPieces W hF' a r).IsNearlyCarried (timePieces Ψ.sign_mul_self a r)
      (jetPaths hβ) (F.valuePaths e) ((jetPaths hβ).prodCongr (jetPaths hβ))
        ((F.valuePaths e).prodCongr (F.valuePaths e)) η := by
  have h1 := isSplitting_of_mem_lineOperators hF' (a := a) (K := F.lineOperator F' γ L e _)
    ⟨.const ℝ β, tendsto_const_nhds, tendsto_const_nhds, rfl⟩
  rw [← hβ.choose_spec] at h1
  exact h1.eventually_isNearlyCarried (T := hβ.choose) (T' := hβ.choose.prodCongr hβ.choose)
    (.of_forall fun r => isCarried_valuePaths hF' a r) hη

/-- **Coherent signs** of the operators over the cylinder on paths. -/
theorem isSignedLine_carried {𝓛 : Type*}
    {b : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ s, (F.lineOperator F' γ L e (.const ℝ (b s))).IsInvertible)
    {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
    (hσ : IsSignedLine atTop (fun i : Ioi (0 : ℝ) => laterPieces W hF' i)
      (fun s t => F.lineOperators F' γ L e (b s) (b t)) σ) :
    IsSignedLine atTop (fun i : Ioi (0 : ℝ) => timePieces Ψ.sign_mul_self i)
      (fun s t => greenOperators Ψ.sign (F.lineGreen F' γ L e β) (b s - β) (b t - β))
        fun s t => (σ s t).carried (jetPaths hβ) (F.valuePaths e) :=
  hσ.carried (fun r s t => .of_forall fun i => (isGreen_lineGreen hF' hβ).isGlueing
    Ψ.sign_mul_self i (isInvertible_greenOperator hβ (hb r)) (isInvertible_greenOperator hβ (hb s))
      (isInvertible_greenOperator hβ (hb t))) (fun _ _ => (carriedClass_lineOperators hβ _ _).ge)
        (.of_forall fun i _ => eventually_isNearlyCarried hβ hF' i)

end Pieces

end MetricBundle

end FurtherProofs.InstantonKnot
