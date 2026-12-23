/-
The Chern–Simons form of the segment of two one-forms and its naturality.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.ChernWeilForm

/-!
# The Chern–Simons form of a segment

For one-forms with values in a Lie algebra on any manifold the values of the Chern–Simons form are
integrals along the segment, in every degree, and the form is natural in smooth maps.

## Main results

* `FurtherTheory.Transgression.chernSimonsForm_apply_eq_integral`: the values.
* `FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv`: naturality.
-/

open Bundle Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Transgression

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
  {A₀ A₁ : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G}

/-- The segment from `A₀` to `A₁`, a one-form on `ℝ × M`. -/
abbrev segment (A₀ A₁ : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G) :
    ∀ q : ℝ × M, TangentSpace (𝓘(ℝ, ℝ).prod IM) q →L[ℝ] GroupLieAlgebra I G :=
  LieGroup.universalConnectionSegment (𝒜 := ⊤) ⟨A₀, AffineSubspace.mem_top _ _ _⟩
    ⟨A₁, AffineSubspace.mem_top _ _ _⟩

set_option maxRecDepth 4000 in
/-- The values of the Chern–Simons form of two one-forms with a smooth segment. -/
theorem chernSimonsForm_apply_eq_integral [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    [IsManifold IM ∞ M] {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))
    (hA : IsSmoothForm (𝓘(ℝ, ℝ).prod IM) (LieGroup.oneForm (segment A₀ A₁)))
    (p : M) (w : Fin (2 * k + 1) → EM) :
    (show EM [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨A₁, AffineSubspace.mem_top _ _ _⟩ p) w =
      ∫ t in (0 : ℝ)..1, (show (ℝ × EM) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from
        LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IM) pol (segment A₀ A₁) (t, p))
        (Matrix.vecCons ((1, 0) : ℝ × EM) fun i => (0, w i)) := by
  have key : ∀ W' : (q : ℝ × M) →
        TangentSpace (𝓘(ℝ, ℝ).prod IM) q [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓘(ℝ, ℝ).prod IM) W' →
      (∫ t in (0 : ℝ)..1, ((W' (t, p) : (ℝ × EM) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ).curryLeft
        ((1, 0) : ℝ × EM)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ EM) :
          EM [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) w =
        ∫ t in (0 : ℝ)..1, (show (ℝ × EM) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from W' (t, p))
          (Matrix.vecCons ((1, 0) : ℝ × EM) fun i => (0, w i)) := fun W' hW' =>
    ((ContinuousAlternatingMap.apply ℝ EM ℝ w).intervalIntegral_comp_comm
      ((hW'.continuous_sliceContraction (k := 2 * k + 1) p).intervalIntegrable 0 1)).symm
  exact key _ (ChernWeil.isSmoothForm_chernWeilForm pol _ hA)

/-- The differential of the product of the line with a map. -/
theorem mfderiv_prodMap_line {φ : S → M} (hφ : ContMDiff IS IM ∞ φ) (q : ℝ × S) (v : ℝ × ES) :
    mfderiv (𝓘(ℝ, ℝ).prod IS) (𝓘(ℝ, ℝ).prod IM) (fun q : ℝ × S => (q.1, φ q.2)) q v =
      ((v.1, mfderiv IS IM φ q.2 v.2) : ℝ × EM) := by
  have h := mfderiv_prodMap (I := 𝓘(ℝ, ℝ)) (I' := IS) (J := 𝓘(ℝ, ℝ)) (J' := IM) (p := q)
    (f := id) (g := φ) mdifferentiableAt_id (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_id] at h
  exact congrArg (fun L : ℝ × ES →L[ℝ] ℝ × EM => L v) h

/-- The segment of two pulled back one-forms is the pullback of the segment. -/
theorem segment_comp_mfderiv {φ : S → M} (hφ : ContMDiff IS IM ∞ φ) (q : ℝ × S) :
    segment A₀ A₁ (q.1, φ q.2) ∘L
        mfderiv (𝓘(ℝ, ℝ).prod IS) (𝓘(ℝ, ℝ).prod IM) (fun q : ℝ × S => (q.1, φ q.2)) q =
      segment (fun s => A₀ (φ s) ∘L mfderiv IS IM φ s) (fun s => A₁ (φ s) ∘L mfderiv IS IM φ s)
        q := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine (congrArg (segment A₀ A₁ (q.1, φ q.2)) (mfderiv_prodMap_line hφ q v)).trans ?_
  show (AffineMap.lineMap A₀ A₁ q.1 : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G) (φ q.2)
      (mfderiv IS IM φ q.2 v.2) = (AffineMap.lineMap (fun s => A₀ (φ s) ∘L mfderiv IS IM φ s)
      (fun s => A₁ (φ s) ∘L mfderiv IS IM φ s) q.1 :
        ∀ s : S, TangentSpace IS s →L[ℝ] GroupLieAlgebra I G) q.2 v.2
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  rfl

/-- **Naturality.** The Chern–Simons form of two pulled back one-forms is the pullback. -/
theorem chernSimonsForm_comp_mfderiv [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsManifold IM ∞ M]
    [IsManifold IS ∞ S] {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod IM).tangent 𝓘(ℝ, E) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod IM) (ℝ × M) => @id E (segment A₀ A₁ v.1 v.2))
    {φ : S → M} (hφ : ContMDiff IS IM ∞ φ) :
    LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨fun s => A₀ (φ s) ∘L mfderiv IS IM φ s, AffineSubspace.mem_top _ _ _⟩
        ⟨fun s => A₁ (φ s) ∘L mfderiv IS IM φ s, AffineSubspace.mem_top _ _ _⟩ =
      pullback IS IM φ (LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨A₀, AffineSubspace.mem_top _ _ _⟩ ⟨A₁, AffineSubspace.mem_top _ _ _⟩) := by
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod IS) (𝓘(ℝ, ℝ).prod IM) ∞ fun q : ℝ × S => (q.1, φ q.2) :=
    contMDiff_fst.prodMk (hφ.comp contMDiff_snd)
  have hn := LieGroup.chernWeilForm_comp_mfderiv hΦ pol
    fun q => LieGroup.differentiableWithinAt_formInChart hA q
  have hs := LieGroup.isSmoothForm_oneForm hA
  have hs' := hs.pullback hΦ
  rw [← LieGroup.oneForm_comp_mfderiv] at hs'
  rw [funext fun q => segment_comp_mfderiv hφ q] at hn hs'
  funext s
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (chernSimonsForm_apply_eq_integral pol hs' s w).trans (Eq.trans ?_
    (chernSimonsForm_apply_eq_integral pol hs (φ s) fun i => mfderiv IS IM φ s (w i)).symm)
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine (DFunLike.congr_fun (congrFun hn (t, s)) _).trans ?_
  refine congrArg (show (ℝ × EM) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from
    LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IM) pol (segment A₀ A₁) (t, φ s))
    (funext fun i => (mfderiv_prodMap_line hφ (t, s) _).trans ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Prod.ext rfl (ContinuousLinearMap.map_zero (mfderiv IS IM φ s))
  · rfl

end FurtherTheory.Transgression

end
