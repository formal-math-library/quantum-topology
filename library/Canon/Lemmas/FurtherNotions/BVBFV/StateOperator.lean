/-
The operator of the modified quantum master equation acts on states.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The operator of the master equation acts on states

The exterior derivative is continuous for the `C^∞` topology of forms, so the boundary operator
keeps the distributional functionals, and so does the Laplacian of the residual fields.  Hence
`ħ²Δ + Ω` takes states to states.

## Main results

* `FurtherNotions.BVBFV.tendsToZeroSmoothly_extDeriv`
* `FurtherNotions.BVBFV.isDistributional_quantumOperator`
-/

open Filter Set Module
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The exterior derivative is continuous** for the `C^∞` topology of forms. -/
theorem tendsToZeroSmoothly_extDeriv {q : ℕ}
    {β : ℕ → (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hβ : ∀ j, Manifold.IsSmoothForm (𝓡 n) (β j)) (h : TendsToZeroSmoothly β) :
    TendsToZeroSmoothly fun j => Manifold.extDeriv (𝓡 n) (β j) := by
  intro c k K hK hc
  set A := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := q) ℝ
    (EuclideanSpace ℝ (Fin n)) ℝ
  have hopen : IsOpen (extChartAt (𝓡 n) c).target := isOpen_extChartAt_target c
  have hbound : ∀ j, ∀ u ∈ K,
      ‖iteratedFDeriv ℝ k (Manifold.formInChartB (𝓡 n) c (Manifold.extDeriv (𝓡 n) (β j))) u‖ ≤
        ‖A‖ * ‖iteratedFDeriv ℝ (k + 1) (Manifold.formInChartB (𝓡 n) c (β j)) u‖ := by
    intro j u hu
    have hu' := hopen.mem_nhds (hK hu)
    have heq : Manifold.formInChartB (𝓡 n) c (Manifold.extDeriv (𝓡 n) (β j)) =ᶠ[𝓝 u]
        A ∘ fderiv ℝ (Manifold.formInChartB (𝓡 n) c (β j)) := by
      filter_upwards [hu'] with z hz
      rw [Manifold.formInChart_extDeriv (hβ j) c hz, ModelWithCorners.range_eq_univ,
        extDerivWithin_univ]
      rfl
    have hsmooth : ContDiffAt ℝ ∞ (fderiv ℝ (Manifold.formInChartB (𝓡 n) c (β j))) u :=
      ((hβ j c).contDiffAt hu').fderiv_right (by simp)
    rw [(heq.iteratedFDeriv ℝ k).self_of_nhds, ← norm_iteratedFDeriv_fderiv]
    exact A.norm_iteratedFDeriv_comp_left hsmooth (by exact_mod_cast le_top)
  have h1 := h c (k + 1) K hK hc
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / (‖A‖ + 1)) (by positivity)] with j hj u hu
  have h2 := hj u hu
  simp only [Pi.zero_apply, dist_zero_left] at h2 ⊢
  refine (hbound j u hu).trans_lt ?_
  have h3 : ‖A‖ * ‖iteratedFDeriv ℝ (k + 1) (Manifold.formInChartB (𝓡 n) c (β j)) u‖ ≤
      ‖A‖ * (ε / (‖A‖ + 1)) := by gcongr
  refine h3.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg A]

section Sequences

variable {W : GradedSpace} {f : List W.Point → ℂ} {x : ℕ → W.Point}

/-- If the values of a function tend to zero along a sequence of first arguments, so do those of its
derivative on the other arguments. -/
theorem tendsto_derivation_insertion {s : ℤ} (L : GradedMap W W s)
    (h : ∀ l, Tendsto (fun j => f (x j :: l)) atTop (𝓝 0)) (l : List W.Point) :
    Tendsto (fun j => derivation L (insertion (x j) f) l) atTop (𝓝 0) := by
  suffices H : ∀ l pre,
      Tendsto (fun j => derivationAux L (insertion (x j) f) pre l) atTop (𝓝 0) from H l []
  intro l
  induction l with
  | nil => exact fun pre => tendsto_const_nhds
  | cons y l ih =>
    intro pre
    have hsum : ∀ t : List W.Point,
        Tendsto (fun j => (t.map fun z => f (x j :: (pre ++ z :: l))).sum) atTop (𝓝 0) := by
      intro t
      induction t with
      | nil => exact tendsto_const_nhds
      | cons z t iht => simpa using (h (pre ++ z :: l)).add iht
    simpa [derivationAux, insertion] using ((hsum (L.apply y)).const_mul _).add (ih (pre ++ [y]))

end Sequences

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
  {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- If the values of a formal function tend to zero along a sequence of first arguments, so do those
of its Laplacian. -/
theorem tendsto_laplacian {i : (boundaryFields P).Index} {a : ℕ → (boundaryFields P).space i}
    (hb : IsOddSymplectic b)
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (h : ∀ l, Tendsto (fun j => f (⟨Sum.inr i, a j⟩ :: l)) atTop (𝓝 0))
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    Tendsto (fun j => laplacian b f (⟨Sum.inr i, a j⟩ :: l)) atTop (𝓝 0) := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  rw [laplacian_eq_sum hb subset_rfl]
  simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, Finset.sum_apply, insertion]
  rw [show (0 : ℂ) = algebraMap ℝ ℂ 2⁻¹ • ∑ _g ∈ hb.2.1.toFinset,
    ∑ _i : Basis.ofVectorSpaceIndex ℝ (V _g), (0 : ℂ) by simp]
  refine (tendsto_finsetSum _ fun g _ => tendsto_finsetSum _ fun k _ => ?_).const_smul _
  set w := leftPoint (boundaryFields P) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord k))
  set v := leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) k)
  have hswap : ∀ j, f (w :: v :: ⟨Sum.inr i, a j⟩ :: l) =
      koszulSign ℂ (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree v.1)
          (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree (Sum.inr i)) *
        (koszulSign ℂ (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree w.1)
          (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree (Sum.inr i)) *
            f (⟨Sum.inr i, a j⟩ :: w :: v :: l)) := fun j =>
    (hf.2.2 [w] l v ⟨Sum.inr i, a j⟩).trans (congrArg _ (hf.2.2 [] (v :: l) w ⟨Sum.inr i, a j⟩))
  simp only [hswap]
  simpa using ((h (w :: v :: l)).const_mul _).const_mul _

/-- **The boundary operator keeps distributional functionals.** -/
theorem isDistributional_abelianBoundaryOperator (ħ : ℝ) (hf : IsDistributional f) :
    IsDistributional (abelianBoundaryOperator P ħ f) := by
  have hz : ∀ (i : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Index) (c : ℤ)
      (v : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).space i)
      (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
      f (⟨i, c • v⟩ :: l) = (c : ℝ) • f (⟨i, v⟩ :: l) := fun i c v l => by
    rw [← Int.cast_smul_eq_zsmul ℝ c v]
    exact hf.1.2.1 [] l i c v
  rw [abelianBoundaryOperator_eq P ħ hf.1]
  refine IsDistributional.smul
    ⟨derivation_mem _ hf.1, fun q l => ⟨fun α hα => ?_, fun β hβ => ?_⟩⟩ _
  · have h1 := (hf.2 (q + 1) l).1 (fun j => formsOnDeriv P P.aPart P.isClopen_aPart q (α j))
      (tendsToZeroSmoothly_extDeriv (fun j => (α j).2.1) hα)
    have h2 : ∀ j, derivation (boundaryDerivative P) f (⟨Sum.inr (Sum.inl q), α j⟩ :: l) =
        (((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
          f (⟨Sum.inr (Sum.inl (q + 1)), formsOnDeriv P P.aPart P.isClopen_aPart q (α j)⟩ :: l) +
        koszulSign ℂ (-1) (1 - q) * derivation (boundaryDerivative P)
          (insertion ⟨Sum.inr (Sum.inl q), α j⟩ f) l := fun j =>
      (derivation_cons _ _ _ _).trans (congrArg (· + _) ((add_zero _).trans (hz _ _ _ l)))
    have h3 := (h1.const_smul (((((1 : ℤ) - q).negOnePow : ℤˣ) : ℤ) : ℝ)).add
      ((tendsto_derivation_insertion (boundaryDerivative P)
        (fun l => (hf.2 q l).1 α hα) l).const_mul (koszulSign ℂ (-1) (1 - q)))
    rw [smul_zero, mul_zero, add_zero] at h3
    exact h3.congr fun j => (h2 j).symm
  · have h1 := (hf.2 (q + 1) l).2 (fun j => formsOnDeriv P P.bPart P.isClopen_aPart.compl q (β j))
      (tendsToZeroSmoothly_extDeriv (fun j => (β j).2.1) hβ)
    have h2 : ∀ j, derivation (boundaryDerivative P) f (⟨Sum.inr (Sum.inr q), β j⟩ :: l) =
        (((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) : ℝ) •
          f (⟨Sum.inr (Sum.inr (q + 1)),
            formsOnDeriv P P.bPart P.isClopen_aPart.compl q (β j)⟩ :: l) +
        koszulSign ℂ (-1) (n - 1 - q) * derivation (boundaryDerivative P)
          (insertion ⟨Sum.inr (Sum.inr q), β j⟩ f) l := fun j =>
      (derivation_cons _ _ _ _).trans (congrArg (· + _) ((add_zero _).trans (hz _ _ _ l)))
    have h3 := (h1.const_smul (((((n : ℤ) - 1 - q).negOnePow : ℤˣ) : ℤ) : ℝ)).add
      ((tendsto_derivation_insertion (boundaryDerivative P)
        (fun l => (hf.2 q l).2 β hβ) l).const_mul (koszulSign ℂ (-1) (n - 1 - q)))
    rw [smul_zero, mul_zero, add_zero] at h3
    exact h3.congr fun j => (h2 j).symm

/-- **The operator `ħ²Δ + Ω` keeps distributional functionals.** -/
theorem isDistributional_quantumOperator (hb : IsOddSymplectic b) (ħ : ℝ)
    (hf : IsDistributional f) :
    IsDistributional (quantumOperator b ħ f) := by
  have hΔ : IsDistributional (laplacian b f) :=
    ⟨OddSymplectic.laplacian_mem hb hf.1, fun q l =>
      ⟨fun α hα => tendsto_laplacian hb hf.1 (fun l => (hf.2 q l).1 α hα) l,
        fun β hβ => tendsto_laplacian hb hf.1 (fun l => (hf.2 q l).2 β hβ) l⟩⟩
  rw [quantumOperator, ← Complex.coe_smul]
  exact (hΔ.smul _).add (isDistributional_abelianBoundaryOperator ħ hf)

/-- **The operator `ħ²Δ + Ω` takes states to states.** -/
theorem isState_quantumOperator (hb : IsOddSymplectic b) (ħ : ℝ)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hΨ : IsState Ψ) : IsState fun e => quantumOperator b ħ (Ψ e) := by
  refine ⟨fun e e' => ?_, fun e => isDistributional_quantumOperator hb ħ (hΨ.2 e)⟩
  simp only [hΨ.1 e e']
  rw [← Complex.coe_smul, ← Complex.coe_smul, quantumOperator_smul hb]

end FurtherNotions.BVBFV
