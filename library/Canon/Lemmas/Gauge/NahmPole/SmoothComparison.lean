/-
At a Nahm pole the coefficients are smooth up to a term that vanishes at the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.ClosePole
import Canon.Lemmas.Gauge.NahmPole.ModelledFields
import Canon.Lemmas.Gauge.NahmPole.SamePole

/-!
# Comparison with an operator with smooth coefficients

The linearised operator `y L` at a Nahm pole is elliptic uniformly degenerate, but its coefficient
of order zero need not be differentiable at the boundary.  It is the sum of such an operator with
smooth coefficients, namely `y L` at other fields with the same pole, and of a term of order zero
that vanishes at the boundary.

## Main result

* `KapustinWitten.exists_smooth_comparison`: the comparison of the operators.
-/

open Set ComparisonTheorems.IteratedEdge FurtherTheorems.NahmPole
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **At a Nahm pole `y L` has smooth coefficients up to a term that vanishes at the boundary.**
For fields `F` with a Nahm pole on a compact manifold there are fields `F₁` with the same pole at
which `y L` is elliptic uniformly degenerate with all coefficients smooth up to `y = 0`, such that
`y L` at `F` is `y L` at `F₁` plus a term of order zero that is continuous up to `y = 0` and
vanishes there.  Both operators have the same indicial roots and elliptic weights. -/
theorem exists_smooth_comparison [CompactSpace W] [T2Space W]
    (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
    {t : Fin 3 → Matrix n n ℂ} {F : Fields P} (hpole : IsNahmPole g o t F) :
    ∃ F₁ : Fields P, IsNahmPole g o t F₁ ∧
      IsEllipticUniformlyDegenerate P o (scaledLinearization g F₁) ∞ ∧
      (∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        ∃ c : Coord → fieldValues G →L[ℝ] equationValues G, ContinuousOn c (domain φ) ∧
          (∀ z ∈ domain φ, z 3 = 0 → c z = 0) ∧
          ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → scaledLinearization g F φ i u z =
            scaledLinearization g F₁ φ i u z + c z (u z)) ∧
      (∀ x lam, IsIndicialRoot P o (scaledLinearization g F) x lam ↔
        IsIndicialRoot P o (scaledLinearization g F₁) x lam) ∧
      ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam ↔
        IsEllipticWeight P o (scaledLinearization g F₁) lam := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  have hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX Y hY =>
    Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed (hspan X hX) (hspan Y hY))
  obtain ⟨ε, hε, hb, hkeep⟩ := hpole.exists_isPoleGauge
  obtain ⟨F₁, hclose, hext⟩ := exists_extendsNear hspan isClosed_empty
    (IsNahmClose.refl (g := g) (o := o) (t := t) (F := F) (ε := ε)) fun x hx => by
      obtain ⟨ψ, j, u, v, e, hxψ, hgauge⟩ := hb x hx
      obtain ⟨⟨hψ, -, hj⟩, ⟨hu, hv, huv⟩, ⟨he, -⟩, -⟩ := id hgauge
      have hsm := fun S (hS : S ⊆ domain ψ) => ScaledExtends.modelFields contDiff_id hS hu hv he
        (ScaledExtends.pole t S).1 (ScaledExtends.pole t S).2
      refine ⟨ψ, j, _, _, ⟨hxψ, hψ.1, hj⟩, fun z hz hy => modelFields_mem hG hv huv e
        (fun z _ => pole_mem hpole.1.1 z) hz hy, hsm _ inter_subset_left,
        .inl ⟨notMem_empty x, hsm _ subset_rfl⟩, fun F' F'' χ hχ hs hb hF' =>
          hF'.blend hε hgauge hχ hs (hb.congr fun z _ _ => ⟨funext fun μ => ?_,
            funext fun μ => ?_⟩)⟩
      · simp [modelConnection]
      · simp only [modelHiggs]
        rw [← smul_mul_assoc, ← mul_smul_comm]
        refine congrArg (u z * · * v z) ?_
        induction μ using Fin.lastCases with
        | last => simp only [Fin.snoc_last, show (3 : Fin 4) = Fin.last 3 from rfl, smul_zero]
        | cast b => simp only [Fin.snoc_castSucc, Finset.smul_sum, smul_comm (z 3)⁻¹]
  refine ⟨F₁, hkeep F₁ hclose, fun φ hφ i hi => (hasExtension_of_extendsNear (𝒮 := .plain W) hφ.1 hi
    fun p _ hp => (hext p hp).1 (notMem_empty p)).exists_uniformlyDegenerate le_rfl hlie hφ hi,
    scaledLinearization_comparison hlie hε hclose.isClose⟩

end KapustinWitten

end
