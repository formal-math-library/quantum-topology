/-
Sections of class `L²_2` are limits of their cut-offs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Exhaustion
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets

/-!
# Cut-offs of smooth sections

A smooth section of class `L²_2` is the limit of smooth sections with compact support which are
equal to it on larger and larger compact sets.  The manifold has to have an exhaustion with bounded
first and second derivatives.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJet.exists_tendsto_testJet`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

/-- The product of a smooth section of class `L²_2` with a bounded function. -/
private theorem isSecondJet_smul {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) {θ : M → ℝ}
    (ha : (trivial T ℝ).IsBounded θ)
    (ha' : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient θ)) :
    F.IsSecondJet (pairSecondJets F.isParallelPairing_smul ha ha' J).1 fun x => θ x • w x :=
  hJ.pairSecondJet F.isParallelPairing_smul ha ha'

variable [BoundarylessManifold I M] [T2Space M]

/-- **Cut-offs** of a smooth section of class `L²_2` tend to it. -/
theorem IsSecondJet.exists_tendsto_testJet {τ : M → ℝ} (hτ : IsSecondExhaustion T τ)
    {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) : ∃ v : ℕ → F.testSections,
      Tendsto (fun m => F.testJet (v m)) atTop (𝓝 J) ∧
        ∀ K, IsCompact K → ∀ᶠ m in atTop, EqOn (v m).1 w K := by
  obtain ⟨θ, C, hθ, hc, hb, h1⟩ := hτ.exists_cutoffs
  have ha (m : ℕ) : (trivial T ℝ).IsBounded (θ m) := (isSmooth_trivial.2 (hθ m)).isBounded (hc m)
  have ha' (m : ℕ) : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient (θ m)) :=
    (isSmooth_gradient (isSmooth_trivial.2 (hθ m))).isBounded (hasCompactSupport_gradient (hc m))
  have h0 : (trivial T ℝ).gradient (fun _ => (1 : ℝ)) = 0 := funext fun x => by
    ext i
    exact (deriv_trivial i _ x).trans (frameDeriv_fun_const _ _ _ _)
  have hone : (trivial T ℝ).IsBounded fun _ => (1 : ℝ) :=
    ⟨isSmooth_trivial.2 contMDiff_const, 1, fun x => ⟨by simp, by simp [h0]⟩⟩
  have hone' : (trivial T ℝ).forms.IsBounded ((trivial T ℝ).gradient fun _ => (1 : ℝ)) := by
    rw [h0]
    exact isSmooth_zero.isBounded HasCompactSupport.zero
  have h2 : Tendsto (fun m => pairSecondJets F.isParallelPairing_smul (ha m) (ha' m) J) atTop
      (𝓝 (pairSecondJets F.isParallelPairing_smul hone hone' J)) :=
    tendsto_subtype_rng.2 (tendsto_pairSecondJet (LinearMap.lsmul ℝ V) ha ha' hone hone' hb
      (fun x => (h1 _ isCompact_singleton).mono fun m hm => hm x rfl) J.1)
  have h3 := isSecondJet_smul hJ hone hone'
  simp only [one_smul] at h3
  rw [h3.eq hJ] at h2
  refine ⟨fun m => ⟨fun x => θ m x • w x, hJ.fst.isSmooth.smul (hθ m), (hc m).smul_right⟩,
    h2.congr fun m => (isSecondJet_smul hJ (ha m) (ha' m)).eq (isSecondJet_testJet _),
    fun K hK => (h1 K hK).mono fun m hm x hx => ?_⟩
  exact (congrArg (· • w x) (hm x hx).self_of_nhds).trans (one_smul ℝ (w x))

end FurtherProofs.InstantonKnot.MetricBundle
