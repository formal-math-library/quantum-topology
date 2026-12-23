/-
Bounds of the forms which see a compact set, at the solutions of small dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ExistsRegularLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniformSliceBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LocalFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SlowCutoff

/-!
# Forms at the solutions of small dimension

A form which is smooth near all solutions and sees only a compact set is bounded at the solutions of
a small dimension, by norms in `L²` in which the points count less at larger times.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_isFormBound`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}

namespace QuaternionBundle.Ends

variable [I.Boundaryless] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {d : ℤ}

/-- **One bound for the constants of the estimates** at the solutions of a small dimension, after
gauge transformations. -/
theorem IsRegularUpTo.exists_isSliceBound (hW : W.IsRegularUpTo P d) (hd : d ≤ 7)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    ∃ C : ℝ≥0, ∀ x A, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d) →
      ∃ g ∈ F.gaugeGroup, P.IsSliceBound (F.gaugeTransform g A) C ∧
        ((), F.gaugeTransform g A) ∈ P.problem.solutions (W.ofDimension P.problem x d) := by
  have hK := hW.hasRegularLimits hE hE' hM hd
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  obtain ⟨C, hC⟩ := hK.exists_isSliceBound hR (fun k => (hW.isMorse k).isRegular)
    fun k => (hW.isMorse k).connectedSpace
  refine ⟨C, fun x A hA => ?_⟩
  obtain ⟨g, hg, hgA, -⟩ := hC A ⟨x, hA⟩
  exact ⟨g, hg, hgA, Problem.IsInvariant.mem_solutions hA
    ⟨(hK.isSolution ⟨x, hA⟩).isConnection.gaugeTransform hg, C, hgA.norm_le⟩ ⟨g, hg, rfl⟩⟩

/-- **Forms at the solutions of small dimension** have bounds in which points count less at larger
times. -/
theorem IsRegularUpTo.exists_isFormBound (hW : W.IsRegularUpTo P d) (hd : d ≤ 7)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {k : ℕ}
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.IsIntegrand (W.solutions P) Ω Ω') : ∃ B : ℝ≥0,
      P.IsFormBound {A | ∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)}
        (fun n => {x | W.time x ≤ n}) B Ω := by
  set U : ℕ → Set M := fun n => {x | W.time x ≤ n}
  by_contra! hB
  have h0 (n : ℕ) : ∃ A, ∃ b : Fin k → Unit × F.imaginaryForms.smoothSections,
      (∃ x, ((), A) ∈ P.problem.solutions (W.ofDimension P.problem x d)) ∧
        (∀ i, b i ∈ P.problem.tangentSpace ((), A)) ∧
          (∀ i, T.fadingNorm U (fun x => toForm ((b i).2.1 x)) ≤ 1) ∧
            n < ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ := by
    by_contra! h
    exact hB n (Perturbation.isFormBound_of_le_one fun A hA b hb hb1 => h A b hA hb hb1)
  choose A b hA hb hb1 hbn using h0
  obtain ⟨y, d', hd', B, hB, hAB⟩ := (hW.hasSmallLimits hE hE' hM hd hA).exists_limit
  obtain ⟨C, hC⟩ := (hW.mono hd').exists_isSliceBound (hd'.trans hd) hE hE' hM
  obtain ⟨g, hg, hgB, hgy⟩ := hC y B hB
  obtain ⟨χ, hχ⟩ := W.isEndSystem.exists_isSlowCutoff
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨𝒟, h𝒟, h𝒟', -, h𝒟B⟩ := hΩ.exists_isExtDeriv
  have hK := hW.hasRegularLimits hE hE' hM hd
  have hK' := (hW.mono hd').hasRegularLimits hE hE' hM (hd'.trans hd)
  have hA' (n : ℕ) := Perturbation.isSolution_iff.1 (hK.isSolution (hA n))
  have hbc (n : ℕ) (i : Fin k) : F.IsConnection fun x => toForm ((b n i).2.1 x) :=
    isConnection_toForm (MetricBundle.isJet_smoothJet (b n i).2).isSmooth
  have hT {L : Set M} (hL : IsCompact L) : ∃ R : ℕ, ∀ x ∈ L, W.time x ≤ R := by
    obtain ⟨R, hR⟩ := hL.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
    exact ⟨⌈R⌉₊, fun x hx => (hR (mem_image_of_mem _ hx)).trans (Nat.le_ceil R)⟩
  have hU {L : Set M} (hL : IsCompact L) : ∃ R : ℕ, L ⊆ U R := by
    obtain ⟨R, hR⟩ := hL.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
    exact ⟨⌈R⌉₊, fun x hx => (hR (mem_image_of_mem _ hx)).trans (Nat.le_ceil R)⟩
  have h1 (L : Set M) (hL : IsCompact L) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in hyperfilter ℕ,
      ∃ u ∈ F.gaugeGroup, ∀ x ∈ L, ‖F.gaugeTransform u (A n) x - F.gaugeTransform g B x‖ ≤ δ := by
    obtain ⟨R, hR⟩ := hU hL
    filter_upwards [hAB R δ hδ] with n ⟨u, hu, h⟩
    refine ⟨u * g, F.gaugeGroup.mul_mem hu hg, fun x hx => ?_⟩
    rw [gaugeTransform_mul hu hg, norm_gaugeTransform_sub_gaugeTransform (hg.2 x)]
    exact h x (hR hx)
  have h2 (L : Set M) (hL : IsCompact L) : ∃ C : ℝ≥0, ∀ᶠ n in hyperfilter ℕ, ∀ i,
      eLpNorm (fun x => toForm ((b n i).2.1 x)) 2 (T.volume.restrict L) ≤ C := by
    obtain ⟨R, hR⟩ := hU hL
    refine ⟨⟨Real.exp R, Real.exp_nonneg _⟩, .of_forall fun n i => ?_⟩
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hR le_rfl)).trans
      ((T.eLpNorm_le_fadingNorm U _ R).trans ((mul_le_of_le_one_right' (hb1 n i)).trans_eq ?_))
    exact ENNReal.ofReal_eq_coe_nnreal _
  have h3 (n : ℕ) (i : Fin k) (x : M) : F.deformation (A n) (fun x => toForm ((b n i).2.1 x)) x +
      P.deriv (A n) (fun x => toForm ((b n i).2.1 x)) x = 0 := by
    obtain ⟨z, hz⟩ := hA n
    obtain ⟨L, hL, -⟩ := hz.2.2
    exact Perturbation.deformation_add_deriv_eq_zero hL hz.1.isField.1 hz.1.isField.2
      (F.imaginaryForms.isEmbedded hS) (hb n i) x
  obtain ⟨C', hC'⟩ := hgB.exists_eventually_enorm_le hE hχ W.isEndSystem.isExhaustion
    (hK'.isSolution ⟨y, hgy⟩) (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
    (fun n => (hA' n).1) (fun L _ => .of_forall fun n x _ => congrFun (hA' n).2 x) h1 hbc
    (fun n i => (eLpNorm_toForm_smoothSection _).trans_ne enorm_ne_top) h2
    (fun L _ => .of_forall fun n i x _ => h3 n i x) h𝒟 h𝒟' (h𝒟B _ ⟨y, hgy.1, hgy.2.1⟩)
  obtain ⟨n, hn, hn'⟩ := (hC'.and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop ⌈C'⌉₊))).exists
  refine (hbn n).not_ge (hn.trans ?_)
  exact_mod_cast (Nat.le_ceil C').trans (Nat.cast_le.2 hn')

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
