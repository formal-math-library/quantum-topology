/-
Almost all values of a condition on the solutions over an orbifold are regular.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ConditionFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.PositiveCharts

/-!
# Regular values of conditions over orbifolds

The solutions of a regular equation with given limits have smooth parametrisations.  A condition is
of class `C²` in them.  By the theorem of Morse and Sard almost all of its values are regular, if
there are not too many dimensions, and so are the solutions with these values of the condition.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsRegularUpTo.ae_isRegularTo`: the solutions
  with a generic value of a condition are regular.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Function Filter Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {f : (M → FormSpace) → Φ} (hf : F.theory.IsCondition fun (_ : Unit) A => f A)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The linearised problem without a condition. -/
private theorem isLinearization_fst {C : Unit → (M → FormSpace) → Φ} {z : Unit × (M → FormSpace)}
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : ((P.family Unit).problem C).IsLinearization z L) :
    P.problem.IsLinearization z
      ((ContinuousLinearMap.fst ℝ (Lp (ImaginaryForm 4) 2 T.volume) Φ ∘L L).prod 0) :=
  fun l J w hJ => ⟨(hL l J w hJ).1, hasDerivAt_const (0 : ℝ) ()⟩

include hf in
omit [SigmaCompactSpace M] in
/-- The solutions with a regular value of a condition are regular. -/
private theorem surjective_of_isSmoothChart {K : Set (Unit × (M → FormSpace))}
    [P.problem.IsInvariant K] {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}
    (hγ : Problem.IsSmoothChart (P := P.problem) (k := k) V γ) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ V) (h : P.IsRegularPoint k (γ s).field) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hsf : Surjective (fderiv ℝ (fun u => f (γ u).field) s)) {c : Φ}
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : ((P.family Unit).problem fun _ A => f A - c).IsLinearization ((), (γ s).field) L) :
    Surjective L := by
  have hA : F.theory.IsField (γ s).field := (γ s).isSolution.isField
  have hb := h.isFrameAt hA hC
  obtain ⟨L₀, hL₀, -, -, hs₀⟩ := h
  obtain rfl := hL₀.eq (isLinearization_fst hL)
  rintro ⟨a, b⟩
  obtain ⟨y, hy⟩ := hs₀ (a, ())
  obtain ⟨v, hv⟩ := hsf (b - (L y).2)
  obtain ⟨ξ, hξ, hξ0, h2⟩ := hγ.exists_gaugePart s hs v
  set u : Unit × F.imaginaryForms.smoothSections :=
    ∑ i, Problem.transition γ s v i • P.problem.frameAt ((), (γ s).field) k i
  have h3 : u ∈ P.problem.tangentSpace ((), (γ s).field) := hb.span_eq ▸
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h4 : (L (0, F.imaginaryForms.smoothJet u.2)).1 = 0 := by
    have h4 : P.problem.linearization ((), (γ s).field) (0, F.imaginaryForms.smoothJet u.2) = 0 :=
      h3
    rw [hL₀.linearization_eq] at h4
    exact congrArg Prod.fst h4
  have h5 : (L (0, F.imaginaryForms.smoothJet u.2)).2 =
      fderiv ℝ (fun u => f (γ u).field - c) s v := by
    refine hL.snd_apply_eq_fderiv (hf.comp (f := fun p => p.2 - c) (by fun_prop)) hγ.isOpen
      hγ.isSmoothFamily (fun u _ => (γ u).isSolution.isField) hs
      (MetricBundle.isJet_smoothJet u.2) hξ hξ0 fun x => ?_
    have h5 := congrFun (congrArg Prod.snd h2) x
    simp only [← map_smul, ← map_sum] at h5
    exact h5
  rw [fderiv_sub_const, hv] at h5
  exact ⟨_, (L.map_add y (0, F.imaginaryForms.smoothJet u.2)).trans
    (Prod.ext ((congrArg₂ (· + ·) (congrArg Prod.fst hy) h4).trans (add_zero a))
      ((congrArg (_ + ·) h5).trans (add_sub_cancel _ b)))⟩

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass} (hP : P.IsSmoothTerm)
  (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  [FiniteDimensional ℝ Φ] [MeasurableSpace Φ] [BorelSpace Φ] (μ : Measure Φ) [μ.IsAddHaarMeasure]
include hf hP hE hM

/-- The solutions of dimension `k` with a generic value of a condition are regular. -/
private theorem ae_surjective {k : ℕ} (hW : W.IsRegularUpTo P k) (hk : k < finrank ℝ Φ + 2) :
    ∀ᵐ c ∂μ, ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k), f z.field = c →
      ∀ L, ((P.family Unit).problem fun _ A => f A - c).IsLinearization ((), z.field) L →
        Surjective L := by
  have := W.lindelofSpace_orbitSpace (P := P.problem) (K := W.ofDimension P.problem x k)
    fun z hz => hz.1
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  choose r hr γ hγ0 hγ _ using hW.exists_isSmoothChart hP hE hM (x := x)
  let ζ (q : OrbitSpace F.boundedGaugeGroup
    (P.problem.SolutionSpace (W.ofDimension P.problem x k))) := q.exists_mk_eq.choose
  obtain ⟨t, ht, -, hcov⟩ := isLindelof_univ.elim_nhds_subcover (fun q =>
    (fun s => (OrbitSpace.mk (γ (ζ q) s) : OrbitSpace F.boundedGaugeGroup _)) '' ball 0 (r (ζ q)))
    fun q _ => mem_of_superset ((hγ (ζ q)).toIsOrbitChart.isOpenEmbedding.isOpen_range.mem_nhds
      ⟨⟨0, mem_ball_self (hr _)⟩, (hγ0 _).trans q.exists_mk_eq.choose_spec⟩)
        (range_subset_iff.2 fun s => ⟨_, s.2, rfl⟩)
  have h1 (q) : μ ((fun s => f (γ (ζ q) s).field) '' {s | s ∈ ball 0 (r (ζ q)) ∧
      ¬Surjective (fderiv ℝ (fun s => f (γ (ζ q) s).field) s)}) = 0 :=
    FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ one_le_two (by simpa)
      isOpen_ball (hf.contDiffOn isOpen_ball (hγ _).isSmoothFamily
        (fun u _ => (γ _ u).isSolution.isField) ())
  filter_upwards [(ae_ball_iff ht).2 fun q _ => compl_mem_ae_iff.2 (h1 q)] with c hc z hz L hL
  obtain ⟨q, hq, s, hs, h2⟩ := mem_iUnion₂.1 (hcov (mem_univ (OrbitSpace.mk z)))
  obtain ⟨-, h3⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 h2)
  have hy : F.theory.IsField (γ (ζ q) s).field := (γ (ζ q) s).isSolution.isField
  have hz' : F.theory.IsField z.field := z.isSolution.isField
  have h4 : f (γ (ζ q) s).field = c := (hf.eq_of_isGaugeEquivalent () hy h3).trans hz
  have h5 : Surjective (fderiv ℝ (fun s => f (γ (ζ q) s).field) s) :=
    not_not.1 fun h => hc q hq ⟨s, ⟨hs, h⟩, h4⟩
  have hQ := (P.family Unit).isGaugeInvariant_problem
    (hf.comp (f := fun p => p.2 - c) (by fun_prop))
  obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup hz' hy (.symm h3)
  have h6 := hL.gaugeTransform hQ hz' g⁻¹
  rw [show (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 from funext fun x => inv_inv _, hg] at h6
  have h7 := surjective_of_isSmoothChart hf (hγ _) hs (hW.isRegularPoint le_rfl _)
    (F.imaginaryForms.isEmbedded hC) h5 h6
  exact (EquivLike.surjective_comp (Problem.conjugateVariation Unit g⁻¹).symm _).1
    ((EquivLike.comp_surjective _ (Problem.conjugateValue Φ (g⁻¹).1)).1 h7)

/-- **Almost all values of a condition are regular.** -/
theorem IsRegularUpTo.ae_isRegularTo {d : ℤ} (hW : W.IsRegularUpTo P d)
    (hd : d < finrank ℝ Φ + 2) (x : ∀ k, (N k).CriticalClass) :
    ∀ᵐ c ∂μ, ((P.family Unit).problem fun _ A => f A - c).IsRegularTo
      {z | z.2 ∈ W.withLimits x} (d - finrank ℝ Φ) := by
  have h1 : ∀ᵐ c ∂μ, ∀ k : ℕ, k ≤ d →
      ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k), f z.field = c →
        ∀ L, ((P.family Unit).problem fun _ A => f A - c).IsLinearization ((), z.field) L →
          Surjective L := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : k ≤ d
    · exact (ae_surjective hf hP hE hM μ (hW.mono hk) (by omega)).mono fun c hc _ => hc
    · exact .of_forall fun c h => absurd h hk
  filter_upwards [h1] with c hc z hz L hL hF hi
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hN (k : κ) := (hW.isMorse k).isRegular
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hz.2
  obtain ⟨K, hK⟩ := W.exists_norm_le hA₀ h
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have h2 := W.hasDimension_of_memLp (P := P.family Unit) hW.isCylindrical.isAdapted hN hA₀ h
    ⟨K, hK⟩ hC hz.1.isField hn (fun l => hW.isCylindrical.isStraight z.1 l)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (hz.1.equation_eq_zero ▸ .zero)
  obtain ⟨L', hL', -, h3⟩ := W.hasDimension_of_memLp (P := P.family Unit)
    hW.isCylindrical.isAdapted hN hA₀ h ⟨K, hK⟩ hC hz.1.isField hn
    (fun l => hW.isCylindrical.isStraight z.1 l) (hf.comp (f := fun p => p.2 - c) (by fun_prop))
    (hz.1.equation_eq_zero ▸ .zero)
  obtain rfl := hL'.eq hL
  rw [finrank_zero_of_subsingleton (R := ℝ) (M := Unit), Nat.cast_zero, add_zero] at h2 h3
  rw [sub_zero] at h2
  have h4 : z ∈ P.problem.solutions {z | z.2 ∈ W.withLimits x} :=
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2⟩
  have h5 := h3.symm.trans_le hi
  have h6 := (hW.isRegularTo x).nonneg h4 h2 (by linarith)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h6
  exact hc k (by linarith) ⟨z, h4.1, hz.2, hk ▸ h2⟩ (sub_eq_zero.1 hz.1.condition_eq_zero) L' hL

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
