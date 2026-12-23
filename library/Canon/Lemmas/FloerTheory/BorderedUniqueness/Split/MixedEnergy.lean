/-
Discs for structures scaled by a function of the point of the disc.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter

/-!
# Discs for scaled structures

The part of a disc in a split piece solves, at the point `z`, the equation of a path of the data
scaled towards the complex structure by a number `c z` in `[0, 1]` given by the other part.  All
these structures are the complex one near the diagonal and are tamed with one constant, so such a
disc has no negative multiplicity and its energy is bounded by its multiplicities at the marked
points.

## Main results

* `FloerTheory.BorderedUniqueness.IsScaledDisc.nonneg`: the multiplicities are not negative.
* `FloerTheory.BorderedUniqueness.exists_energy_le_of_isScaledDisc`: the energy bound.
-/

open Set Metric HeegaardFloer FloerAnalysis FarFloer.Based
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram}

/-- The disc is smooth inside and solves, at the point `z`, the equation of the path `J` scaled
towards the complex structure by `c z ∈ [0, 1]`. -/
structure IsScaledDisc
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (c : ℂ → ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop where
  /-- The amount of scaling is a number of `[0, 1]`. -/
  mem_Icc : ∀ z ∈ ball (0 : ℂ) 1, c z ∈ Icc (0 : ℝ) 1
  /-- The disc is smooth inside. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1)
  /-- It solves the equation of the scaled structures. -/
  equation : ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) z Complex.I =
    Scaling.scaledPath (fun _ _ => c z) J (stripCoordinate z) (diskExtension u z)
      (planeDeriv (diskExtension u) z 1)

variable (A : AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {c : ℂ → ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- A scaled disc is holomorphic near the diagonal. -/
theorem IsScaledDisc.isHolomorphicIn (hu : IsScaledDisc J c u) (hJ : A.IsPath J) :
    Bubble.IsHolomorphicIn A.nearDiagonal u :=
  ⟨hu.contMDiffOn, fun z hz hzV => (hu.equation z hz).trans
    (Scaling.scaledPath_apply_of_eq (hJ.2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _
      hzV) _)⟩

/-- **Positivity.**  The class of a scaled disc has no negative multiplicity off the circles. -/
theorem IsScaledDisc.nonneg (hu : IsScaledDisc J c u) (hJ : A.IsPath J)
    {x y : SymmetricProductSpace D.Surface D.d}
    (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass _ _ x y) n) : 0 ≤ n := by
  obtain ⟨-, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  rw [offCurves, curveUnion, curveUnion, ← iUnion_union_distrib] at hp
  obtain ⟨z, hz, hzoff, hzn⟩ := exists_mem_marked_hasClassMultiplicity
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hp hn
  exact le_trans (Int.natCast_nonneg _) (Bubble.finite_and_ncard_preimage_le hV
    (fun k h => hzoff (mem_iUnion.2 ⟨k, Or.inl h⟩)) (fun k h => hzoff (mem_iUnion.2 ⟨k, Or.inr h⟩))
    (fun t ⟨j, hj⟩ => hBV ⟨t, ⟨j, hj ▸ hz⟩, rfl⟩) hzn hW rfl (hu.isHolomorphicIn A hJ)).2

/-- Where a scaled disc is not scaled, its strip form satisfies the equation of the path. -/
theorem IsScaledDisc.stripForm_equation (hu : IsScaledDisc J c u) (hJ : A.IsPath J) {q : ℝ × ℝ}
    (hq : q.1 ∈ Ioo (0 : ℝ) 1) (hone : c (stripMap (q.1 + q.2 * Complex.I)) = 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) q (1, 0) +
      J q.1 (stripForm u q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) q (0, 1)) = 0 := by
  obtain ⟨-, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  set L := Complex.equivRealProdCLM.symm with hL
  set w : ℂ := L q with hw
  have hs : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq
  have hre : w.re = q.1 := StripDisc.re_equivRealProdCLM_symm q
  have hw' : w = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
    simp [hw, hL, Complex.equivRealProdCLM_symm_apply]
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre.symm ▸ hq
  have hz : stripMap w ∈ ball (0 : ℂ) 1 := StripDisc.stripMap_mem_ball hwI
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) (stripMap w) :=
    (hu.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hJeq : Scaling.scaledPath (fun _ _ => c (stripMap w)) J q.1 (diskExtension u (stripMap w)) =
      J q.1 (diskExtension u (stripMap w)) := by
    rw [hw', hone]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 _ hs _ v)
      (Stab.isUnit_scaling hdiag hg hJ hs ⟨zero_le_one, le_rfl⟩ _).1
  have heq := hu.equation _ hz
  rw [StripDisc.stripCoordinate_stripMap hwI, hre, hJeq] at heq
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u ∘ stripMap) w :=
    hd.comp w
      ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt one_ne_zero).mdifferentiableAt
  have hLI := HeegaardFloer.mfderiv_comp_I_eq (hJ.1.1 _ hs _) hd
    (HeegaardFloer.hasDerivAt_stripMap hE) heq
  have hder : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) (stripForm u) q v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u ∘ stripMap) w (L v) := fun v => by
    rw [show stripForm u = (diskExtension u ∘ stripMap) ∘ L from funext (StripDisc.stripForm_eq u),
      mfderiv_comp q hd' L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      ContinuousLinearEquiv.fderiv]
    rfl
  have h10 : L ((1 : ℝ), (0 : ℝ)) = 1 := by simp [hL, Complex.equivRealProdCLM_symm_apply]
  have h01 : L ((0 : ℝ), (1 : ℝ)) = Complex.I := by simp [hL, Complex.equivRealProdCLM_symm_apply]
  rw [hder, hder, h10, h01, hLI, StripDisc.stripForm_eq]
  exact (congrArg₂ (· + ·) rfl (hJ.1.1 _ hs _ _)).trans (add_neg_cancel _)

/-- **The energy bound.**  One constant serves all the discs of finite energy scaled by any
functions: the energy is at most the constant times a bound of the multiplicities at the marked
points. -/
theorem exists_energy_le_of_isScaledDisc
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    (hJ : A.IsPath J) :
    ∃ C : ℝ≥0, ∀ (c : ℂ → ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsScaledDisc J c u → ∀ (x y : SymmetricProductSpace D.Surface D.d)
        (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u),
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ → ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass _ _ x y) n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨-, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC0, hC⟩ := Stab.exists_isTamedField_scaleToI G hV hdiag hg hJ
  obtain ⟨K, hK⟩ := exists_energy_le_of_counts (g := A.metric) G hg
  lift C to ℝ≥0 using hC0.le
  refine ⟨C * K, fun c u hu x y hW hfin M hM => ?_⟩
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → (SymmetricProductSpace.points (diskExtension u z)).Nodup := by
    intro z hz
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine nodup_points_of_notMem hdiag fun hzV => disjoint_left.1 hT hzV ?_
    rw [diskExtension, dif_pos hzb]
    rcases le_total 0 z.re with hre | hre
    · exact Or.inl (hW.2.2.1 ⟨z, hzb⟩ hz hre)
    · exact Or.inr (hW.2.2.2 ⟨z, hzb⟩ hz hre)
  have hN : IsChartNull (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k) :=
    isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)
  rw [ENNReal.coe_mul]
  refine hK A.nearDiagonal C
    (fun z => Scaling.scaledPath (fun _ _ => c z) J (stripCoordinate z)) (ball 0 1) _ isOpen_ball
    hu.contMDiffOn (fun z hz => ?_) hu.equation
    (finite_diagonalPreimage_of_nodup_sphere hV hdiag hbd hu.contMDiffOn
      (hu.isHolomorphicIn A hJ).equation).countable hfin _ hN
    (fun w hw => isCompact_setOf_mem_points hW hw) M fun w hw F ε hF hε => ?_
  · have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    exact ⟨hC _ hs _ (hu.mem_Icc z hz), fun q hq v =>
      Scaling.scaledPath_apply_of_eq (hJ.2.1 _ hs q hq) v⟩
  · exact hasClassMultiplicity_le (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hM hw
      ⟨u, hW, rfl, hasMultiplicity_sum_sign hW hw hF hε⟩

end FloerTheory.BorderedUniqueness

end
