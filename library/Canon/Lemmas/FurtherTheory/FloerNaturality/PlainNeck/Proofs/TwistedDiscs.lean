/-
The discs of the twisted path of a long neck lie in the image of the split tuples.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ConfinedTuples
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.ConfinedDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckSource

/-!
# The discs of a twisted neck are confined

Where the domains of index at most one are bounded, the discs of the twisted path of every long neck
take values in the image of the map `Θ` from the split model: at the times at which they are split
this is a property of `Θ`, and in the squares about the crossings two points are inside the unit
circle, the others are near a crossing tuple, and the sum in the torus, holomorphic off the puncture
and of little area, stays near the cross.

## Main results

* `FurtherTheory.FloerNaturality.hasConfinedTwistedDiscs`: the discs are confined.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles

/-- The values of a disc are its ends and those of its strip form. -/
theorem eq_or_exists_stripForm_eq {X : Type*} [TopologicalSpace X] {T₀ T₁ : Set X} {a b : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk T₀ T₁ a b u) (ζ : closedBall (0 : ℂ) 1) :
    u ζ = a ∨ u ζ = b ∨ ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = u ζ := by
  rcases eq_or_ne (ζ : ℂ) Complex.I with hI | hI
  · exact Or.inr (Or.inl (hu.2.1 ζ hI))
  rcases eq_or_ne (ζ : ℂ) (-Complex.I) with hI' | hI'
  · exact Or.inl (hu.1 ζ hI')
  refine Or.inr (Or.inr ⟨Complex.equivRealProdCLM (HeegaardFloer.stripInv ζ),
    ⟨StripDisc.re_stripInv_mem ζ.2, mem_univ _⟩, ?_⟩)
  rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
    StripDisc.stripMap_stripInv hI hI', diskExtension, dif_pos ζ.2]

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **The discs of a twisted neck are confined**, between generators with bounded domains the
crossings of whose discs are those of the setup. -/
theorem hasConfinedTwistedDiscs (S : StabSetup D A J) (hk1 : D.k = 1) {G : Set D.Generator} {N : ℕ}
    (h : HasLowDomainBound D G N) (hcr : SeesCrossings S G) : HasConfinedTwistedDiscs S G := by
  intro B K χ O hχ hO hξ
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨r, -, -, hev⟩ := exists_eventually_isConfinedStrip S hk1 h hcr B K hχ O hO hξ
  filter_upwards [hev, eventually_all.2 fun k : Fin (N + 1) =>
    eventually_neck_bounds S h B K χ O k one_pos one_half_pos]
    with t ht hb c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 u hu
  have hfit : ∀ v : D.Generator, S.IsFit O t v.1 := fun v => Or.inl fun a ha h => by
    obtain ⟨ζ, hζ, rfl⟩ := h
    refine notMem_source_of_generator S v ha ((S.coord.coord 0).map_target ?_)
    rw [S.target, mem_ball_zero_iff]
    have := pow_le_one₀ (n := 5) hM.pos.le (by linarith [hM.lt_half])
    linarith [mem_closedBall_zero_iff.1 hζ]
  have hend : ∀ v : D.Generator, (modelGenerator hc hdis v).1 ∈ Θ.target := fun v =>
    hM.map_generator v ▸ Θ.map_source (IsNeckModel.sumTuple_mem_source S hM (hfit v))
  intro ζ
  rcases eq_or_exists_stripForm_eq hu.2.1 ζ with h' | h' | ⟨z, hz, h'⟩
  · exact h' ▸ hend x
  · exact h' ▸ hend y
  rw [← h']
  rcases ht c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 u hu z hz with ⟨h1, h2, -⟩ | ⟨Q, hQ, hzQ⟩
  · exact hM.mem_target_one _ h1 (crossNbhd_mono (by norm_num) h2)
  obtain ⟨W, L, hR, hbd⟩ := hQ.exists_region
  obtain ⟨q, hq, hnone⟩ := hQ.exists_notMem
  obtain ⟨k, hk, hmult⟩ := (h.isClassMultiplicity hM.isPath hx hy hμ hμ1 hu).2 S.index
  obtain ⟨-, ⟨F, hFc, hF, hFd⟩, -⟩ :=
    hb ⟨k, Nat.lt_succ_of_le hk⟩ c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 hmult u hu
  obtain ⟨-, ⟨E, hEf, -, hnd⟩, -⟩ := exists_strip_facts A' hM.isPath hu
  set e := Complex.equivRealProdCLM with he
  have hC := isNeckCoordinate_of_isNeckModel hM
  have hsub : ∀ w ∈ Q, e w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    prod_mono Ioo_subset_Icc_self Subset.rfl (hQ.mapsTo hw)
  have hJ : ∀ w ∈ interior Q, IsNeckStructure S.coord K χ t c β A'.metric (J w.re) (J' w.re) :=
    fun w hw => isNeckStructure_of_isNeckModel hM (hsub w (interior_subset hw)).1
  have hvc : ContinuousOn (stripForm u ∘ e) Q :=
    (StripDisc.continuousOn_stripForm u).comp e.continuous.continuousOn hsub
  have hv : ∀ w ∈ interior Q, SolvesAt (J' w.re) (stripForm u ∘ e) w := fun w hw =>
    solvesAt_stripForm_of_isNeckModel hM hu (hQ.mapsTo (interior_subset hw))
  have hzz : (stripForm u ∘ e) (e.symm z) = stripForm u z := by
    rw [Function.comp_apply, e.apply_symm_apply]
  rw [← hzz]
  refine hM.mem_target_two _ (hC.countP_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hzQ).1
    (hC.map_oldRetract_inside hbd hR hQ.isCompact hJ hvc hv hq hnone hzQ)
    (crossNbhd_mono (by norm_num) (hC.near_inside hbd hR hQ.isCompact hJ hvc hv hq hnone
      subset_union_right
      (fun w hw => hasHolomorphicSum_of_isNeckModel hM (hsub w (interior_subset hw)).1)
      ?_ (F := F ∘ e) (hFc.comp e.continuous.continuousOn hsub) (fun w hw => hF _ (hsub w hw))
      ((lintegral_abs_det_le hsub).trans_lt (hFd.trans_lt ?_)) hzQ))
  · refine (hEf.preimage e.injective.injOn).subset fun w hw => ?_
    by_contra hE
    exact hw.2 (hnd _ (hsub w (interior_subset hw.1)) hE)
  · rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [Real.pi_gt_three]

end FurtherTheory.FloerNaturality

end
