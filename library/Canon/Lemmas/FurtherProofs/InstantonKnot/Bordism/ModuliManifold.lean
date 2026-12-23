/-
The moduli spaces of trajectories of the instanton complex are manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionAtlas
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectorySpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CoherentManifold

/-!
# The moduli spaces of trajectories as manifolds

The space of trajectories between two generators has charts, and the values of the trajectories at
the times and points are smooth in them.  So it is a smooth manifold whose charts are parametrised
pieces.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.exists_manifold`
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Lindelöf spaces are countable unions of compact sets if they are locally compact. -/
private theorem sigmaCompactSpace_of_lindelofSpace (X : Type*) [TopologicalSpace X]
    [LindelofSpace X] [WeaklyLocallyCompactSpace X] : SigmaCompactSpace X := by
  choose K hK hK' using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht, -, h⟩ := isLindelof_univ.elim_nhds_subcover K fun x _ => hK' x
  exact .of_countable (K '' t) (ht.image K) (forall_mem_image.2 fun x _ => hK x)
    (by rw [sUnion_image]; exact univ_subset_iff.1 h)

namespace FloerSlice

variable {N : FloerSlice} {η : ℤ} {d : OrientationData N.data} {o : N.datum.Signs} {k : ℕ}

/-- **The moduli spaces of trajectories are manifolds** whose charts are parametrised pieces. -/
theorem HasOfficialSigns.exists_manifold (ho : N.HasOfficialSigns η d o)
    (ho' : ∀ x, (o x).IsInvariant) (hk0 : k ≠ 0) (hk4 : k ≤ 4) (s t : N.datum.CriticalClass) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) Q)
      (_ : IsManifold (𝓡 k) ∞ Q) (_ : T2Space Q) (_ : SigmaCompactSpace Q)
      (F : Q → ℝ → FrameOneForm N.data.atlas)
      (v : Q → EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath N.data.atlas),
      BijOn F univ (d.trajectories (N.classEquiv s) (N.classEquiv t) k) ∧
        ∀ q, d.IsParametrisation (N.classEquiv s) (N.classEquiv t) (extChartAt (𝓡 k) q).target
          (F ∘ (extChartAt (𝓡 k) q).symm) (v q) fun _ => η ^ k * coordinateSign k := by
  obtain ⟨X, rfl, hX⟩ := exists_representative ho.isOnBundle s
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep t
  obtain ⟨Q, _, _, _, V, c, φ, v, h, hφ, hs⟩ :=
    SliceDatum.exists_trajectorySpace (X := X) (Y := Y) (by simp) N.isSmoothTerm_term hk0
      (N.isRegularUpTo.mono (show (k : ℤ) ≤ 4 by exact_mod_cast hk4)) (ho' _)
  have hp (q : Q) := isParametrisation_of_isPiece ho hX (h q).2.2.2
  choose s₀ hs₀ hc using fun q => (h q).2.2.1
  let F (q : Q) (τ : ℝ) : FrameOneForm N.data.atlas := N.connection (φ q (s₀ q) τ)
  have hF {q s} (hs : s ∈ V q) : F (c q s) = fun τ => N.connection (φ q s τ) := by
    show (fun τ => N.connection (φ (c q s) (s₀ (c q s)) τ)) = _
    rw [(hφ _ _ _ (hs₀ (c q s)) _ hs).2 (hc _)]
  have h1 (q : Q) (i) (s) (hs : s ∈ V q) :
      ContDiffAt ℝ ∞ (fun s => Official.evaluation N.data.atlas i (F (c q s))) s := by
    refine (Official.contDiffAt_evaluation (hp q) hs i).congr_of_eventuallyEq ?_
    filter_upwards [(h q).1.mem_nhds hs] with u hu
    exact congrArg _ (hF hu)
  have h2 (q : Q) (s) (hs : s ∈ V q) (w) (hw : ∀ i,
      fderiv ℝ (fun s => Official.evaluation N.data.atlas i (F (c q s))) s w = 0) : w = 0 := by
    refine Official.eq_zero_of_fderiv_evaluation (hp q) hs fun i => ?_
    rw [← hw i]
    refine congrArg (fun L : _ →L[ℝ] ℝ => L w) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [(h q).1.mem_nhds hs] with u hu
    exact (congrArg _ (hF hu)).symm
  obtain ⟨_, hm, he⟩ := Manifold.exists_isManifold_of_functions (X := Q)
    (f := fun i q => Official.evaluation N.data.atlas i (F q)) (fun q => (h q).1)
    (fun q => (h q).2.1) (fun q => (h q).2.2.1) h1 h2
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin k)) Q
  refine ⟨Q, inferInstance, inferInstance, hm, inferInstance,
    sigmaCompactSpace_of_lindelofSpace Q, F, fun q => fun s j => N.pairPath (v q s j), ⟨?_, ?_, ?_⟩,
    fun q => ?_⟩
  · intro q _
    exact ((hp q).2.2.2 _ (hs₀ q)).1
  · intro q _ q' _ e
    rw [← hc q, ← hc q']
    refine (hφ _ _ _ (hs₀ q) _ (hs₀ q')).1 (funext fun τ => ?_)
    obtain ⟨g, hg, h3⟩ := (h q).2.2.2.exists_isTrajectory (hs₀ q)
    obtain ⟨g', hg', h4⟩ := (h q').2.2.2.exists_isTrajectory (hs₀ q')
    exact eq_of_connection_eq (h3.isFlowLine.isConnectionPath.isConnection τ)
      (h4.isFlowLine.isConnectionPath.isConnection τ) (congrFun e τ)
  · intro B hB
    obtain ⟨Y', a, ha, hd, rfl⟩ := exists_trajectory ho.isOnBundle hX hB
    obtain ⟨q, s, hs', rfl⟩ := hs Y' a ha hd
    exact ⟨c q s, trivial, hF hs'⟩
  · rw [(he q).1]
    exact Official.isParametrisation_congr (hp q)
      (fun s hs => (congrArg F ((he q).2 hs)).trans (hF hs)) fun _ _ => rfl

end FloerSlice

end FurtherProofs.InstantonKnot
