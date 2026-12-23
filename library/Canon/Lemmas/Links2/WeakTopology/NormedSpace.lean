/-
The weak topology on the differentiable maps between normed spaces.
-/
import Canon.Published2.WeakTopology
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The weak topology on the differentiable maps between normed spaces

The weak topology is that of uniform convergence on compact sets of all derivatives up to the given
order. So a family of maps on a finite-dimensional space is continuous if and only if these
derivatives depend continuously on the parameter and the point together.

## Main results

* `Published2.WeakTopology.eq_iInf_induced`: the weak topology by the compact-open topologies.
* `Published2.WeakTopology.tendsto_iff`: convergence.
* `Published2.WeakTopology.continuous_iff`: continuous families.
* `Published2.WeakTopology.continuous_one_iff`: continuous families of `C¹` maps.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.WeakTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞} {k : ℕ}

theorem contDiff (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : ContDiff ℝ r f :=
  f.contMDiff.contDiff

/-- The derivative of order `k` of a `C^r` map, for `k ≤ r`, as a continuous map. -/
def derivative (hk : k ≤ r) (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : C(E, E [×k]→L[ℝ] F) :=
  ⟨iteratedFDeriv ℝ k f, (contDiff f).continuous_iteratedFDeriv (by exact_mod_cast hk)⟩

/-- The maps whose derivatives of order at most `k` are near those of `f` on `K`. -/
def near (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) (K : Set E) (k : ℕ) (ε : ℝ) :
    Set C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
  {g | ∀ z ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j g z - iteratedFDeriv ℝ j f z‖ < ε}

theorem weakTopology_eq : weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r =
    .generateFrom {S | ∃ (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) (K : Set E) (k : ℕ) (ε : ℝ),
      IsCompact K ∧ k ≤ r ∧ 0 < ε ∧ S = near f K k ε} := by
  refine congrArg _ (Set.ext fun S => ?_)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
    subset_univ, mapsTo_univ, true_and, mem_ofPred_eq, iteratedFDerivWithin_univ]
  exact ⟨fun ⟨f, _, _, K, k, ε, hK, hk, hε, h⟩ => ⟨f, K, k, ε, hK, hk, hε, h⟩,
    fun ⟨f, K, k, ε, hK, hk, hε, h⟩ => ⟨f, 0, 0, K, k, ε, hK, hk, hε, h⟩⟩

theorem isOpen_near (f : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) {K : Set E} (hK : IsCompact K) (hk : k ≤ r)
    {ε : ℝ} (hε : 0 < ε) : IsOpen[weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r] (near f K k ε) := by
  rw [weakTopology_eq]
  exact .basic _ ⟨f, K, k, ε, hK, hk, hε, rfl⟩

/-- The derivatives depend continuously on the map, for uniform convergence on compact sets. -/
theorem continuous_derivative (hk : k ≤ r) :
    Continuous[weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r, _] (derivative (E := E) (F := F) hk) := by
  let := weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r
  refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU =>
    isOpen_iff_forall_mem_open.2 fun f hf => ?_
  obtain ⟨ε, hε, h⟩ := (hK.image (derivative hk f).continuous).exists_thickening_subset_open hU
    hf.image_subset
  refine ⟨near f K k ε, fun g hg z hz => h ?_, isOpen_near f hK hk hε,
    fun z _ j _ => by simpa using hε⟩
  exact mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ hz, (dist_eq_norm _ _).trans_lt (hg z hz k le_rfl)⟩

/-- **The weak topology is the topology of uniform convergence on compact sets** of the derivatives
up to the order `r`. -/
theorem eq_iInf_induced : weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r =
    ⨅ (k : ℕ) (hk : k ≤ r), .induced (derivative (E := E) (F := F) hk) inferInstance := by
  refine le_antisymm (le_iInf₂ fun k hk => (continuous_derivative hk).le_induced) ?_
  rw [weakTopology_eq]
  refine le_generateFrom ?_
  rintro _ ⟨f, K, k, ε, hK, hk, hε, rfl⟩
  have hj : ∀ j : Fin (k + 1), ((j : ℕ) : ℕ∞) ≤ r := fun j =>
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 j.2)).trans hk
  have e : near f K k ε = ⋂ j : Fin (k + 1), {g | MapsTo
      ((derivative (hj j) g - derivative (hj j) f : C(E, E [×j]→L[ℝ] F)) : E → E [×j]→L[ℝ] F) K
        (ball 0 ε)} := by
    ext g
    simp only [mem_iInter]
    exact ⟨fun h j z hz => mem_ball_zero_iff.2 (h z hz j (Nat.lt_succ_iff.1 j.2)),
      fun h z hz j hj => mem_ball_zero_iff.1 (h ⟨j, Nat.lt_succ_iff.2 hj⟩ hz)⟩
  rw [e]
  let : TopologicalSpace C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
    ⨅ (k : ℕ) (hk : k ≤ r), .induced (derivative (E := E) (F := F) hk) inferInstance
  refine isOpen_iInter_of_finite fun j => ?_
  have hc : Continuous (derivative (E := E) (F := F) (hj j)) :=
    continuous_iff_le_induced.2 (iInf₂_le (j : ℕ) (hj j))
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_ball).preimage (hc.sub continuous_const)

/-- **Convergence** for the weak topology is uniform convergence on compact sets of the derivatives
up to the order `r`. -/
theorem tendsto_iff {ι : Type*} {p : Filter ι} (f : ι → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯)
    (g : C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Filter.Tendsto f p (@nhds _ (weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r) g) ↔
      ∀ k : ℕ, k ≤ r → ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k g) p K := by
  rw [eq_iInf_induced]
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  exact forall₂_congr fun k hk => ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

variable {T : Type*} [TopologicalSpace T] [LocallyCompactSpace E]

/-- **Continuous families**: a family of `C^r` maps on a space of finite dimension is continuous for
the weak topology if and only if its derivatives up to the order `r` are continuous in the parameter
and the point together. -/
theorem continuous_iff (f : T → C^r⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Continuous[_, weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F r] f ↔
      ∀ k : ℕ, k ≤ r → Continuous fun q : T × E => iteratedFDeriv ℝ k (f q.1) q.2 := by
  rw [eq_iInf_induced]
  exact continuous_iInf_rng.trans <| forall_congr' fun k => continuous_iInf_rng.trans <|
    forall_congr' fun hk => continuous_induced_rng.trans
      ⟨fun h => ContinuousMap.continuous_uncurry_of_continuous ⟨_, h⟩,
        fun h => ContinuousMap.continuous_of_continuous_uncurry _ h⟩

/-- **Continuous families of `C¹` maps**: the maps and their first derivatives are continuous in the
parameter and the point together. -/
theorem continuous_one_iff (f : T → C^(1 : ℕ∞)⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) :
    Continuous[_, weakTopology 𝓘(ℝ, E) E 𝓘(ℝ, F) F 1] f ↔
      Continuous (fun q : T × E => f q.1 q.2) ∧
        Continuous fun q : T × E => fderiv ℝ (f q.1) q.2 := by
  have h0 : Continuous (fun q : T × E => iteratedFDeriv ℝ 0 (f q.1) q.2) ↔
      Continuous fun q : T × E => f q.1 q.2 := by
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.comp_continuous_iff
  have h1 : Continuous (fun q : T × E => iteratedFDeriv ℝ 1 (f q.1) q.2) ↔
      Continuous fun q : T × E => fderiv ℝ (f q.1) q.2 := by
    rw [← (continuousMultilinearCurryFin1 ℝ E F).symm.comp_continuous_iff]
    refine iff_of_eq (congrArg _ (funext fun q => ContinuousMultilinearMap.ext fun m => ?_))
    rw [iteratedFDeriv_one_apply]
    rfl
  rw [continuous_iff, ← h0, ← h1]
  refine ⟨fun h => ⟨h 0 zero_le_one, h 1 le_rfl⟩, fun h k hk => ?_⟩
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.cast_le_one.1 hk)
  exacts [h.1, h.2]

end Published2.WeakTopology

end
