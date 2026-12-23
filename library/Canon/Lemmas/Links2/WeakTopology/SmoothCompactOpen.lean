/-
The weak topology on smooth maps and the smooth compact-open topology.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.SmoothCompactOpen
import Canon.Published2.WeakTopology

/-!
# The weak topology and the smooth compact-open topology

The weak topology on the smooth maps between two manifolds, which is defined with their preferred
charts, is the smooth compact-open topology, which is defined with all charts of their atlases.

## Main results

* `Published2.WeakTopology.eq_induced_smoothCompactOpen`
-/

open Set Topology TopologicalSpace SmoothMfld
open scoped Manifold ContDiff

noncomputable section

namespace Published2.WeakTopology

variable {n : ℕ}

/-- The points of the manifold `M`, with the preferred charts of `M` as the only charts. -/
def Preferred (M : SmoothMfld n) : Type := M.carrier

namespace Preferred

variable (M N : SmoothMfld n)

instance : TopologicalSpace (Preferred M) := M.str

instance : T2Space (Preferred M) := M.t2

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Preferred M) where
  atlas := range M.charted.chartAt
  chartAt := M.charted.chartAt
  mem_chart_source := M.charted.mem_chart_source
  chart_mem_atlas x := mem_range_self x

instance : IsManifold (𝓡 n) ∞ (Preferred M) where
  compatible := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact M.smooth.compatible (M.charted.chart_mem_atlas x) (M.charted.chart_mem_atlas y)

/-- The identity, as a diffeomorphism to the manifold with all its charts. -/
def toMfld : Preferred M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M.carrier where
  toEquiv := .refl M.carrier
  contMDiff_toFun := fun x =>
    have h := contMDiff_id (I := 𝓡 n) (M := M.carrier) (n := ∞) x
    ⟨h.1, h.2⟩
  contMDiff_invFun := fun x =>
    have h := contMDiff_id (I := 𝓡 n) (M := M.carrier) (n := ∞) x
    ⟨h.1, h.2⟩

/-- The manifold with its preferred charts as the only charts. -/
def mfld : SmoothMfld n where
  carrier := Preferred M
  isFinitary := by
    obtain ⟨ι, h, U, hU, hS⟩ := M.isFinitary
    refine ⟨ι, h, U, hU, fun S h1 h2 => (hS S h1 h2).map fun Φ => .trans ?_ Φ⟩
    exact {
      toEquiv := .refl (S.inf U : Opens M.carrier)
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2
        ((toMfld M).contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2
        ((toMfld M).symm.contMDiff.comp contMDiff_subtype_val) }

end Preferred

/-- The derivatives in preferred charts of a map between manifolds without boundary. -/
theorem iteratedFDerivWithin_extChartAt {M N : SmoothMfld n} (g : M.carrier → N.carrier)
    {x z : M.carrier} (y : N.carrier) (hz : z ∈ (M.charted.chartAt x).source) (j : ℕ) :
    iteratedFDerivWithin ℝ j (extChartAt (𝓡 n) y ∘ g ∘ (extChartAt (𝓡 n) x).symm)
        (extChartAt (𝓡 n) x).target (extChartAt (𝓡 n) x z) =
      iteratedFDeriv ℝ j (N.charted.chartAt y ∘ g ∘ (M.charted.chartAt x).symm)
        (M.charted.chartAt x z) := by
  have h : (extChartAt (𝓡 n) x).target = (M.charted.chartAt x).target := by simp [mfld_simps]
  rw [h, iteratedFDerivWithin_of_isOpen _ (M.charted.chartAt x).open_target]
  · simp [mfld_simps]
  · simpa [mfld_simps] using (M.charted.chartAt x).map_source hz

/-- The sets that generate the weak topology, written with charts of manifolds without boundary. -/
theorem near_eq {M N : SmoothMfld n} (f : M.carrier → N.carrier) {x : M.carrier} (y : N.carrier)
    {K : Set M.carrier} (hK : K ⊆ (M.charted.chartAt x).source) (k : ℕ) (ε : ℝ)
    (g : M.carrier → N.carrier) :
    (MapsTo g K (extChartAt (𝓡 n) y).source ∧ ∀ z ∈ K, ∀ j ≤ k,
      ‖iteratedFDerivWithin ℝ j (extChartAt (𝓡 n) y ∘ g ∘ (extChartAt (𝓡 n) x).symm)
          (extChartAt (𝓡 n) x).target (extChartAt (𝓡 n) x z) -
        iteratedFDerivWithin ℝ j (extChartAt (𝓡 n) y ∘ f ∘ (extChartAt (𝓡 n) x).symm)
          (extChartAt (𝓡 n) x).target (extChartAt (𝓡 n) x z)‖ < ε) ↔
    MapsTo g K (N.charted.chartAt y).source ∧ ∀ z ∈ K, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (N.charted.chartAt y ∘ g ∘ (M.charted.chartAt x).symm)
          (M.charted.chartAt x z) -
        iteratedFDeriv ℝ j (N.charted.chartAt y ∘ f ∘ (M.charted.chartAt x).symm)
          (M.charted.chartAt x z)‖ < ε := by
  rw [extChartAt_source]
  refine and_congr_right fun _ => forall₂_congr fun z hz => forall₂_congr fun j _ => ?_
  rw [iteratedFDerivWithin_extChartAt g y (hK hz), iteratedFDerivWithin_extChartAt f y (hK hz)]

/-- The smooth compact-open topology for the preferred charts is coarser than the weak topology. -/
theorem continuous_preferred (M N : SmoothMfld n) :
    Continuous[weakTopology (𝓡 n) M.carrier (𝓡 n) N.carrier ⊤, smoothCompactOpen (Preferred.mfld M)
      (Preferred.mfld N)] fun f => (Preferred.toMfld N).symm ∘ f ∘ Preferred.toMfld M := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨f, _, _, K, k, ε, hf, ⟨x, rfl⟩, ⟨y, rfl⟩, hK, hKx, hfK, hε, rfl⟩
  refine isOpen_generateFrom_of_mem ⟨⟨Preferred.toMfld N ∘ f ∘ (Preferred.toMfld M).symm,
    (Preferred.toMfld N).contMDiff.comp (hf.comp (Preferred.toMfld M).symm.contMDiff)⟩, x, y, K, k,
    ε, hK, (extChartAt_source (I := 𝓡 n) x).symm ▸ hKx, (extChartAt_source (I := 𝓡 n) y).symm ▸ hfK,
    le_top, hε, ?_⟩
  ext g
  exact (near_eq (M := M) (N := N) f y hKx k ε g).symm

/-- **The weak topology on smooth maps** is the smooth compact-open topology. -/
theorem eq_induced_smoothCompactOpen (M N : SmoothMfld n) :
    weakTopology (𝓡 n) M.carrier (𝓡 n) N.carrier ⊤ =
      .induced (fun f => (f : M.carrier → N.carrier)) (smoothCompactOpen M N) := by
  refine le_antisymm (continuous_iff_le_induced.1 ?_) (le_generateFrom ?_)
  · let := weakTopology (𝓡 n) M.carrier (𝓡 n) N.carrier ⊤
    have h (f : C^(⊤ : ℕ∞)⟮𝓡 n, M.carrier; 𝓡 n, N.carrier⟯) :=
      (Preferred.toMfld N).symm.contMDiff.comp (f.contMDiff.comp (Preferred.toMfld M).contMDiff)
    have h1 := continuous_comp_of_contMDiff (M := Preferred.mfld M) (N := Preferred.mfld N) (P := N)
      (continuous_preferred M N) (@continuous_const _ _ _ (smoothCompactOpen (Preferred.mfld N) N)
        (Preferred.toMfld N)) h fun _ => (Preferred.toMfld N).contMDiff
    exact continuous_comp_of_contMDiff (M := M) (N := Preferred.mfld M) (P := N)
      (@continuous_const _ _ _ (smoothCompactOpen M (Preferred.mfld M)) (Preferred.toMfld M).symm)
      h1 (fun _ => (Preferred.toMfld M).symm.contMDiff)
      fun f => (Preferred.toMfld N).contMDiff.comp (h f)
  · rintro _ ⟨f, x, y, K, k, ε, hK, hKx, hf, -, hε, rfl⟩
    rw [extChartAt_source] at hKx hf
    refine ⟨_, isOpen_generateFrom_of_mem ⟨f, _, _, K, k, ε, f.contMDiff, chart_mem_atlas _ x,
      chart_mem_atlas _ y, hK, hKx, hf, hε, rfl⟩, ?_⟩
    ext g
    exact (near_eq f y hKx k ε g).symm

end Published2.WeakTopology
