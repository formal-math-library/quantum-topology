/-
The distance of orbits of an isometric action.
-/
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Sequences
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The distance of orbits

For an isometric action the orbits have a distance, the infimum of the distances of their points.

## Main definitions and results

* `Invariance.OrbitSpace G S`: the space of orbits with this distance.
* `Invariance.OrbitSpace.isCompact_of_seq`: compact sets of orbits by sequences of points.
-/

open Set Filter Topology

namespace FurtherProofs.PropertyP.Invariance

variable (G S : Type*) [Group G] [MulAction G S]

/-- The space of orbits of an action. -/
def OrbitSpace : Type _ := Quotient (MulAction.orbitRel G S)

variable {G S}

namespace OrbitSpace

/-- The orbit of a point. -/
def mk (x : S) : OrbitSpace G S := Quotient.mk (MulAction.orbitRel G S) x

theorem mk_eq_iff {x y : S} : (mk x : OrbitSpace G S) = mk y ↔ ∃ g : G, g • x = y :=
  (Quotient.eq (r := MulAction.orbitRel G S)).trans
    ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩,
      fun ⟨g, hg⟩ => ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩⟩

theorem exists_mk_eq (ζ : OrbitSpace G S) : ∃ x : S, mk x = ζ := Quotient.exists_rep ζ

variable [PseudoEMetricSpace S] [IsIsometricSMul G S]

noncomputable instance : PseudoEMetricSpace (OrbitSpace G S) where
  edist := Quotient.lift₂ (fun x y => ⨅ g : G, edist x (g • y)) fun x y x' y' hx hy => by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hx)
    obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hy)
    refine ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)).symm.iInf_congr fun g => ?_
    rw [← edist_smul_left a]
    congr 1
    simp [smul_smul]
  edist_self ζ := by
    obtain ⟨x, rfl⟩ := ζ.exists_mk_eq
    exact le_antisymm ((iInf_le _ 1).trans (by simp)) zero_le
  edist_comm ζ ζ' := by
    obtain ⟨x, rfl⟩ := ζ.exists_mk_eq
    obtain ⟨y, rfl⟩ := ζ'.exists_mk_eq
    refine (Equiv.inv G).iInf_congr fun g => ?_
    rw [edist_comm, ← edist_smul_left g]
    simp
  edist_triangle ζ ζ' ζ'' := by
    obtain ⟨x, rfl⟩ := ζ.exists_mk_eq
    obtain ⟨y, rfl⟩ := ζ'.exists_mk_eq
    obtain ⟨z, rfl⟩ := ζ''.exists_mk_eq
    refine ENNReal.le_iInf_add_iInf fun g h => (iInf_le _ (g * h)).trans ?_
    rw [mul_smul, ← edist_smul_left g y]
    exact edist_triangle _ _ _

theorem edist_mk (x y : S) : edist (mk x : OrbitSpace G S) (mk y) = ⨅ g : G, edist x (g • y) := rfl

theorem edist_mk_lt_iff {x y : S} {r : ENNReal} :
    edist (mk x : OrbitSpace G S) (mk y) < r ↔ ∃ g : G, edist (g • x) y < r := by
  rw [edist_mk, iInf_lt_iff]
  refine ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, ?_⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, ?_⟩⟩
  · rwa [← edist_smul_left g, smul_inv_smul]
  · rwa [← edist_smul_left g, smul_inv_smul]

theorem edist_mk_le (x y : S) : edist (mk x : OrbitSpace G S) (mk y) ≤ edist x y :=
  (iInf_le _ 1).trans (by rw [one_smul])

theorem continuous_mk : Continuous (mk : S → OrbitSpace G S) :=
  LipschitzWith.continuous (K := 1) fun x y => by simpa using edist_mk_le x y

/-- The neighbourhoods of an orbit are given by those of one of its points. -/
theorem map_mk_nhds (x : S) : map (mk : S → OrbitSpace G S) (𝓝 x) = 𝓝 (mk x) := by
  refine le_antisymm (continuous_mk.tendsto x) fun V hV => ?_
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.1 (mem_map.1 hV)
  refine mem_of_superset (Metric.eball_mem_nhds _ hr) fun ζ hζ => ?_
  obtain ⟨y, rfl⟩ := ζ.exists_mk_eq
  obtain ⟨g, hg⟩ := edist_mk_lt_iff.1 hζ
  have h1 : (mk (g • y) : OrbitSpace G S) ∈ V := hball hg
  rwa [← mk_eq_iff.2 ⟨g, rfl⟩] at h1

/-- **Compact sets of orbits.**  A set of orbits is compact if every sequence of points on orbits
of the set has a subsequence which converges after moving its points along their orbits. -/
theorem isCompact_of_seq {C : Set (OrbitSpace G S)}
    (hC : ∀ y : ℕ → S, (∀ n, mk (y n) ∈ C) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G), mk z ∈ C ∧
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z)) : IsCompact C := by
  refine IsSeqCompact.isCompact fun ζ hζ => ?_
  choose y hy using fun n => (ζ n).exists_mk_eq
  obtain ⟨z, φ, g, hz, hφ, hlim⟩ := hC y fun n => by rw [hy]; exact hζ n
  refine ⟨mk z, hz, φ, hφ, ((continuous_mk.tendsto z).comp hlim).congr fun n => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hy]
  exact (mk_eq_iff.2 ⟨g n, rfl⟩).symm

end OrbitSpace

end FurtherProofs.PropertyP.Invariance
