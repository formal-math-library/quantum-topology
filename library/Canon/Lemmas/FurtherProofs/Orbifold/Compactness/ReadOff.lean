/-
Functions of connections over an orbifold which are read off on a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietTails

/-!
# Functions which are read off on a compact set

A function of a parameter and of a connection over an orbifold is read off on a compact set if gauge
transformations near this set do not change it and if it is continuous in `L²` there.  The holonomy
around a loop with an average over nearby loops gives examples.  The values of such a function on
approximate solutions converge if their energy does not concentrate on the compact set, although it
may concentrate elsewhere.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsReadOn F C K`: the function `C` is read off on `K`.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsQuietLimit.tendsto_of_isReadOn`: the values converge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {Λ Φ : Type*} [SeminormedAddCommGroup Λ]
  [SeminormedAddCommGroup Φ]

variable (F) in
/-- The function `C` of a parameter and of a connection is read off on the compact set `K`: gauge
transformations near `K` do not change it, and it is continuous in `L²` on `K`. -/
structure QuaternionBundle.IsReadOn (C : Λ → (M → FormSpace) → Φ) (K : Set M) : Prop where
  isCompact : IsCompact K
  eq_of_gaugeTransform {A A' : M → FormSpace} {u : M → ℍ[ℝ]} (l : Λ) : F.IsConnection A →
    F.IsConnection A' →
      (∀ᶠ x in 𝓝ˢ K, (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ A' x = F.gaugeTransform u A x) →
        C l A' = C l A
  exists_forall_norm_sub_lt {A : M → FormSpace} (l : Λ) : F.IsConnection A → ∀ ε > 0, ∃ δ > 0,
    ∀ (l' : Λ) (A' : M → FormSpace), F.IsConnection A' → ‖l' - l‖ < δ →
      eLpNorm (fun x => A' x - A x) 2 (T.volume.restrict K) < ENNReal.ofReal δ →
        ‖C l' A' - C l A‖ < ε

variable [I.Boundaryless] [T2Space M] {τ : M → ℝ} {P : Perturbation F} {ε₀ : ℝ} {ι : Type*}
  {l : Filter ι} {A : ι → M → FormSpace} {S : Set M} {B : M → FormSpace}

/-- **The values of a function which is read off on a compact set** converge if the energy does not
concentrate there. -/
theorem Perturbation.IsQuietLimit.tendsto_of_isReadOn (hB : P.IsQuietLimit τ ε₀ l A S B)
    (hA : ∀ n, F.IsConnection (A n)) {C : Λ → (M → FormSpace) → Φ} {K : Set M}
    (hC : F.IsReadOn C K) (hK : Disjoint K S) {p : ι → Λ} {p₀ : Λ} (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun n => C (p n) (A n)) l (𝓝 (C p₀ B)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := hC.exists_forall_norm_sub_lt p₀ hB.isSolution.isConnection ε hε
  obtain ⟨_, Z, -, -, hZ, hn⟩ := hB.exists_isCutNear (ENNReal.ofReal (δ / 2))
    (ENNReal.ofReal_pos.2 (half_pos hδ)) Kᶜ
      (hC.isCompact.isClosed.isOpen_compl.mem_nhdsSet.2 (subset_compl_iff_disjoint_left.2 hK))
  filter_upwards [hn, Metric.tendsto_nhds.1 hp δ hδ] with n ⟨A', hA'⟩ hpn
  obtain ⟨u, hu⟩ := hA'.exists_gauge
  obtain ⟨g, hg, hgB⟩ := hA'.exists_isClose
  have hgA' := hA'.isConnection.gaugeTransform hg
  rw [dist_eq_norm] at hpn ⊢
  rw [← hC.eq_of_gaugeTransform (p n) (hA n) hA'.isConnection (mem_of_superset
      (hA'.isClosed.isOpen_compl.mem_nhdsSet.2 (subset_compl_comm.1 hZ)) hu),
    ← hC.eq_of_gaugeTransform (p n) hA'.isConnection hgA'
      (.of_forall fun x => ⟨⟨hg.1.isSmoothAt x, hg.2 x⟩, rfl⟩)]
  refine h1 _ _ hgA' hpn (((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hgB.eLpNorm_le 2 (by simp))).trans_lt ?_)
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (half_lt_self hδ)

end FurtherProofs.Orbifold
