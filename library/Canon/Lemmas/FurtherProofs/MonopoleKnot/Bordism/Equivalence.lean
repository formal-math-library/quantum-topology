/-
Diffeomorphisms of bordisms are equivalences of trivial bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Diffeomorphisms and trivial bundles

Far out on the ends a diffeomorphism of bordisms is the identity, so it is an isometry there.  Hence
it is an equivalence of trivial bundles.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_map_eq`: one time for all ends.
* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism.exists_isEquivalence`: **the equivalence**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'}

/-- A map which is the identity on a part of an end keeps the frames there. -/
private theorem mfderiv_frame_of_end {i : X.Space → X'.Space} {Z : FramedSlice} {ε : ℝ}
    {e : Z.EndOf X.frame ε} {e' : Z.EndOf X'.frame ε} {p : ℝ × Z.Slice} (hp : 0 < ε * p.1)
    (h : ∀ᶠ q in 𝓝 p, i (e.map q) = e'.map q) (l : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) i (e.map p) (X.frame.frame l (e.map p)) =
      X'.frame.frame l (i (e.map p)) := by
  have hs : p ∈ e.map.source := (e.mem_source_map p).2 hp
  have h1 : i =ᶠ[𝓝 (e.map p)] e.map.symm.trans e'.map := by
    filter_upwards [(e.map.tendsto_symm hs).eventually h,
      e.map.open_target.mem_nhds (e.map.map_source hs)] with x h3 h4
    rw [e.map.right_inv h4] at h3
    exact h3
  have h2 := ((e.isIdentification.trivial (V := ℝ)).symm.trans
    (e'.isIdentification.trivial (V := ℝ))).mfderiv_frame l (e.map p) (by
      simp [e.map.map_source hs, e.map.left_inv hs, e'.mem_source_map, hp])
  rw [← h1.eq_of_nhds] at h2
  rw [h1.mfderiv_eq]
  exact h2

namespace IsDiffeomorphism

variable {i : OpenPartialHomeomorph X.Space X'.Space} (h : X.IsDiffeomorphism X' i)
include h

/-- From one time on a diffeomorphism of bordisms is the identity on all ends. -/
theorem exists_map_eq : ∃ r, 0 ≤ r ∧
    (∀ k (p : ℝ × (Y k).Slice), p.1 < -r → i ((X.incoming k).map p) = (X'.incoming k).map p) ∧
    ∀ k (p : ℝ × (Y' k).Slice), r < p.1 → i ((X.outgoing k).map p) = (X'.outgoing k).map p := by
  choose a ha0 ha using h.exists_incoming
  choose b hb0 hb using h.exists_outgoing
  have ha1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ha0 k
  have hb1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hb0 k
  refine ⟨∑ k, a k + ∑ k, b k, add_nonneg ha1 hb1, fun k p hp => ha k p ?_, fun k p hp => hb k p ?_⟩
  · linarith [Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ k)]
  · linarith [Finset.single_le_sum (fun k _ => hb0 k) (Finset.mem_univ k)]

/-- **Diffeomorphisms of bordisms** are equivalences of trivial bundles, whatever the gauges are. -/
theorem exists_isEquivalence {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4}
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X'.Space 4}
    (hT : T.IsIdentification X.frame (.refl X.Space))
    (hT' : T'.IsIdentification X'.frame (.refl X'.Space)) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ K, (MetricBundle.trivial T V).IsEquivalence (.trivial T' V) i (fun _ => .refl ℝ V) K := by
  obtain ⟨r, hr, h1, h2⟩ := h.exists_map_eq
  let K : Set X.Space := {x | X.time x ≤ r}
  have h3 : X.frame.IsIdentification X'.frame (i.restr Kᶜ) := by
    refine ⟨h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left,
      fun l x hx => ?_⟩
    have hx : r < X.time x := not_le.1 (interior_subset hx.2)
    obtain ⟨k | k, p, hp, rfl⟩ := X.isEndSystem.exists_map_eq (hr.trans_lt hx)
    · have h4 : X.time ((X.incoming k).map p) = -1 * p.1 := X.isEndSystem.apply_map (.inl k) p hp
      have h5 : p.1 < -r := by linarith [hx.trans_eq h4]
      refine mfderiv_frame_of_end (e' := X'.incoming k) (((X.incoming k).mem_source_map p).1 hp)
        ?_ l
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h5] with q hq
      exact h1 k q hq
    · have h4 : X.time ((X.outgoing k).map p) = 1 * p.1 := X.isEndSystem.apply_map (.inr k) p hp
      have h5 : r < p.1 := hx.trans_eq (h4.trans (one_mul _))
      refine mfderiv_frame_of_end (e' := X'.outgoing k) (((X.outgoing k).mem_source_map p).1 hp)
        ?_ l
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h5] with q hq
      exact h2 k q hq
  have h4 := ((hT.trivial (V := V)).trans (h3.trivial (V := V))).trans (hT'.trivial (V := V)).symm
  have h5 := (hT.isPositive.trans h.toIsPositive).trans hT'.isPositive.symm
  simp only [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at h4 h5
  exact ⟨K, h.source_eq, h.target_eq, h5,
    fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ V),
    X.isEndSystem.isCompact_le r, h4, fun _ => rfl⟩

end IsDiffeomorphism

end FurtherProofs.MonopoleKnot.Bordism
