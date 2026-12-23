/-
Filled sets of leaf planes are covered by few small pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHits
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneSlide

/-!
# Covers of filled sets

Every point of a leaf plane is near a place where the plane meets the closed transversals of a taut
foliation.  So a filled set is covered by one small piece for each hit and the pieces that cover its
boundary.

## Main results

* `exists_cover_filled`: the cover of a filled set.
-/

open Set Topology.Pseudogroup

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {T : Type*} [MetricSpace T]
  {γ : C(T, Y)} {ε r : ℝ} {p : ℂ → Y}

/-- Every point of a leaf plane is near a place where the plane meets the closed transversals. -/
theorem IsDenseTransversal.exists_isNear (hγ : IsDenseTransversal F ε γ) (hp : IsLeafPlane F p)
    (a : ℂ) : ∃ z t, IsNear p ε a z ∧ γ t = p z := by
  obtain ⟨t, d, hd⟩ := hγ.exists_isLeafNear (p a)
  obtain ⟨z, δ, hδ⟩ := hp.exists_lift d
  refine ⟨z, t, ⟨δ, fun s t => ?_⟩, (Leafwise.of F).injective ?_⟩
  · simpa [← hδ] using hd s t
  · simpa using (hδ 1).symm

/-- **Covers of filled sets.**  If a set of a leaf plane is covered by `m` small pieces, and the
plane meets the closed transversals in at most `k` places of the filled set, then `m + k` small
pieces cover the filled set. -/
theorem exists_cover_filled (hγ : IsDenseTransversal F ε γ) (hp : IsLeafPlane F p) {K : Set ℂ}
    {m k : ℕ} {x : Fin m → ℂ} (hx : ∀ v ∈ K, ∃ i, IsNear p r (x i) v)
    (hk : (hits γ p K).encard ≤ k) :
    ∃ e : Fin (m + k) → ℂ, ∀ a ∈ filled K, ∃ i, IsNear p (ε + r) (e i) a := by
  obtain ⟨hf, hk⟩ := encard_le_coe_iff_finite_ncard_le.1 hk
  rw [ncard_eq_toFinset_card _ hf, ← Finset.length_toList] at hk
  refine ⟨Fin.append x fun j => (hf.toFinset.toList[j]?.map Prod.snd).getD 0, fun a ha => ?_⟩
  obtain ⟨z, t, haz, htz⟩ := hγ.exists_isNear hp a
  by_cases hz : z ∈ filled K
  · have h : (t, z) ∈ hf.toFinset.toList := by simpa using ⟨htz, hz⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨v, hv⟩ : K.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      refine NormedSpace.unbounded_univ ℝ ℂ ?_
      simpa [filled, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
        using ha
    refine ⟨Fin.natAdd m ⟨j, (List.getElem?_eq_some_iff.1 hj).1.trans_le hk⟩, ?_⟩
    rw [Fin.append_right]
    simpa [hj] using haz.symm.mono (le_add_of_nonneg_right (hx v hv).choose_spec.pos.le)
  · obtain ⟨δ, hδ⟩ := haz
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := inter_nonempty_of_mem_filled (isPreconnected_range δ.continuous)
      ⟨0, δ.source⟩ ⟨1, δ.target⟩ ha hz
    obtain ⟨i, hi⟩ := hx _ hs
    refine ⟨Fin.castAdd k i, ?_⟩
    rw [Fin.append_left, add_comm]
    exact hi.trans (IsNear.of_path hδ s).symm

end FurtherProofs.GraphManifold
