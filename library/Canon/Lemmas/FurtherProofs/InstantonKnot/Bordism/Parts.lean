/-
The connected parts of a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Parts of bordisms

Each part of a bordism reaches far out on one of its ends.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.Model.exists_time_pos`
-/

open Set Manifold

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}

/-- Each part of a bordism has points with positive time. -/
theorem Model.exists_time_pos (m : X.Model) {U : Set X.Space} (hU : IsClopen U)
    (hne : U.Nonempty) : ∃ y ∈ U, 0 < m.ends.time y := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, h⟩ := X.exists_mem_target x
  have hyU := hU.connectedComponent_subset hx hy
  -- points which are joined on an end
  have key {S : Type} [TopologicalSpace S] (e : OpenPartialHomeomorph (ℝ × S) X.Space) {p : ℝ × S}
      (hp : e p ∈ U) {J : Set ℝ} (hJ : IsPreconnected J) (hpJ : p.1 ∈ J)
      (hJe : ∀ t ∈ J, (t, p.2) ∈ e.source) {t : ℝ} (ht : t ∈ J) : e (t, p.2) ∈ U := by
    have h1 : ContinuousOn (fun t => e (t, p.2)) J := e.continuousOn.comp (by fun_prop) hJe
    exact hU.connectedComponent_subset hp ((hJ.image _ h1).subset_connectedComponent
      ⟨p.1, hpJ, rfl⟩ ⟨t, ht, rfl⟩)
  have htime {e : ι ⊕ κ} {p : ℝ × (slice N N' e).Slice} (hp : 0 < endSign ι κ e * p.1) :
      0 < m.ends.time ((m.ends.endAt e).map p) := hp.trans_eq (m.ends.time_map e hp).symm
  rcases h with ⟨i, hi⟩ | ⟨k, hk⟩
  · obtain ⟨p, hp, rfl⟩ := (X.incoming i).image_source_eq_target.superset hi
    rw [X.source_incoming, mem_ofPred_eq] at hp
    obtain ⟨r, hr⟩ := m.exists_incoming i
    have ht : min p.1 (-r) - 1 < p.1 := by linarith [min_le_left p.1 (-r)]
    refine ⟨_, key (X.incoming i) hyU isPreconnected_Iic self_mem_Iic (fun s hs => ?_) ht.le, ?_⟩
    · rw [X.source_incoming]
      exact lt_of_le_of_lt hs hp
    · rw [← hr _ (show min p.1 (-r) - 1 < -r by linarith [min_le_right p.1 (-r)])]
      exact htime (e := .inl i) (show 0 < -1 * (min p.1 (-r) - 1) by linarith)
  · obtain ⟨p, hp, rfl⟩ := (X.outgoing k).image_source_eq_target.superset hk
    rw [X.source_outgoing, mem_ofPred_eq] at hp
    obtain ⟨r, hr⟩ := m.exists_outgoing k
    have ht : p.1 < max p.1 r + 1 := by linarith [le_max_left p.1 r]
    refine ⟨_, key (X.outgoing k) hyU isPreconnected_Ici self_mem_Ici (fun s hs => ?_) ht.le, ?_⟩
    · rw [X.source_outgoing]
      exact lt_of_lt_of_le hp hs
    · rw [← hr _ (show r < max p.1 r + 1 by linarith [le_max_right p.1 r])]
      exact htime (e := .inr k) (show 0 < 1 * (max p.1 r + 1) by linarith)

end FurtherProofs.InstantonKnot.Bordism
