/-
The strata of a bordism over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Datum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.StrataComponents

/-!
# Parts of bordisms over orbifolds

Each part of a stratum of a bordism reaches far out on one of its ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.MeetStrata.of_exists_time_pos`: ends which meet
  all strata.
* `FurtherProofs.Orbifold.Bordism.Model.exists_time_pos`: points with positive time.
* `FurtherProofs.Orbifold.Bordism.Model.meetStrata`: the ends meet all strata.
-/

open scoped Manifold
open Set Manifold

namespace FurtherProofs.Orbifold

/-- **The ends meet all strata** if each part of a stratum has points with positive time. -/
theorem QuaternionBundle.Ends.MeetStrata.of_exists_time_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    (h : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.MeetStrata := fun x => by
  obtain ⟨y, hy, hy0⟩ := h _ (T.isClopenOnStrata_connectedComponentIn x)
    ⟨x, mem_connectedComponentIn Iff.rfl⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.ge hy0)
  refine ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn Iff.rfl, ⟨k, y, hy, hk⟩,
    fun z hz => ?_⟩
  exact connectedComponentIn_subset {z | z ∈ singularSet I M ↔ _} _ hz

namespace Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'}

/-- Each part of a stratum of a bordism has points with positive time. -/
theorem Model.exists_time_pos (m : X.Model) {U : Set X.Space}
    (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) (hne : U.Nonempty) :
    ∃ y ∈ U, 0 < m.ends.time y := by
  obtain ⟨y, hyU, h⟩ := X.exists_mem_target U hU hne
  -- points which are joined on an end
  have key {K : SliceDatum (𝓡 3)} {e : OpenPartialHomeomorph (ℝ × K.Slice) X.Space}
      (he : K.frame.cylinder.IsPositive X.frame e) {p : ℝ × K.Slice} (hp : e p ∈ U) {J : Set ℝ}
      (hJ : IsPreconnected J) (hpJ : p.1 ∈ J) (hJe : ∀ t ∈ J, (t, p.2) ∈ e.source) {t : ℝ}
      (ht : t ∈ J) : e (t, p.2) ∈ U := by
    refine (mem_iff_of_isClopenOnStratumAt (I := 𝓡 3) (U := e ⁻¹' U) hJ (fun s hs => ?_)
      hpJ ht).1 hp
    obtain ⟨g, hg, -⟩ := he _ (hJe s hs)
    exact (hU _).preimage hg
  have htime {e : ι ⊕ κ} {p : ℝ × (slice N N' e).Slice} (hp : 0 < endSign ι κ e * p.1) :
      0 < m.ends.time ((m.ends.endAt e).map p) := hp.trans_eq (m.ends.time_map e hp).symm
  rcases h with ⟨i, hi⟩ | ⟨k, hk⟩
  · obtain ⟨p, hp, rfl⟩ := (X.incoming i).image_source_eq_target.superset hi
    rw [X.source_incoming, mem_ofPred_eq] at hp
    obtain ⟨r, hr⟩ := m.exists_incoming i
    have ht : min p.1 (-r) - 1 < p.1 := by linarith [min_le_left p.1 (-r)]
    refine ⟨_, key (X.agreesAlong_incoming i).isPositive hyU isPreconnected_Iic self_mem_Iic
      (fun s hs => ?_) ht.le, ?_⟩
    · rw [X.source_incoming]
      exact lt_of_le_of_lt hs hp
    · rw [← hr _ (show min p.1 (-r) - 1 < -r by linarith [min_le_right p.1 (-r)])]
      exact htime (e := .inl i) (show 0 < -1 * (min p.1 (-r) - 1) by linarith)
  · obtain ⟨p, hp, rfl⟩ := (X.outgoing k).image_source_eq_target.superset hk
    rw [X.source_outgoing, mem_ofPred_eq] at hp
    obtain ⟨r, hr⟩ := m.exists_outgoing k
    have ht : p.1 < max p.1 r + 1 := by linarith [le_max_left p.1 r]
    refine ⟨_, key (X.agreesAlong_outgoing k).isPositive hyU isPreconnected_Ici self_mem_Ici
      (fun s hs => ?_) ht.le, ?_⟩
    · rw [X.source_outgoing]
      exact lt_of_lt_of_le hp hs
    · rw [← hr _ (show r < max p.1 r + 1 by linarith [le_max_right p.1 r])]
      exact htime (e := .inr k) (show 0 < 1 * (max p.1 r + 1) by linarith)

/-- **The ends of a bordism meet all strata.** -/
theorem Model.meetStrata (m : X.Model) : m.ends.MeetStrata :=
  .of_exists_time_pos fun _ => m.exists_time_pos

end Bordism

end FurtherProofs.Orbifold
