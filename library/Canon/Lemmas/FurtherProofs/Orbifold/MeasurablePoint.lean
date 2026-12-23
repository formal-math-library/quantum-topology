/-
Points over an orbifold in given open sets, chosen measurably.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Measurable choice of points

Countably many open sets of the manifold over an orbifold are given.  Over the points below them one
may choose points of these sets in a measurable way, since countably many moves give all points over
a point.  In the same way a partial homeomorphism of orbifolds with lifts near each point has
countably many lifts which are chosen in a measurable way.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_measurable_mem`: points.
* `FurtherProofs.Orbifold.OrbifoldSpace.exists_measurable_lift`: lifts.
-/

open Set MeasureTheory

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]

/-- **Measurable choice of points** in countably many open sets. -/
theorem exists_measurable_mem {O : ℕ → Set (Cover I X)} (hO : ∀ n, IsOpen (O n)) :
    ∃ (k : X → ℕ) (b : X → Cover I X), Measurable k ∧ Measurable b ∧ (∀ x, proj (b x) = x) ∧
      ∀ x, (∃ n, ∃ y ∈ O n, proj y = x) → b x ∈ O (k x) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (ℕ × Move I X))
  -- the points over which a move leads to one of the open sets
  let A (p : ℕ × Move I X) : Set (Cover I X) := (move p.2).source ∩ move p.2 ⁻¹' O p.1
  have hA (p : ℕ × Move I X) : IsOpen (A p) := (move p.2).isOpen_inter_preimage (hO p.1)
  let P (q : Option (ℕ × Move I X)) : Set X :=
    q.elim (⋃ p, lift ⁻¹' A p)ᶜ fun p => lift ⁻¹' A p
  have hP (q : Option (ℕ × Move I X)) : MeasurableSet (P q) := by
    obtain _ | p := q
    · exact (MeasurableSet.iUnion fun p => measurable_lift (hA p).measurableSet).compl
    · exact measurable_lift (hA p).measurableSet
  have h1 (x : X) : ∃ N, x ∈ P (f N) := by
    by_cases hx : x ∈ ⋃ p, lift ⁻¹' A p
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      obtain ⟨N, hN⟩ := hf (some p)
      exact ⟨N, hN ▸ hp⟩
    · obtain ⟨N, hN⟩ := hf none
      exact ⟨N, hN ▸ hx⟩
  let g (q : Option (ℕ × Move I X)) (y : Cover I X) : Cover I X :=
    q.elim y fun p => (move p.2).source.piecewise (move p.2) id y
  have hg (q : Option (ℕ × Move I X)) : Measurable (g q) := by
    obtain _ | p := q
    · exact measurable_id
    · exact (move p.2).continuousOn.measurable_piecewise continuousOn_id
        (move p.2).open_source.measurableSet
  have hN : Measurable fun x => Nat.find (h1 x) := measurable_find h1 fun N => hP (f N)
  refine ⟨fun x => (f (Nat.find (h1 x))).elim 0 Prod.fst, fun x => g (f (Nat.find (h1 x))) (lift x),
    (measurable_from_top (f := fun N => (f N).elim 0 Prod.fst)).comp hN, ?_, fun x => ?_,
    fun x hx => ?_⟩
  · exact (measurable_from_prod_countable_right
      (f := fun z : ℕ × Cover I X => g (f z.1) z.2) fun N => hg (f N)).comp
        (hN.prodMk measurable_lift)
  · obtain h2 | ⟨p, h2⟩ := (f (Nat.find (h1 x))).eq_none_or_eq_some
    · simp only [h2, g]
      exact proj_lift x
    · simp only [h2, g]
      show proj ((move p.2).source.piecewise (move p.2) id (lift x)) = x
      by_cases h3 : lift x ∈ (move p.2).source
      · rw [piecewise_eq_of_mem _ _ _ h3, proj_move _ h3, proj_lift]
      · rw [piecewise_eq_of_notMem _ _ _ h3, id, proj_lift]
  · have h2 := Nat.find_spec (h1 x)
    obtain h3 | ⟨p, h3⟩ := (f (Nat.find (h1 x))).eq_none_or_eq_some
    · obtain ⟨n, y, hy, rfl⟩ := hx
      rw [h3] at h2
      refine absurd ((mem_iUnion (s := fun p => lift ⁻¹' A p)).2
        ⟨(n, base y), lift_mem_source y, ?_⟩) h2
      show move (base y) (lift (proj y)) ∈ O n
      rwa [move_base]
    · rw [h3] at h2
      simp only [h3, g]
      show (move p.2).source.piecewise (move p.2) id (lift x) ∈ O p.1
      rw [piecewise_eq_of_mem _ _ _ h2.1]
      exact h2.2

/-- **Measurable choice of lifts** of a partial homeomorphism: to each point belongs one of
countably many lifts and a point of its domain. -/
theorem exists_measurable_lift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
    (hj : j.source.Nonempty) {d : j.source → OpenPartialHomeomorph (Cover I' X') (Cover I X)}
    (hd : ∀ x : j.source, IsLift j x (d x)) :
    ∃ (f : ℕ → j.source) (k : X → ℕ) (b : X → Cover I X), Measurable k ∧ Measurable b ∧
      ∀ x ∈ j.source, ∃ z ∈ (d (f (k (j x)))).source, proj z = x ∧
        d (f (k (j x))) z = b (j x) := by
  have := secondCountableTopology_quotient I X
  obtain ⟨c, hc, hc'⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : j.source => proj '' (d x).target) fun x => isOpenMap_proj _ (d x).open_target
  have hmem {x : X'} (hx : x ∈ j.source) : ∃ a ∈ c, j x ∈ proj '' (d a).target := by
    have h1 : j x ∈ ⋃ a : j.source, proj '' (d a).target :=
      mem_iUnion.2 ⟨⟨x, hx⟩, d ⟨x, hx⟩ (lift x),
        (d ⟨x, hx⟩).map_source (hd ⟨x, hx⟩).lift_mem_source, by
          rw [(hd ⟨x, hx⟩).apply_lift, proj_lift]⟩
    rw [← hc'] at h1
    simpa only [mem_iUnion, exists_prop] using h1
  obtain ⟨f, rfl⟩ := hc.exists_eq_range (hj.elim fun x hx => (hmem hx).imp fun _ ha => ha.1)
  obtain ⟨k, b, hk, hb, hpb, hkb⟩ := exists_measurable_mem (O := fun n => (d (f n)).target)
    fun n => (d (f n)).open_target
  refine ⟨f, k, b, hk, hb, fun x hx => ?_⟩
  have h1 : b (j x) ∈ (d (f (k (j x)))).target := by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem hx
    exact hkb _ ⟨n, hn⟩
  have h2 := hd (f (k (j x)))
  have h3 := (d (f (k (j x)))).map_target h1
  refine ⟨_, h3, j.injOn (h2.proj_mem_source h3) hx ?_, (d (f (k (j x)))).right_inv h1⟩
  rw [← h2.proj_apply h3, (d (f (k (j x)))).right_inv h1, hpb]

end FurtherProofs.Orbifold.OrbifoldSpace
