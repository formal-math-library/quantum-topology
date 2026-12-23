/-
Polygons whose vertices lie on a closed curve.
-/
import Canon.Published2.Polygon.Simple
import Mathlib.Data.Finset.Sort

/-!
# Polygons inscribed in a closed curve

Finitely many times cut a closed curve into arcs. The places at these times are the vertices of a
polygon. If the curve does not cross itself and every arc is a line segment, then the polygon is
simple.

## Main results

* `Published2.Polygon.edgePath_inscribed`: the edges of the polygon.
* `Published2.Polygon.boundary_inscribed`: its boundary.
* `Published2.Polygon.isSimple_inscribed`: the polygon is simple.
-/

open Set

namespace Published2.Polygon

/-- The time at which the arc ends that starts at the time number `i` of `T`: the next time of `T`,
and `M` after the last one. -/
noncomputable def stopTime (T : Finset ℝ) (M : ℝ) (i : Fin T.card) : ℝ :=
  if h : i + 1 < T.card then T.orderEmbOfFin rfl ⟨i + 1, h⟩ else M

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The polygon whose vertices are the places of a curve at the times of a finite set. -/
noncomputable def inscribed (γ : ℝ → P) (T : Finset ℝ) : Polygon P T.card :=
  ⟨fun i => γ (T.orderEmbOfFin rfl i)⟩

variable {γ : ℝ → P} {M : ℝ} {T : Finset ℝ}

/-- The arc ends at a time of the set or at the time `M`. -/
theorem stopTime_mem (T : Finset ℝ) (M : ℝ) (i : Fin T.card) :
    stopTime T M i ∈ T ∨ stopTime T M i = M := by
  unfold stopTime
  split_ifs with h
  · exact .inl (T.orderEmbOfFin_mem rfl _)
  · exact .inr rfl

/-- An arc ends after its start. -/
theorem lt_stopTime (hT : ∀ t ∈ T, t < M) (i : Fin T.card) :
    T.orderEmbOfFin rfl i < stopTime T M i := by
  unfold stopTime
  split_ifs with h
  · exact (T.orderEmbOfFin rfl).strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
  · exact hT _ (T.orderEmbOfFin_mem rfl _)

/-- An arc ends before the later arcs start. -/
theorem stopTime_le {i j : Fin T.card} (hij : i < j) : stopTime T M i ≤ T.orderEmbOfFin rfl j := by
  have h : (i : ℕ) + 1 < T.card := (Nat.succ_le_of_lt hij).trans_lt j.2
  rw [stopTime, dif_pos h]
  exact (T.orderEmbOfFin rfl).monotone (Fin.le_def.2 (Nat.succ_le_of_lt hij))

/-- No time of the set lies inside an arc. -/
theorem le_or_stopTime_le {t : ℝ} (ht : t ∈ T) (i : Fin T.card) :
    t ≤ T.orderEmbOfFin rfl i ∨ stopTime T M i ≤ t := by
  obtain ⟨j, rfl⟩ : t ∈ range (T.orderEmbOfFin rfl) := by rwa [T.range_orderEmbOfFin]
  rcases le_or_gt j i with h | h
  · exact .inl ((T.orderEmbOfFin rfl).monotone h)
  · exact .inr (stopTime_le h)

/-- The arcs cover the curve. -/
theorem exists_mem_Ico (h0 : 0 ∈ T) {s : ℝ} (hs : s ∈ Ico 0 M) :
    ∃ i, s ∈ Ico (T.orderEmbOfFin rfl i) (stopTime T M i) := by
  have hne : (T.filter (· ≤ s)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, hs.1⟩⟩
  obtain ⟨hm, hms⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
  obtain ⟨i, hi⟩ : Finset.max' _ hne ∈ range (T.orderEmbOfFin rfl) := by
    rwa [T.range_orderEmbOfFin]
  refine ⟨i, hi ▸ hms, ?_⟩
  unfold stopTime
  split_ifs with h
  · by_contra! hle
    refine (Finset.le_max' (T.filter (· ≤ s)) _
      (Finset.mem_filter.2 ⟨T.orderEmbOfFin_mem rfl _, hle⟩)).not_gt ?_
    rw [← hi]
    exact (T.orderEmbOfFin rfl).strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
  · exact hs.2

/-- The vertex after the start of an arc is its end. -/
theorem inscribed_finRotate (h0 : 0 ∈ T) (hT : ∀ t ∈ T, 0 ≤ t) (hM : γ M = γ 0) (i : Fin T.card) :
    inscribed γ T (finRotate _ i) = γ (stopTime T M i) := by
  have := i.neZero
  have hv : (finRotate _ i : ℕ) = (i + 1) % T.card := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  unfold stopTime
  split_ifs with h
  · exact congrArg (fun j => γ (T.orderEmbOfFin rfl j)) (Fin.ext (hv.trans (Nat.mod_eq_of_lt h)))
  · have hi : finRotate _ i = ⟨0, i.pos⟩ := Fin.ext (hv.trans (by
      rw [show (i : ℕ) + 1 = T.card by have := i.2; omega, Nat.mod_self]))
    rw [hM, hi]
    refine congrArg γ ((T.orderEmbOfFin_zero rfl i.pos).trans (le_antisymm ?_ ?_))
    · exact T.min'_le _ h0
    · exact hT _ (T.min'_mem _)

/-- **The edges** of the polygon lead from the start of an arc to its end. -/
theorem edgePath_inscribed (h0 : 0 ∈ T) (hT : ∀ t ∈ T, 0 ≤ t) (hM : γ M = γ 0) (i : Fin T.card) :
    (inscribed γ T).edgePath ℝ i =
      AffineMap.lineMap (γ (T.orderEmbOfFin rfl i)) (γ (stopTime T M i)) := by
  rw [← inscribed_finRotate h0 hT hM]
  rfl

/-- **The boundary** of the polygon is the curve if its arcs are line segments. -/
theorem boundary_inscribed (h0 : 0 ∈ T) (hT : ∀ t ∈ T, t ∈ Ico 0 M) (hM : γ M = γ 0)
    (haff : ∀ i, (inscribed γ T).edgeSet ℝ i =
      γ '' Icc (T.orderEmbOfFin rfl i) (stopTime T M i)) :
    (inscribed γ T).boundary ℝ = γ '' Icc 0 M := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
  · rw [haff]
    exact image_mono (Icc_subset_Icc (hT _ (T.orderEmbOfFin_mem rfl _)).1
      ((stopTime_mem T M i).elim (fun h => (hT _ h).2.le) fun h => h.le))
  · have key : ∀ s ∈ Ico 0 M, γ s ∈ (inscribed γ T).boundary ℝ := fun s hs => by
      obtain ⟨i, hi⟩ := exists_mem_Ico h0 hs
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [haff]
      exact ⟨s, Ico_subset_Icc_self hi, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with h | rfl
    · exact key s ⟨hs.1, h⟩
    · exact hM ▸ key 0 (hT 0 h0)

/-- **The polygon is simple** if the curve does not cross itself and its arcs are line segments. -/
theorem isSimple_inscribed (h0 : 0 ∈ T) (hT : ∀ t ∈ T, t ∈ Ico 0 M) (hM : γ M = γ 0)
    (h3 : 3 ≤ T.card) (hinj : InjOn γ (Ico 0 M))
    (haff : ∀ i, (inscribed γ T).edgeSet ℝ i =
      γ '' Icc (T.orderEmbOfFin rfl i) (stopTime T M i)) : IsSimple (inscribed γ T) := by
  have hmem : ∀ i, T.orderEmbOfFin rfl i ∈ Ico 0 M := fun i => hT _ (T.orderEmbOfFin_mem rfl i)
  have hrot := inscribed_finRotate h0 (fun t ht => (hT t ht).1) hM
  have key : ∀ i j, i < j → (inscribed γ T).edgeSet ℝ i ∩ (inscribed γ T).edgeSet ℝ j ⊆
      {inscribed γ T i, inscribed γ T (finRotate _ i)} ∩
        {inscribed γ T j, inscribed γ T (finRotate _ j)} := by
    intro i j hij z hz
    rw [haff, haff] at hz
    obtain ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩ := hz
    rw [hrot, hrot]
    have hsj := hs.2.trans (stopTime_le hij)
    have hs' : s ∈ Ico 0 M := ⟨(hmem i).1.trans hs.1, hsj.trans_lt (hmem j).2⟩
    rcases lt_or_ge t M with h | h
    · obtain rfl : t = s := hinj ⟨(hmem j).1.trans ht.1, h⟩ hs' hst
      exact ⟨.inr (congrArg γ (hs.2.antisymm ((stopTime_le hij).trans ht.1))),
        .inl (congrArg γ (hsj.antisymm ht.1))⟩
    · have hj : stopTime T M j ≤ M :=
        (stopTime_mem T M j).elim (fun h => (hT _ h).2.le) fun h => h.le
      have htj : t = stopTime T M j := ht.2.antisymm (hj.trans h)
      have htM : t = M := (ht.2.trans hj).antisymm h
      have hs0 : s = 0 := hinj hs' ⟨le_rfl, hs'.1.trans_lt hs'.2⟩ (by rw [← hst, htM, hM])
      exact ⟨.inl (congrArg γ ((hs0.trans_le (hmem i).1).antisymm hs.1)),
        .inr (hst.symm.trans (congrArg γ htj))⟩
  refine ⟨h3, fun i j h => (T.orderEmbOfFin rfl).injective (hinj (hmem i) (hmem j) h),
    fun i j hij => ?_⟩
  rcases hij.lt_or_gt with h | h
  · exact key i j h
  · rw [inter_comm, inter_comm {inscribed γ T i, _}]
    exact key j i h

end Published2.Polygon
