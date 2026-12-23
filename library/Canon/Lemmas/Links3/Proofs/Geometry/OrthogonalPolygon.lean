/-
Orthogonal polygons as closed rectilinear walks.
-/
import Canon.Lemmas.LowDimensionalTopology.Drawing.Walk
import Canon.Published3.Geometry.OrthogonalPolygon
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.SuccPred

/-!
# Orthogonal polygons as closed rectilinear walks

A closed rectilinear walk is given by periodic points in the plane with marked corners.  Its corners
are the vertices of an orthogonal polygon, and every other point lies strictly between its
neighbours; conversely such points form a closed walk.

## Main results

* `Published3.Links.Geometry.isWalk_iff`: closed walks are orthogonal polygons with further points
  marked along their edges.
* `Published3.Links.Geometry.isWalk_true_iff`: closed walks that turn at every point are orthogonal
  polygons.
-/

namespace Published3.Links.Geometry

open LowDimensionalTopology

variable {n N : ℕ} {W Z : ℤ → ℝ × ℝ} {C : ℤ → Prop}

/-- A periodic condition holds at all integers if it holds within one period. -/
private theorem forall_fin_iff (hn : n ≠ 0) {P : ℤ → Prop} (hP : ∀ k, P (k + n) ↔ P k) :
    (∀ i : Fin n, P i) ↔ ∀ k, P k := by
  have hper : ∀ (k l : ℤ), P (k + n * l) ↔ P k := by
    intro k l
    induction l using Int.induction_on generalizing k with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, ← add_assoc, hP, ih]
    | pred m ih => rw [← hP, show k + n * (-(m : ℤ) - 1) + n = k + n * -(m : ℤ) by ring, ih]
  refine ⟨fun h k => ?_, fun h i => h i⟩
  have hn' : (0 : ℤ) < n := by omega
  have h0 := Int.emod_nonneg k hn'.ne'
  have h1 := Int.emod_lt_of_pos k hn'
  have := h ⟨(k % n).toNat, by omega⟩
  rwa [Int.toNat_of_nonneg h0, ← hper _ (k / n), Int.emod_add_mul_ediv] at this

/-- The next vertex of a polygon with periodically numbered vertices. -/
private theorem apply_finRotate (hW : ∀ k, W (k + n) = W k) (i : Fin n) :
    W (finRotate n i) = W (i + 1) := by
  obtain _ | m := n
  · exact i.elim0
  rcases i.le_last.eq_or_lt with rfl | h
  · rw [finRotate_last, ← hW]
    simp
  · rw [show finRotate (m + 1) i = ⟨i + 1, _⟩ from finRotate_of_lt h]
    simp

/-- A polygon with periodically numbered vertices is orthogonal if its edges are parallel to an axis
and turn at every vertex. -/
private theorem isOrthogonalPolygon_iff (hW : ∀ k, W (k + n) = W k) :
    Published3.IsOrthogonalPolygon (n := n) ⟨fun i => W i⟩ ↔ n ≠ 0 ∧
      ∀ k, Axis (W k) (W (k + 1)) ∧ ((W k).1 = (W (k + 1)).1 ↔ (W (k + 1)).1 ≠ (W (k + 2)).1) := by
  refine and_congr_right fun hn => ?_
  have h2 : ∀ i : Fin n, W (finRotate n (finRotate n i)) = W (i + 2) := by
    intro i
    have := apply_finRotate (W := fun k => W (k + 1)) (fun k => by rw [add_right_comm, hW]) i
    rw [apply_finRotate hW, this, add_assoc, one_add_one_eq_two]
  simp only [Polygon.HasNondegenerateEdges, h2]
  simp only [apply_finRotate hW]
  rw [forall_fin_iff hn (P := fun k => W k ≠ W (k + 1)) fun k => by
      rw [hW, add_right_comm, hW],
    forall_fin_iff hn (P := fun k => (W k).1 = (W (k + 1)).1 ∧ (W (k + 1)).2 = (W (k + 2)).2 ∨
      (W k).2 = (W (k + 1)).2 ∧ (W (k + 1)).1 = (W (k + 2)).1) fun k => by
      rw [hW, add_right_comm, hW, add_right_comm, hW]]
  constructor
  · rintro ⟨h, h'⟩ k
    have g := h k
    have g' := h (k + 1)
    rw [add_assoc, one_add_one_eq_two] at g'
    rw [Ne, Prod.ext_iff] at g g'
    have := h' k
    unfold Axis
    tauto
  · refine fun h => ⟨fun k e => ?_, fun k => ?_⟩
    · have := (h k).1
      rw [← e] at this
      simp [Axis] at this
    · have g := h k
      have g' := (h (k + 1)).1
      rw [add_assoc, one_add_one_eq_two] at g'
      unfold Axis at g g'
      tauto

/-- **Closed walks that turn at every point.**  They are the orthogonal polygons, with the vertices
numbered periodically. -/
theorem isWalk_true_iff : IsWalk N Z (fun _ => True) ↔
    (∀ k, Z (k + N) = Z k) ∧ Published3.IsOrthogonalPolygon (n := N) ⟨fun i => Z i⟩ := by
  constructor
  · exact fun h => ⟨h.periodic, (isOrthogonalPolygon_iff h.periodic).2
      ⟨h.pos.ne', fun k => ⟨h.axis k, h.turn k trivial⟩⟩⟩
  · rintro ⟨h, h'⟩
    rw [isOrthogonalPolygon_iff h] at h'
    exact ⟨Nat.pos_of_ne_zero h'.1, h, fun _ => Iff.rfl, fun k => (h'.2 k).1,
      fun k _ => (h'.2 k).2, fun k hk => (hk trivial).elim⟩

/-- Every integer lies between two neighbouring values of a strictly monotone function. -/
private theorem exists_le_lt {j : ℤ → ℤ} (hj : StrictMono j) (k : ℤ) :
    ∃ i, j i ≤ k ∧ k < j (i + 1) := by
  obtain ⟨a, ha⟩ : ∃ a, j a ≤ k := by
    by_contra! h
    exact hj.not_bddBelow_range_of_isPredArchimedean ⟨k, by rintro _ ⟨i, rfl⟩; exact (h i).le⟩
  obtain ⟨b, hb⟩ : ∃ b, k < j b := by
    by_contra! h
    exact hj.not_bddAbove_range_of_isSuccArchimedean ⟨k, by rintro _ ⟨i, rfl⟩; exact h i⟩
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => j i ≤ k)
    ⟨b, fun i hi => (hj.lt_iff_lt.1 (hi.trans_lt hb)).le⟩ ⟨a, ha⟩
  exact ⟨i, hi, not_le.1 fun h => by have := hmax _ h; omega⟩

/-- Two steps in one direction pass a point strictly between their ends. -/
private theorem sbtw_of_towards {r : ZMod 4} {P Q R : ℝ × ℝ} (h : Towards r P Q)
    (h' : Towards r Q R) : Sbtw ℝ P Q R := by
  have hne : ∀ {P Q}, Towards r P Q → P ≠ Q := fun {P Q} h e => by
    subst e
    rcases towards_iff.1 h with ⟨-, -, g⟩ | ⟨-, -, g⟩ | ⟨-, -, g⟩ | ⟨-, -, g⟩ <;>
      exact lt_irrefl _ g
  refine ⟨wbtw_iff_sameRay_vsub.2 ?_, (hne h).symm, hne h'⟩
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  simp only [vsub_eq_sub, add_sub_cancel_left]
  exact ((SameRay.refl _).pos_smul_left ht).pos_smul_right ht'

/-- If every point between two ends lies strictly between its neighbours, all steps go in the
direction from one end to the other. -/
private theorem towards_of_sbtw {r : ZMod 4} {k₀ k₁ : ℤ}
    (h : ∀ k, k₀ < k → k < k₁ → Sbtw ℝ (Z (k - 1)) (Z k) (Z (k + 1)))
    (hr : Towards r (Z k₀) (Z k₁)) {k : ℤ} (hk : k₀ ≤ k) (hk' : k < k₁) :
    Towards r (Z k) (Z (k + 1)) := by
  set v := Z (k₀ + 1) - Z k₀ with hv
  have aux : ∀ k, k₀ ≤ k → k < k₁ → ∃ t T : ℝ, 0 < t ∧ 0 < T ∧ Z (k + 1) = Z k + t • v ∧
      Z (k + 1) = Z k₀ + T • v := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base => exact fun _ => ⟨1, 1, one_pos, one_pos, by simp [hv], by simp [hv]⟩
    | succ k hk ih =>
      intro hk1
      obtain ⟨t, T, ht, hT, e, e'⟩ := ih (by omega)
      have g := h (k + 1) (by omega) hk1
      rw [add_sub_cancel_right] at g
      obtain ⟨s, hs, e2⟩ := (wbtw_iff_sameRay_vsub.1 g.wbtw).exists_pos_left
        (vsub_ne_zero.2 g.2.1) (vsub_ne_zero.2 g.2.2.symm)
      rw [vsub_eq_sub, vsub_eq_sub, e, add_sub_cancel_left, ← e, eq_sub_iff_add_eq, add_comm,
        smul_smul] at e2
      exact ⟨s * t, T + s * t, by positivity, by positivity, e2.symm, by
        rw [← e2, e', add_smul, add_assoc]⟩
  obtain ⟨t, -, ht, -, e, -⟩ := aux k hk hk'
  obtain ⟨-, T, -, hT, -, e'⟩ := aux (k₁ - 1) (by omega) (by omega)
  obtain ⟨s, hs, e2⟩ := hr
  rw [sub_add_cancel, e2, add_right_inj] at e'
  refine ⟨t * (T⁻¹ * s), by positivity, ?_⟩
  rw [e, mul_smul, mul_smul, e', inv_smul_smul₀ hT.ne']

/-- **Closed walks are orthogonal polygons with further points marked along their edges.**  The
corners, numbered in their order, are the vertices of the polygon, and every other point of the walk
lies strictly between its neighbours. -/
theorem isWalk_iff : IsWalk N Z C ↔ (∀ k, Z (k + N) = Z k) ∧ ∃ (n : ℕ) (j : ℤ → ℤ), StrictMono j ∧
    (∀ i, j (i + n) = j i + N) ∧ (∀ k, C k ↔ k ∈ Set.range j) ∧
      Published3.IsOrthogonalPolygon (n := n) ⟨fun i => Z (j i)⟩ ∧
        ∀ k, ¬ C k → Sbtw ℝ (Z (k - 1)) (Z k) (Z (k + 1)) := by
  constructor
  · intro h
    obtain ⟨n, j, hn, -, hmono, hper, hC, hpar⟩ := h.exists_turns
    refine ⟨h.periodic, 2 * n, j, hmono, by simpa using hper, hC, ?_, fun k hk => ?_⟩
    · rw [isOrthogonalPolygon_iff (W := fun i => Z (j i)) fun k => by
        push_cast; rw [hper, h.periodic]]
      have key : ∀ k, Axis (Z (j k)) (Z (j (k + 1))) ∧
          ((Z (j k)).1 = (Z (j (k + 1))).1 ↔ Even k) := by
        intro k
        have g := h.coord_of_part hmono hC hpar (i := k) le_rfl (hmono (lt_add_one k)) le_rfl
        unfold Axis
        by_cases hk : Even k
        · obtain ⟨-, g1, g2⟩ := g.1 hk
          refine ⟨Or.inl ⟨g1.symm, fun e => ?_⟩, iff_of_true g1.symm hk⟩
          simp [e] at g2
        · obtain ⟨-, g1, g2⟩ := g.2 hk
          have : (Z (j k)).1 ≠ (Z (j (k + 1))).1 := fun e => by simp [e] at g2
          exact ⟨Or.inr ⟨this, g1.symm⟩, iff_of_false this hk⟩
      refine ⟨by omega, fun k => ⟨(key k).1, ?_⟩⟩
      have := (key (k + 1)).2
      rw [add_assoc, one_add_one_eq_two, Int.even_add_one] at this
      rw [(key k).2, Ne, this, not_not]
    · obtain ⟨r, hr, hr'⟩ := h.straight (k - 1) (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at hr hr'
      rw [show k - 1 + 2 = k + 1 by ring] at hr'
      exact sbtw_of_towards hr hr'
  · rintro ⟨hZ, n, j, hmono, hper, hC, hpol, hbtw⟩
    rw [isOrthogonalPolygon_iff (W := fun i => Z (j i)) fun k => by rw [hper, hZ]] at hpol
    obtain ⟨hn, hpol⟩ := hpol
    -- all steps of an edge have the same direction
    have hdir : ∀ i, ∃ r, Towards r (Z (j i)) (Z (j (i + 1))) ∧
        ∀ k, j i ≤ k → k < j (i + 1) → Towards r (Z k) (Z (k + 1)) := by
      intro i
      obtain ⟨r, hr⟩ := (hpol i).1.exists_towards
      refine ⟨r, hr, fun k hk hk' => towards_of_sbtw (fun k h1 h2 => hbtw k fun hk => ?_) hr hk hk'⟩
      obtain ⟨l, rfl⟩ := (hC k).1 hk
      have := hmono.lt_iff_lt.1 h1
      have := hmono.lt_iff_lt.1 h2
      omega
    refine ⟨?_, hZ, fun k => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have := hmono (show (0 : ℤ) < 0 + n by omega)
      rw [hper] at this
      omega
    · rw [hC, hC]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i - n, ?_⟩
        have := hper (i - n)
        rw [sub_add_cancel] at this
        omega
      · rintro ⟨i, rfl⟩
        exact ⟨i + n, hper i⟩
    · obtain ⟨i, h1, h2⟩ := exists_le_lt hmono k
      obtain ⟨r, -, hr⟩ := hdir i
      rcases towards_iff.1 (hr k h1 h2) with ⟨-, e, g⟩ | ⟨-, e, g⟩ | ⟨-, e, g⟩ | ⟨-, e, g⟩
      exacts [Or.inl ⟨e.symm, g.ne⟩, Or.inr ⟨g.ne', e.symm⟩, Or.inl ⟨e.symm, g.ne'⟩,
        Or.inr ⟨g.ne, e.symm⟩]
    · obtain ⟨i, hi⟩ := (hC _).1 hk
      obtain ⟨r, hr, hr'⟩ := hdir (i - 1)
      obtain ⟨s, hs, hs'⟩ := hdir i
      have h1 := hmono (sub_one_lt i)
      have h2 := hmono (lt_add_one i)
      have g := (hpol (i - 1)).2
      simp only [sub_add_cancel, show i - 1 + 2 = i + 1 by ring] at g hr hr'
      rw [(hr' k (by omega) (by omega)).fst_eq_iff, ← hr.fst_eq_iff, g, Ne, Ne, hs.fst_eq_iff]
      have := (hs' (k + 1) (by omega) (by omega)).fst_eq_iff
      rw [add_assoc, one_add_one_eq_two] at this
      rw [this]
    · obtain ⟨i, h1, h2⟩ := exists_le_lt hmono (k + 1)
      have h3 : j i ≠ k + 1 := fun e => hk ((hC _).2 ⟨i, e⟩)
      obtain ⟨r, -, hr⟩ := hdir i
      have := hr (k + 1) h1 h2
      rw [add_assoc, one_add_one_eq_two] at this
      exact ⟨r, hr k (by omega) (by omega), this⟩

end Published3.Links.Geometry
