/-
Lemmas on the routes of paths in triangulated surfaces.
-/
import Canon.Lemmas.Links2.TriangulatedPath.Segment
import Canon.Published2.TriangulatedPath.Route

/-!
# Lemmas on routes

* `Published2.TriangulatedPath.HasRoute.ne_nil`, `HasRoute.source_mem`, `HasRoute.target_mem`: a
  route has at least one step; the path starts on its first edge and ends on its last edge.
* `Published2.TriangulatedPath.hasRoute_segment`: the image in a face of a segment between two
  different sides has a route of one step.
* `Published2.TriangulatedPath.HasRoute.trans`: routes of consecutive paths are appended.
* `Published2.TriangulatedPath.HasRoute.symm`: the route of the reversed path.
* `Published2.TriangulatedPath.HasRoute.unique`: a path has one route at most.
-/

open Set unitInterval

namespace Published2

namespace TriangulatedPath

open Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- A route has at least one step. -/
theorem HasRoute.ne_nil {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) : l ≠ [] := by
  rintro rfl
  obtain ⟨-, t, -, t0, t1, -⟩ := h
  exact zero_ne_one (t0.symm.trans t1)

/-- A path with a route starts on the first edge of the route. -/
theorem HasRoute.source_mem {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) : x ∈ T.edgeSet (T.side (l.head h.ne_nil).1 (l.head h.ne_nil).2.1) := by
  have hl := List.length_pos_iff.2 h.ne_nil
  obtain ⟨-, t, δ, t0, -, H⟩ := id h
  obtain ⟨h1, -, h3, -, -, h6⟩ := H 0 hl
  have h7 := h6 _ ⟨le_rfl, h1.le⟩
  rw [t0, Path.extend_zero] at h7
  rw [t0] at h3
  have h8 := T.faceMap_mem_edgeSet (f := l[0].1) h3
  rw [h7] at h8
  rw [List.head_eq_getElem]
  exact h8

/-- A path with a route ends on the last edge of the route. -/
theorem HasRoute.target_mem {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) :
    y ∈ T.edgeSet (T.side (l.getLast h.ne_nil).1 (l.getLast h.ne_nil).2.2) := by
  have hl := List.length_pos_iff.2 h.ne_nil
  obtain ⟨-, t, δ, -, t1, H⟩ := id h
  obtain ⟨h1, -, -, h4, -, h6⟩ := H (l.length - 1) (by omega)
  have h7 := h6 _ ⟨h1.le, le_rfl⟩
  rw [Nat.sub_add_cancel hl, t1] at h4 h7
  rw [Path.extend_one] at h7
  have h8 := T.faceMap_mem_edgeSet (f := l[l.length - 1].1) h4
  rw [h7] at h8
  rw [List.getLast_eq_getElem]
  exact h8

/-- The image in a face of a segment between two different sides has a route of one step. -/
theorem hasRoute_segment (f : F) {x y : idealTriangle} {a b : Fin 3}
    (hx : (x : Fin 3 → ℝ) (a + 2) = 0) (hy : (y : Fin 3 → ℝ) (b + 2) = 0) (hab : a ≠ b) :
    HasRoute T ((trianglePath x y).map (T.continuous_faceMap f)) [(f, a, b)] := by
  refine ⟨List.isChain_singleton _, fun i => i, fun _ => (trianglePath x y).extend, Nat.cast_zero,
    by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, List.getElem_cons_zero, Path.extend_zero,
    Path.extend_one]
  refine ⟨zero_lt_one, (trianglePath x y).continuous_extend.continuousOn, hx, hy, fun r hr k => ?_,
    fun r hr => ?_⟩
  · rw [Path.extend_apply _ ⟨hr.1.le, hr.2.le⟩]
    exact trianglePath_pos hx hy hab hr.1 hr.2 k
  · rw [Path.extend_apply _ hr, Path.extend_apply _ hr]
    rfl

/-- A sequence that increases at every step up to `n` is strictly increasing up to `n`. -/
private theorem lt_of_steps {t : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, t i < t (i + 1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) : t i < t j := by
  induction j, hij using Nat.le_induction with
  | base => exact h i hj
  | succ j hij ih => exact (ih (by omega)).trans (h j hj)

private theorem le_of_steps {t : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, t i < t (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j :=
  hij.lt_or_eq.elim (fun hlt => (lt_of_steps h hlt hj).le) fun he => he ▸ le_rfl

/-- Routes of consecutive paths are appended, if the second path leaves the edge on the other side.
-/
theorem HasRoute.trans {x y z : S} {γ : Path x y} {γ' : Path y z} {l l' : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) (h' : HasRoute T γ' l')
    (hc : ∀ s ∈ l.getLast?, ∀ s' ∈ l'.head?,
      T.side s.1 s.2.2 = T.side s'.1 s'.2.1 ∧ (s.1, s.2.2) ≠ (s'.1, s'.2.1)) :
    HasRoute T (γ.trans γ') (l ++ l') := by
  obtain ⟨hl, t, δ, t0, t1, H⟩ := h
  obtain ⟨hl', t', δ', t0', t1', H'⟩ := h'
  have hs : ∀ i < l.length, t i < t (i + 1) := fun i hi => (H i hi).1
  have hs' : ∀ i < l'.length, t' i < t' (i + 1) := fun i hi => (H' i hi).1
  set τ : ℕ → ℝ := fun i => if i < l.length then t i / 2 else (t' (i - l.length) + 1) / 2 with hτ
  have τ1 : ∀ i ≤ l.length, τ i = t i / 2 := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · exact if_pos h
    · simp only [hτ, lt_irrefl, if_false, Nat.sub_self, t0', t1, zero_add]
  have τ2 : ∀ i, τ (l.length + i) = (t' i + 1) / 2 := by
    intro i
    simp only [hτ, if_neg (Nat.not_lt.2 (Nat.le_add_right _ i)), Nat.add_sub_cancel_left]
  refine ⟨List.isChain_append.2 ⟨hl, hl', hc⟩, τ,
    fun i r => if i < l.length then δ i (2 * r) else δ' (i - l.length) (2 * r - 1), ?_, ?_, ?_⟩
  · rw [τ1 0 (Nat.zero_le _), t0, zero_div]
  · rw [List.length_append, τ2, t1']
    norm_num
  intro i hi
  rcases lt_or_ge i l.length with h | h
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H i h
    have hle : t (i + 1) ≤ 1 := t1 ▸ le_of_steps hs h le_rfl
    rw [τ1 i h.le, τ1 (i + 1) h]
    simp only [if_pos h, List.getElem_append_left h, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
    have hm : MapsTo (fun r : ℝ => 2 * r) (Icc (t i / 2) (t (i + 1) / 2)) (Icc (t i) (t (i + 1))) :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨by linarith, h2.comp (by fun_prop) hm, h3, h4, fun r hr => h5 _ ⟨?_, ?_⟩,
      fun r hr => ?_⟩
    · linarith [hr.1]
    · linarith [hr.2]
    · rw [h6 _ (hm hr), Path.extend_trans_of_le_half _ _ (by linarith [hr.2])]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hj : j < l'.length := by simpa using hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H' j hj
    have hle : 0 ≤ t' j := t0' ▸ le_of_steps hs' (Nat.zero_le j) hj.le
    have e : ∀ u : ℝ, 2 * ((u + 1) / 2) - 1 = u := fun u => by ring
    rw [add_assoc, τ2, τ2]
    simp only [if_neg (Nat.not_lt.2 h), List.getElem_append_right h, Nat.add_sub_cancel_left, e]
    have hm : MapsTo (fun r : ℝ => 2 * r - 1) (Icc ((t' j + 1) / 2) ((t' (j + 1) + 1) / 2))
        (Icc (t' j) (t' (j + 1))) := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨by linarith, h2.comp (by fun_prop) hm, h3, h4, fun r hr => h5 _ ⟨?_, ?_⟩,
      fun r hr => ?_⟩
    · linarith [hr.1]
    · linarith [hr.2]
    · rw [h6 _ (hm hr), Path.extend_trans_of_half_le _ _ (by linarith [hr.1])]

/-- The reversed path passes through the same faces in the reverse order. -/
theorem HasRoute.symm {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)} (h : HasRoute T γ l) :
    HasRoute T γ.symm (l.map fun s => (s.1, s.2.2, s.2.1)).reverse := by
  obtain ⟨hl, t, δ, t0, t1, H⟩ := h
  refine ⟨?_, fun i => 1 - t (l.length - i), fun i r => δ (l.length - 1 - i) (1 - r), ?_, ?_, ?_⟩
  · rw [List.isChain_reverse, List.isChain_map]
    exact hl.imp fun s s' h => ⟨h.1.symm, h.2.symm⟩
  · simp [t1]
  · simp [t0]
  intro i hi
  rw [List.length_reverse, List.length_map] at hi
  obtain ⟨j, hj⟩ : ∃ j, l.length = i + 1 + j := Nat.exists_eq_add_of_le hi
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H j (by omega)
  have e1 : l.length - i = j + 1 := by omega
  have e2 : l.length - (i + 1) = j := by omega
  have e3 : l.length - 1 - i = j := by omega
  simp only [List.getElem_reverse, List.getElem_map, List.length_map, e1, e2, e3, sub_sub_cancel]
  have hm : MapsTo (fun r : ℝ => 1 - r) (Icc (1 - t (j + 1)) (1 - t j)) (Icc (t j) (t (j + 1))) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨by linarith, h2.comp (by fun_prop) hm, h4, h3, fun r hr => h5 _ ⟨?_, ?_⟩, fun r hr => ?_⟩
  · linarith [hr.2]
  · linarith [hr.1]
  · rw [h6 _ (hm hr), Path.extend_symm_apply]

/-- The path meets the edges of the triangulation exactly at the times at which it is cut. -/
private theorem mem_edge_iff {x y : S} {γ : Path x y} {l : List (F × Fin 3 × Fin 3)} {t : ℕ → ℝ}
    {δ : ℕ → ℝ → idealTriangle} (t0 : t 0 = 0) (t1 : t l.length = 1)
    (H : ∀ (i : ℕ) (hi : i < l.length), t i < t (i + 1) ∧
        ContinuousOn (δ i) (Icc (t i) (t (i + 1))) ∧
        (δ i (t i) : Fin 3 → ℝ) (l[i].2.1 + 2) = 0 ∧
        (δ i (t (i + 1)) : Fin 3 → ℝ) (l[i].2.2 + 2) = 0 ∧
        (∀ r ∈ Ioo (t i) (t (i + 1)), ∀ k, 0 < (δ i r : Fin 3 → ℝ) k) ∧
        ∀ r ∈ Icc (t i) (t (i + 1)), T.faceMap l[i].1 (δ i r) = γ.extend r) (r : ℝ) :
    r ∈ (Finset.range (l.length + 1)).image t ↔
      r ∈ Icc (0 : ℝ) 1 ∧ ∃ e, γ.extend r ∈ T.edgeSet e := by
  have hs : ∀ i < l.length, t i < t (i + 1) := fun i hi => (H i hi).1
  have hn : l.length ≠ 0 := fun h => by
    rw [h, t0] at t1
    exact zero_ne_one t1
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine ⟨⟨t0 ▸ le_of_steps hs (Nat.zero_le i) hi', t1 ▸ le_of_steps hs hi' le_rfl⟩, ?_⟩
    rcases hi'.lt_or_eq with h | h
    · obtain ⟨h1, -, h3, -, -, h6⟩ := H i h
      exact ⟨_, h6 _ ⟨le_rfl, h1.le⟩ ▸ T.faceMap_mem_edgeSet h3⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h ▸ hn : i ≠ 0)
      obtain ⟨h1, -, -, h4, -, h6⟩ := H j (by omega)
      exact ⟨_, h6 _ ⟨h1.le, le_rfl⟩ ▸ T.faceMap_mem_edgeSet h4⟩
  · rintro ⟨hr, e, he⟩
    have key : ∀ n ≤ l.length, r ≤ t n → ∃ i ∈ Finset.range (l.length + 1), t i = r := by
      intro n
      induction n with
      | zero => exact fun _ h => ⟨0, by simp, le_antisymm (t0 ▸ hr.1) h⟩
      | succ n ih =>
        intro hn h
        rcases le_or_gt r (t n) with h' | h'
        · exact ih (by omega) h'
        · rcases h.lt_or_eq with h | h
          · obtain ⟨-, -, -, -, h5, h6⟩ := H n hn
            rw [← h6 r ⟨h'.le, h.le⟩] at he
            exact absurd he (T.faceMap_notMem_edgeSet_of_pos (h5 r ⟨h', h⟩) e)
          · exact ⟨n + 1, by simpa using hn, h.symm⟩
    exact key _ le_rfl (t1 ▸ hr.2)

/-- A path has one route at most. -/
theorem HasRoute.unique {x y : S} {γ : Path x y} {l l' : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ l) (h' : HasRoute T γ l') : l = l' := by
  obtain ⟨-, t, δ, t0, t1, H⟩ := h
  obtain ⟨-, t', δ', t0', t1', H'⟩ := h'
  have hs : ∀ i < l.length, t i < t (i + 1) := fun i hi => (H i hi).1
  have hs' : ∀ i < l'.length, t' i < t' (i + 1) := fun i hi => (H' i hi).1
  have hmono : StrictMono fun i : Fin (l.length + 1) => t i :=
    fun i j hij => lt_of_steps hs hij (Nat.lt_succ_iff.1 j.2)
  have hmono' : StrictMono fun i : Fin (l'.length + 1) => t' i :=
    fun i j hij => lt_of_steps hs' hij (Nat.lt_succ_iff.1 j.2)
  have himg : (Finset.range (l.length + 1)).image t = (Finset.range (l'.length + 1)).image t' := by
    ext r
    rw [mem_edge_iff t0 t1 H, mem_edge_iff t0' t1' H']
  have hc : ((Finset.range (l.length + 1)).image t).card = l.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact congrArg Fin.val (hmono.injective (a₁ := ⟨i, Finset.mem_range.1 hi⟩)
      (a₂ := ⟨j, Finset.mem_range.1 hj⟩) hij)
  have hc' : ((Finset.range (l'.length + 1)).image t').card = l'.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact congrArg Fin.val (hmono'.injective (a₁ := ⟨i, Finset.mem_range.1 hi⟩)
      (a₂ := ⟨j, Finset.mem_range.1 hj⟩) hij)
  have hlen : l.length = l'.length := by
    rw [himg, hc'] at hc
    omega
  have ht : ∀ i ≤ l.length, t i = t' i := by
    intro i hi
    have e1 := Finset.orderEmbOfFin_unique hc
      (fun j : Fin (l.length + 1) => Finset.mem_image_of_mem t (Finset.mem_range.2 j.2)) hmono
    have e2 := Finset.orderEmbOfFin_unique hc (f := fun j : Fin (l.length + 1) => t' j)
      (fun j => himg ▸ Finset.mem_image_of_mem t' (Finset.mem_range.2 (hlen ▸ j.2)))
      (fun i j hij => lt_of_steps hs' hij (hlen ▸ Nat.lt_succ_iff.1 j.2))
    exact congrFun (e1.trans e2.symm) ⟨i, Nat.lt_succ_iff.2 hi⟩
  refine List.ext_getElem hlen fun i hi hi' => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H i hi
  obtain ⟨-, h2', h3', h4', -, h6'⟩ := H' i hi'
  rw [← ht i hi.le, ← ht (i + 1) hi] at h2' h6'
  rw [← ht i hi.le] at h3'
  rw [← ht (i + 1) hi] at h4'
  have heq : ∀ r ∈ Ioo (t i) (t (i + 1)), l[i].1 = l'[i].1 ∧ δ i r = δ' i r := fun r hr =>
    T.eq_of_faceMap_eq_of_pos (h5 r hr)
      ((h6 r (Ioo_subset_Icc_self hr)).trans (h6' r (Ioo_subset_Icc_self hr)).symm)
  have hE : EqOn (δ i) (δ' i) (Icc (t i) (t (i + 1))) :=
    EqOn.of_subset_closure (fun r hr => (heq r hr).2) h2 h2' Ioo_subset_Icc_self
      (closure_Ioo h1.ne).ge
  obtain ⟨r, hr⟩ := exists_between h1
  rw [hE ⟨le_rfl, h1.le⟩] at h3
  rw [hE ⟨h1.le, le_rfl⟩] at h4
  exact Prod.ext (heq r hr).1
    (Prod.ext (side_unique (δ' i _).2 h3 h3') (side_unique (δ' i _).2 h4 h4'))

end TriangulatedPath

end Published2
