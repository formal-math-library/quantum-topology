import Canon.Lemmas.Links2.Graph.Irreducible
import Canon.Lemmas.Links2.Graph.PuncturedTorus
import Canon.Published2.GraphMap.Efficient
import Canon.Published2.GraphRealization.Map

/-!
# The cat map as a map of two loops

The linear map `(z, w) ↦ (z² w, z w)` of the torus without the point `(1, 1)` is homotopic to a map
of two loops `a` and `b` that runs along them in one direction.

## Main definitions and results

* `Published2.GraphMap.catMap`: the map `a ↦ a a b`, `b ↦ a b`.
* `Published2.GraphMap.isEfficient_catMap`, `isIrreducible_catMap`: it is efficient and irreducible.
* `Published2.GraphMap.exists_homotopy_catMap`: the homotopy to the linear map.
-/

noncomputable section

namespace Published2.GraphMap

open Set unitInterval Graph Realization Published2.FatGraph GraphHomology

/-- The self-map of the two loops `a` and `b` on the torus that takes `a` to `a a b` and `b` to
`a b`. -/
def catMap : GraphMap torusLoops.toLinkGraph torusLoops.toLinkGraph where
  onVertex x := x
  onEdge := ![[0, 0, 1], [0, 1], [3, 2, 2], [3, 2]]
  isEdgePath_onEdge i := by fin_cases i <;> simp [Graph.IsEdgePath]
  onEdge_reverse := by decide

/-- The homotopy, with the parameter `s`, from the path on the torus that runs `n - 1` times along
the first loop and once along the second one, to a path that runs straight. -/
private def straighten (n : ℕ) (s t : ℝ) : Circle × Circle :=
  torusPoint ((1 - s) * min (5 - 2 * n * (1 - t)) 3 + s * (3 - 2 * (n - 1) * (1 - t)))
    ((1 - s) * max 1 (3 - 2 * n * (1 - t)) + s * (2 * t))

/-- The homotopy avoids the origin. -/
private theorem straighten_ne {n : ℕ} (hn : n = 2 ∨ n = 3) (s t : I) :
    straighten n s t ≠ (1, 1) := by
  obtain ⟨s, hs0, hs1⟩ := s
  obtain ⟨t, ht0, ht1⟩ := t
  rw [← torusPoint_zero]
  intro h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := torusPoint_eq_iff.1 h
  have h0 := mul_nonneg hs0 ht0
  have h1 := mul_nonneg hs0 (sub_nonneg.2 ht1)
  have h2 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1)
  have key {c : ℤ} {i j : ℤ} (hi : (i : ℝ) < c) (hj : (c : ℝ) < j) : i < c ∧ c < j :=
    ⟨by exact_mod_cast hi, by exact_mod_cast hj⟩
  simp only at ha hb
  rcases le_total (n * (1 - t)) 1 with h | h
  · have h3 := mul_nonneg hs0 (sub_nonneg.2 h)
    rw [min_eq_right (by linarith)] at ha
    rw [max_eq_right (by linarith)] at hb
    obtain rfl : a = 1 := by
      have := key (c := a) (i := 0) (j := 2)
        (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
        (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
      omega
    have := key (c := b) (i := 0) (j := 1)
      (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
      (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
    omega
  · have h3 := mul_nonneg hs0 (sub_nonneg.2 h)
    rw [min_eq_left (by linarith)] at ha
    rw [max_eq_left (by linarith)] at hb
    obtain rfl : b = 0 := by
      have := key (c := b) (i := -1) (j := 1)
        (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
        (by rcases hn with rfl | rfl <;> push_cast at * <;> linarith)
      omega
    obtain rfl : s = 1 := by push_cast at hb; linarith
    obtain rfl : t = 0 := by push_cast at hb; linarith
    have h5 : ((2 * a : ℤ) : ℝ) = (5 - 2 * n : ℤ) := by push_cast; linarith
    have h6 : 2 * a = 5 - 2 * n := by exact_mod_cast h5
    omega

/-- The first stage of the homotopy runs along the first loop. -/
private theorem straighten_zero_fst {n i : ℕ} (hi : i + 2 ≤ n) {t u : I}
    (hu : (n : ℝ) * t = i + u) : torusPoint (2 * u - 1) 1 = straighten n 0 t := by
  have h : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  rw [straighten, min_eq_left (by linarith [u.2.2]), max_eq_left (by linarith [u.2.2])]
  exact torusPoint_eq_iff.2 ⟨⟨n - i - 3, by push_cast; linarith⟩, 0, by push_cast; ring⟩

/-- In the end it runs along the second loop. -/
private theorem straighten_zero_snd {n i : ℕ} (hi : i + 1 = n) {t u : I}
    (hu : (n : ℝ) * t = i + u) : torusPoint (-1) (2 * u - 1) = straighten n 0 t := by
  have h : (i : ℝ) + 1 = n := by exact_mod_cast hi
  rw [straighten, min_eq_right (by linarith [u.2.1]), max_eq_right (by linarith [u.2.1])]
  exact torusPoint_eq_iff.2 ⟨⟨-2, by push_cast; ring⟩, -1, by push_cast; linarith⟩

/-- The homotopy, as a path of paths on the torus without the origin. -/
private def strand {n : ℕ} (hn : n = 2 ∨ n = 3) :
    C(I, C(I, ↥({(1, 1)}ᶜ : Set (Circle × Circle)))) :=
  ContinuousMap.curry ⟨fun p => ⟨straighten n p.2 p.1, straighten_ne hn p.2 p.1⟩, by
    unfold straighten torusPoint
    fun_prop⟩

private theorem strand_zero {n : ℕ} (hn : n = 2 ∨ n = 3) (s : I) :
    (strand hn 0 s : Circle × Circle) = torusPoint 1 (1 - s) := by
  refine torusPoint_eq_iff.2 ⟨⟨2 - n, ?_⟩, 0, ?_⟩ <;> rcases hn with rfl | rfl <;> norm_num
  ring

private theorem strand_one {n : ℕ} (hn : n = 2 ∨ n = 3) (s : I) :
    (strand hn 1 s : Circle × Circle) = torusPoint 1 (1 - s) := by
  refine torusPoint_eq_iff.2 ⟨⟨1, ?_⟩, 1, ?_⟩ <;> norm_num <;> ring

/-- The homotopy from the map of the two loops to the cat map. -/
private def homotopy :
    C(Realization torusLoops.toLinkGraph, C(I, ↥({(1, 1)}ᶜ : Set (Circle × Circle)))) :=
  Realization.lift (fun _ => strand (.inr rfl : 3 = 2 ∨ 3 = 3) 0)
    ![strand (.inr rfl : 3 = 2 ∨ 3 = 3), strand (.inl rfl : 2 = 2 ∨ 2 = 3),
      fun t => strand (.inr rfl : 3 = 2 ∨ 3 = 3) (σ t),
      fun t => strand (.inl rfl : 2 = 2 ∨ 2 = 3) (σ t)]
    (fun e => by
      fin_cases e <;> refine ContinuousMap.ext fun s => Subtype.ext ?_ <;>
        simp [strand_zero, strand_one])
    (fun e t => by fin_cases e <;> simp [torusLoops])
    fun e => by
      fin_cases e
      exacts [(strand _).continuous, (strand _).continuous,
        (strand _).continuous.comp continuous_symm, (strand _).continuous.comp continuous_symm]

/-- At every time the map runs along one of the loops of an edge path. -/
private theorem exists_realize_catMap (e : Fin 4) (t : I) :
    ∃ i, ∃ hi : i < (catMap.onEdge e).length, ∃ u : I, ((catMap.onEdge e).length : ℝ) * t = i + u ∧
      catMap.realize (edgePoint _ e t) = edgePoint _ (catMap.onEdge e)[i] u := by
  suffices ∃ i, ∃ _ : i < (catMap.onEdge e).length,
      ∃ u : I, ((catMap.onEdge e).length : ℝ) * t = i + u from this.imp fun i ⟨hi, u, hu⟩ =>
    ⟨hi, u, hu, (congrArg (motion _ _ (catMap.onEdge e)) hu).trans
      (motion_add (catMap.isEdgePath_onEdge e) hi u)⟩
  have hn := (by decide : ∀ e, 0 < (catMap.onEdge e).length) e
  generalize (catMap.onEdge e).length = n at hn
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases t.2.2.lt_or_eq with ht | ht
  · have h1 : 0 ≤ (n : ℝ) * t := mul_nonneg h0.le t.2.1
    exact ⟨⌊(n : ℝ) * t⌋₊, (Nat.floor_lt h1).2 (mul_lt_of_lt_one_right h0 ht),
      ⟨n * t - ⌊(n : ℝ) * t⌋₊, sub_nonneg.2 (Nat.floor_le h1),
        by linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]⟩, (add_sub_cancel _ _).symm⟩
  · exact ⟨n - 1, Nat.sub_lt hn one_pos, 1, by simp [ht, Nat.cast_pred hn]⟩

/-- **The cat map.** On the torus without the point `(1, 1)`, the map `a ↦ a a b`, `b ↦ a b` of the
two loops is homotopic to the linear map `(z, w) ↦ (z² w, z w)`. -/
theorem exists_homotopy_catMap :
    ∃ (e : Thickening torusLoops ≃ₜ ↥({(1, 1)}ᶜ : Set (Circle × Circle)))
      (h : C(I × Realization torusLoops.toLinkGraph, ↥({(1, 1)}ᶜ : Set (Circle × Circle)))), ∀ p,
        h (0, p) = e (spine torusLoops (catMap.realize p)) ∧
          ∀ z w, (e (spine torusLoops p) : Circle × Circle) = (z, w) →
            (h (1, p) : Circle × Circle) = (z ^ 2 * w, z * w) := by
  have hc {x y : ℝ} {z w : Circle} (h : torusPoint x y = (z, w)) :
      torusPoint (2 * x + y) (x + y) = (z ^ 2 * w, z * w) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [torusPoint, mul_add, Circle.exp_add, sq, two_mul]
  obtain ⟨e, he⟩ := exists_homeomorph_torusLoops
  refine ⟨e, homotopy.uncurry.comp .prodSwap, fun p => ?_⟩
  obtain ⟨b, rfl | rfl, t, rfl⟩ := exists_edgePoint_torusLoops p
  · refine ⟨Subtype.ext ?_, fun z w h => Eq.trans ?_ (hc ((he t).1.symm.trans h))⟩
    · obtain ⟨i, hi, u, hu, hp⟩ := exists_realize_catMap 0 t
      rw [hp]
      change i < 3 at hi
      interval_cases i
      exacts [((he u).1.trans (straighten_zero_fst (by decide) hu)).symm,
        ((he u).1.trans (straighten_zero_fst (by decide) hu)).symm,
        ((he u).2.trans (straighten_zero_snd (by decide) hu)).symm]
    · exact torusPoint_eq_iff.2 ⟨⟨0, by norm_num; ring⟩, 0, by norm_num⟩
  · refine ⟨Subtype.ext ?_, fun z w h => Eq.trans ?_ (hc ((he t).2.symm.trans h))⟩
    · obtain ⟨i, hi, u, hu, hp⟩ := exists_realize_catMap 1 t
      rw [hp]
      change i < 2 at hi
      interval_cases i
      exacts [((he u).1.trans (straighten_zero_fst (by decide) hu)).symm,
        ((he u).2.trans (straighten_zero_snd (by decide) hu)).symm]
    · exact torusPoint_eq_iff.2 ⟨⟨2, by norm_num; ring⟩, 1, by norm_num; ring⟩

/-- The powers of the map run along the loops in one direction. -/
theorem isEfficient_catMap : catMap.IsEfficient := by
  have h (n : ℕ) (e : Fin 4) : ∀ k ∈ catMap.mapPath^[n] [e], (k < 2 ↔ e < 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro k hk
      rw [Function.iterate_succ_apply', mapPath, List.mem_flatMap] at hk
      obtain ⟨j, hj, hk⟩ := hk
      exact ((by decide : ∀ j, ∀ k ∈ catMap.onEdge j, (k < 2 ↔ j < 2)) j k hk).trans (ih j hj)
  refine fun n e => List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b p q hp hb => ?_
  have h1 := (h n e a (by simp [hp])).trans (h n e b (by simp [hp])).symm
  rw [hb] at h1
  exact (by decide : ∀ a, ¬ (a < 2 ↔ torusLoops.reverse a < 2)) a h1

/-- The images of the two loops run along both loops. -/
theorem isIrreducible_catMap : catMap.IsIrreducible := by
  refine (isIrreducible_iff catMap (by decide)).2 fun A ⟨e, he⟩ hr hA => ?_
  have h (e : Fin 4) (he : e ∈ A) : ∀ k, k ∈ A := fun k => by
    rcases (by decide : ∀ e k : Fin 4, k ∈ catMap.onEdge e ∨ torusLoops.reverse k ∈ catMap.onEdge e)
      e k with hk | hk
    · exact hA e he k hk
    · exact torusLoops.reverse_reverse k ▸ hr _ (hA e he _ hk)
  exact Set.eq_univ_of_forall (h e he)

end Published2.GraphMap

end
