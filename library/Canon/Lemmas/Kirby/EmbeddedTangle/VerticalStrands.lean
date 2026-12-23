/-
Tangles which consist of vertical strands.
-/
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.ProductClass

/-!
# Tangles which consist of vertical strands

A tangle without closed components whose arcs are vertical and lie in the plane `y = 0` is given by
the places of its strands, from left to right, and by their directions.

## Main definitions

* `Kirby.strandRays L h`: the points and the directions of vertical strands.

## Main results

* `Kirby.exists_orientedCarrier_eq_strandRays`: the strands of a vertical tangle.
-/

open Set TangleB

namespace Kirby

variable {a : ℕ} {T : TangleB a 0}

/-- The points and the directions of vertical strands of height `h` in the plane `y = 0`.  The list
`L` gives their places, with `true` for a strand that runs downwards. -/
def strandRays (L : List (ℝ × Bool)) (h : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ p ∈ L, q.1.1 = p.1 ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 h ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
    if p.2 then q.2.2.2 < 0 else 0 < q.2.2.2}

theorem mem_image_fst_strandRays {L : List (ℝ × Bool)} {h : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ Prod.fst '' strandRays L h ↔ (∃ q ∈ L, p.1 = q.1) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 h := by
  constructor
  · rintro ⟨_, ⟨q, hq, h1, h2, h3, -⟩, rfl⟩
    exact ⟨⟨q, hq, h1⟩, h2, h3⟩
  · rintro ⟨⟨q, hq, h1⟩, h2, h3⟩
    refine ⟨(p, (0, 0, if q.2 then -1 else 1)), ⟨q, hq, h1, h2, h3, rfl, rfl, ?_⟩, rfl⟩
    cases q.2 <;> simp

/-- An arc that runs vertically in the plane `y = 0` joins the bottom to the top. -/
theorem arc_of_vertical (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (i : Fin a) :
    (∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).1 = (T.arc i 0).1) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv (T.arc i) t).2.2) ∧ (T.arc i 0).2.2 = 0 ∧
          (T.arc i 1).2.2 = T.height ∨
        (∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 < 0) ∧ (T.arc i 0).2.2 = T.height ∧
          (T.arc i 1).2.2 = 0) := by
  have hj : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.jets := fun t ht =>
    Or.inl ⟨i, t, ht, rfl⟩
  have hd := (T.arc_contDiff i).differentiable (by simp)
  have hx : ∀ t, HasDerivAt (fun t => (T.arc i t).1) (deriv (T.arc i) t).1 t := fun t => by
    rw [Curve.deriv_fst (hd t)]
    exact (hd t).fst.hasDerivAt
  have hz : ∀ t, HasDerivAt (fun t => (T.arc i t).2.2) (deriv (T.arc i) t).2.2 t := fun t => by
    rw [Curve.deriv_snd_snd (hd t)]
    exact (hd t).snd.snd.hasDerivAt
  have hzc : Continuous fun t => (deriv (T.arc i) t).2.2 :=
    ((T.arc_contDiff i).continuous_deriv (by simp)).snd.snd
  have z0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have z1 := right_mem_Icc.2 (zero_le_one' ℝ)
  have e0 := (T.arc_zero_mem i).2.2.2
  have e1 := (T.arc_one_mem i).2.2.2
  have hh := T.height_pos
  refine ⟨constant_of_has_deriv_right_zero (fun t _ => (hx t).continuousAt.continuousWithinAt)
    fun t ht => by
      have h := hx t
      rw [(hT _ (hj t (Ico_subset_Icc_self ht))).2.1] at h
      exact h.hasDerivWithinAt, ?_⟩
  obtain h | h := forall_pos_or_forall_neg_of_ne_zero hzc (p := 0) (q := 1) fun t ht e =>
    T.arc_deriv_ne_zero i t ht
      (Prod.ext (hT _ (hj t ht)).2.1 (Prod.ext (hT _ (hj t ht)).2.2 e))
  · have hm : StrictMonoOn (fun t => (T.arc i t).2.2) (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t _ => (hz t).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hz t).deriv]
          exact h t (interior_subset ht)
    have h01 : (T.arc i 0).2.2 < (T.arc i 1).2.2 := hm z0 z1 one_pos
    refine Or.inl ⟨h, ?_, ?_⟩ <;> obtain e0 | e0 := e0 <;> obtain e1 | e1 := e1 <;> linarith
  · have hm : StrictAntiOn (fun t => (T.arc i t).2.2) (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1)
        (fun t _ => (hz t).continuousAt.continuousWithinAt) fun t ht => by
          rw [(hz t).deriv]
          exact h t (interior_subset ht)
    have h01 : (T.arc i 1).2.2 < (T.arc i 0).2.2 := hm z0 z1 one_pos
    refine Or.inr ⟨h, ?_, ?_⟩ <;> obtain e0 | e0 := e0 <;> obtain e1 | e1 := e1 <;> linarith

/-- The points and the directions of an arc that runs vertically in the plane `y = 0` and has its
lower end at `x`. -/
theorem curveRays_arc_of_vertical (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0)
    {i : Fin a} {x : ℝ} {s : Bool} (hi : T.arc i (if s = false then 0 else 1) = (x, 0, 0)) :
    curveRays (T.arc i) (Icc 0 1) = {q | q.1.1 = x ∧ q.1.2.1 = 0 ∧ q.1.2.2 ∈ Icc 0 T.height ∧
      q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ if s then q.2.2.2 < 0 else 0 < q.2.2.2} := by
  have hj : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.jets := fun t ht =>
    Or.inl ⟨i, t, ht, rfl⟩
  have hh := T.height_pos
  obtain ⟨hx, h⟩ := arc_of_vertical hT i
  have hx' : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).1 = x := fun t ht => by
    have e := congrArg Prod.fst hi
    rw [hx t ht, ← show _ = x from e]
    cases s
    · simp
    · exact (hx 1 (right_mem_Icc.2 zero_le_one)).symm
  have hs : ∀ t ∈ Icc (0 : ℝ) 1,
      if s then (deriv (T.arc i) t).2.2 < 0 else 0 < (deriv (T.arc i) t).2.2 := fun t ht => by
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hi
    cases s
    · simp only [if_true] at e
      obtain h | h := h
      · simpa using h.1 t ht
      · linarith
    · simp only [Bool.true_eq_false, if_false] at e
      obtain h | h := h
      · linarith
      · simpa using h.1 t ht
  have hI : (fun t => (T.arc i t).2.2) '' Icc 0 1 = Icc 0 T.height := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact (T.snd_snd_mem_Icc_of_mem_orientedCarrier (T.jets_subset_orientedCarrier (hj t ht)))
    · have hc : ContinuousOn (fun t => (T.arc i t).2.2) (uIcc 0 1) :=
        (T.arc_contDiff i).continuous.snd.snd.continuousOn
      have h' := intermediate_value_uIcc hc
      rw [uIcc_of_le zero_le_one] at h'
      obtain h | h := h
      · rwa [h.2.1, h.2.2, uIcc_of_le hh.le] at h'
      · rwa [h.2.1, h.2.2, uIcc_of_ge hh.le] at h'
  ext q
  constructor
  · rintro ⟨t, ht, k, hk, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hT _ (hj t ht)
    refine ⟨hx' t ht, h1, hI.subset ⟨t, ht, rfl⟩, by simp [show (deriv (T.arc i) t).1 = 0 from h2],
      by simp [show (deriv (T.arc i) t).2.1 = 0 from h3], ?_⟩
    have h := hs t ht
    cases s
    · simp only [Bool.false_eq_true, if_false] at h ⊢
      exact mul_pos hk h
    · simp only [if_true] at h ⊢
      exact mul_neg_of_pos_of_neg hk h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨t, ht, e⟩ := hI.superset h3
    obtain ⟨g1, g2, g3⟩ := hT _ (hj t ht)
    have h := hs t ht
    have hne : (deriv (T.arc i) t).2.2 ≠ 0 := by split_ifs at h <;> linarith
    refine ⟨t, ht, q.2.2.2 / (deriv (T.arc i) t).2.2, ?_, Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · cases s
      · simp only [Bool.false_eq_true, if_false] at h h6
        exact div_pos h6 h
      · simp only [if_true] at h h6
        exact div_pos_of_neg_of_neg h6 h
    · rw [h1, hx' t ht]
    · rw [h2, ← show _ = (0 : ℝ) from g1]
    · exact e.symm
    · rw [h4, Prod.smul_fst, show (deriv (T.arc i) t).1 = 0 from g2, smul_zero]
    · rw [h5, Prod.smul_snd, Prod.smul_fst, show (deriv (T.arc i) t).2.1 = 0 from g3, smul_zero]
    · rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hne]

/-- **Vertical strands.**  A tangle whose arcs run vertically in the plane `y = 0` consists of
vertical strands. -/
theorem exists_orientedCarrier_eq_strandRays
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) :
    ∃ L : List (ℝ × Bool), L.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.1 < T.width) ∧ T.orientedCarrier = strandRays L T.height := by
  obtain ⟨L, hs, hm, -⟩ := T.exists_list_faceWord_eq_map_snd false
  simp only [Bool.false_eq_true, if_false] at hm
  refine ⟨L, hs, fun p hp => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (hm p.1 p.2).1 hp
    exact T.fst_mem_Ioo_of_arc_eq hi
  rw [orientedCarrier_eq_iUnion_arc]
  ext q
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨x, s, h⟩ : ∃ x s, T.arc i (if s = false then 0 else 1) = (x, 0, 0) := by
      obtain ⟨-, ⟨-, h, -⟩ | ⟨-, -, h⟩⟩ := arc_of_vertical hT i
      · exact ⟨_, false, Prod.ext rfl (Prod.ext (T.arc_zero_mem i).2.2.1 h)⟩
      · exact ⟨_, true, Prod.ext rfl (Prod.ext (T.arc_one_mem i).2.2.1 h)⟩
    exact ⟨(x, s), (hm x s).2 ⟨i, h⟩, (curveRays_arc_of_vertical hT h).subset hi⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨i, hi⟩ := (hm p.1 p.2).1 hp
    exact ⟨i, (curveRays_arc_of_vertical hT hi).superset h⟩

end Kirby
