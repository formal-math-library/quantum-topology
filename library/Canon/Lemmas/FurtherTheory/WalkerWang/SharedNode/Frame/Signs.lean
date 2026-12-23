/-
The signs of the determinants at a node in the frame of the splitting.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Axes
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Model

/-!
# Signs in the frame

The code of five vectors at a node and the vector towards the viewer begins with the signs of
forms in the components of the splitting, and its turns vanish exactly for opposite vectors.

## Main results

* `FurtherTheory.WalkerWang.Frame.signCode_form`: the sign of a form is as computed.
* `FurtherTheory.WalkerWang.Frame.turn_ne_zero`: transverse vectors are seen transverse.
* `FurtherTheory.WalkerWang.Frame.vectorCode_mem`: the code completes the entry of the node.
-/

namespace FurtherTheory.WalkerWang.Frame

open HigherFusion.WalkerWang SignTable

/-- The sign of an integer. -/
theorem signCode_intCast (a : ℤ) : signCode (a : ℝ) = intSign a := by
  unfold signCode intSign
  simp only [Int.cast_pos, Int.cast_lt_zero]

/-- A combination of positive numbers with nonnegative weights, not all zero, is positive. -/
theorem weighted_pos {p q r u v w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 0 < p + q + r) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) : 0 < p * u + q * v + r * w := by
  have hm : 0 < min u (min v w) := lt_min hu (lt_min hv hw)
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left u (min v w)) hp,
    mul_le_mul_of_nonneg_left ((min_le_right u (min v w)).trans (min_le_left v w)) hq,
    mul_le_mul_of_nonneg_left ((min_le_right u (min v w)).trans (min_le_right v w)) hr,
    mul_pos h hm]

/-- **The sign of a form**, where the table of cases fixes it. -/
theorem signCode_form {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (F : ℤ × ℤ × ℤ × ℤ) (h : formSign (signCode (x + y - z)) F ≠ 3) :
    signCode ((F.1 : ℝ) + F.2.1 * x + F.2.2.1 * y + F.2.2.2 * z) =
      formSign (signCode (x + y - z)) F := by
  obtain ⟨k, a, b, c⟩ := F
  simp only [formSign] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5
  · obtain ⟨rfl, rfl, rfl⟩ := h1
    simp [signCode_intCast]
  all_goals first | exact absurd rfl h | skip
  all_goals
    obtain rfl : k = 0 := not_not.1 h2
  · obtain ⟨e1, e2, e3⟩ := h3
    refine (signCode_eq_one _).2 ?_
    have e1' : (0 : ℝ) ≤ (a : ℝ) + b + c := by exact_mod_cast e1
    have e2' : (0 : ℝ) ≤ (b : ℝ) + c := by exact_mod_cast e2
    have e3' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast e3
    have : (0 : ℝ) < ((a : ℝ) + b + c) + ((b : ℝ) + c) + c := by
      exact_mod_cast (show (0 : ℤ) < (a + b + c) + (b + c) + c by omega)
    rw [Int.cast_zero, show (0 : ℝ) + a * x + b * y + c * z =
      ((a : ℝ) + b + c) * x + ((b : ℝ) + c) * (y - x) + c * (z - y) by ring]
    exact weighted_pos e1' e2' e3' this hx (sub_pos.2 hxy) (sub_pos.2 hyz)
  · obtain ⟨e1, e2, e3⟩ := h4
    refine (signCode_eq_two _).2 ?_
    have e1' : (a : ℝ) + b + c ≤ 0 := by exact_mod_cast e1
    have e2' : (b : ℝ) + c ≤ 0 := by exact_mod_cast e2
    have e3' : (c : ℝ) ≤ 0 := by exact_mod_cast e3
    have : ((a : ℝ) + b + c) + ((b : ℝ) + c) + c < 0 := by
      exact_mod_cast (show (a + b + c) + (b + c) + c < (0 : ℤ) by omega)
    rw [Int.cast_zero, show (0 : ℝ) + a * x + b * y + c * z =
      -(-((a : ℝ) + b + c) * x + -((b : ℝ) + c) * (y - x) + -(c : ℝ) * (z - y)) by ring,
      neg_lt_zero]
    exact weighted_pos (neg_nonneg.2 e1') (neg_nonneg.2 e2') (neg_nonneg.2 e3') (by linarith)
      hx (sub_pos.2 hxy) (sub_pos.2 hyz)
  · obtain ⟨rfl, rfl⟩ := h5
    rw [show ((0 : ℤ) : ℝ) + (a : ℝ) * x + (a : ℝ) * y + ((-a : ℤ) : ℝ) * z =
        (x + y - z) * a by push_cast; ring, signCode_mul, signCode_intCast]

/-- Whether a form has a fixed sign does not depend on the sign of `r₀ + r₁ - r₂`. -/
theorem formSign_ne_three (a : ℝ) {F : ℤ × ℤ × ℤ × ℤ} (h : formSign 1 F ≠ 3) :
    formSign (signCode a) F ≠ 3 := by
  obtain ⟨k, x, y, z⟩ := F
  simp only [formSign] at h ⊢
  split_ifs at h ⊢ <;> first | exact h | skip
  have hmul : ∀ u v : ℕ, signMul u v ≠ 3 := fun u v => by
    unfold signMul
    omega
  exact hmul _ _

/-- The number with given digits, its first one split off. -/
theorem digitSum_succ' (s : ℕ → ℕ) (n : ℕ) :
    digitSum s (n + 1) = s 0 + 4 * digitSum (fun i => s (i + 1)) n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    rw [show digitSum s (n + 1 + 1) = digitSum s (n + 1) + s (n + 1) * 4 ^ (n + 1) from rfl, ih,
      show digitSum (fun i => s (i + 1)) (n + 1) =
        digitSum (fun i => s (i + 1)) n + s (n + 1) * 4 ^ n from rfl, pow_succ]
    ring

/-- Equal digits give equal numbers. -/
theorem digitSum_congr {s t : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, s i = t i) :
    digitSum s n = digitSum t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [digitSum, ih fun i hi => h i (by omega), h n (by omega)]

/-- The code of a list of forms by its digits. -/
theorem formsCode_eq (e s : ℕ) (L : List (ℤ × ℤ × ℤ × ℤ)) :
    formsCode e s L =
      digitSum (fun i => signMul e (formSign s (L.getD i (0, 0, 0, 0)))) L.length := by
  induction L with
  | nil => rfl
  | cons F L ih =>
    rw [List.length_cons, digitSum_succ', formsCode, ih]
    simp

/-- The bits of the mask of opposite pairs. -/
theorem oppositeMask_bit (V : List FrameVector) :
    ∀ (L : List (ℕ × ℕ)) (i : ℕ), i < L.length → oppositeMask V L / 2 ^ i % 2 =
      bif isOpposite (vectorAt V (L.getD i (0, 0)).1) (vectorAt V (L.getD i (0, 0)).2) then 1 else 0
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: L, 0, _ => by
    cases hp : isOpposite (vectorAt V p.1) (vectorAt V p.2) <;> simp [oppositeMask, hp]
  | p :: L, i + 1, h => by
    have := oppositeMask_bit V L i (by simpa using h)
    rw [List.getD_cons_succ, ← this, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2
    cases hp : isOpposite (vectorAt V p.1) (vectorAt V p.2) <;> simp [oppositeMask, hp]
    omega

variable (S : HalfSpaceLattice)

/-- An end, or a corner between two axes. -/
def IsNodeKind : End ⊕ Dir × Dir → Prop
  | Sum.inl _ => True
  | Sum.inr (u, w) => u.1 ≠ w.1

/-- Opposite frame vectors are opposite in space. -/
theorem place_eq_neg {a b : FrameVector} (h : isOpposite a b = true) :
    place S a = -place S b := by
  simp only [isOpposite, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  funext l
  simp only [place, h1, h2, h3, h4, Pi.neg_apply]
  push_cast
  ring

/-- **Transverse vectors are seen transverse.** -/
theorem turn_ne_zero {x y : End ⊕ Dir × Dir} (hx : IsNodeKind x) (hy : IsNodeKind y)
    (h : isTransverse (nodeVector x) (nodeVector y) = true) :
    det3 (place S (nodeVector x)) (place S (nodeVector y)) (-S.n) ≠ 0 := by
  have neg : ∀ a b : Fin 3 → ℝ, det3 a b (-S.n) = -det3 a b S.n := fun a b => by
    simp only [det3, Pi.neg_apply]
    ring
  have swap : ∀ a b : Fin 3 → ℝ, det3 b a (-S.n) = -det3 a b (-S.n) := fun a b => by
    unfold det3
    ring
  -- the splitting against an axis or a diagonal
  have mixed : ∀ (s : Bool) (z : End ⊕ Dir × Dir), IsNodeKind z → (nodeVector z).1 = 0 →
      det3 (place S (nodeVector (Sum.inl (Sum.inr s)))) (place S (nodeVector z)) (-S.n) ≠ 0 := by
    intro s z hz hz0
    rw [← endVec_endMap S (Sum.inr s)]
    rcases z with (d | t) | ⟨u, w⟩
    · rw [← endVec_endMap S (Sum.inl d), swap]
      exact neg_ne_zero.2 (S.turn_inl_inr _ s)
    · cases t <;> simp [nodeVector] at hz0
    · rw [← corner_eq_place S u w]
      have key := S.f_transverse_diagonal (dirMap S u) (dirMap S w)
        (fun e => hz ((axisOrder S).injective e))
      intro h0
      refine key ?_
      cases s <;> simp only [endMap, HalfSpaceLattice.endVec, det3, Pi.neg_apply,
        Bool.false_eq_true, if_false, if_true] at h0 ⊢ <;> linarith
  simp only [isTransverse, decide_eq_true_eq] at h
  rcases h with ⟨hk, hl, hcross⟩ | ⟨hk, hl⟩ | ⟨hk, hl⟩
  · -- two integral vectors
    set A := nodeVector x with hA
    set B := nodeVector y with hB
    have hint : ∀ C : FrameVector, C.1 = 0 → ∃ I : Fin 3 → ℤ, ∀ l, place S C l = I l := fun C hC =>
      ⟨fun l => C.2.1 * axisVec (dirMap S (0, true)) l + C.2.2.1 * axisVec (dirMap S (1, true)) l +
        C.2.2.2 * axisVec (dirMap S (2, true)) l, fun l => by simp [place, frameAxis, hC]⟩
    obtain ⟨I, hI⟩ := hint A hk
    obtain ⟨J, hJ⟩ := hint B hl
    let v : Fin 3 → ℤ := ![I 1 * J 2 - I 2 * J 1, I 2 * J 0 - I 0 * J 2, I 0 * J 1 - I 1 * J 0]
    have hdet : ∀ z : Fin 3 → ℝ,
        det3 (place S A) (place S B) z = ∑ l, (v l : ℝ) * z l := fun z => by
      rw [Fin.sum_univ_three]
      simp only [det3, hI, hJ, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Int.cast_sub, Int.cast_mul]
      ring
    rw [neg, hdet, neg_ne_zero]
    refine S.n_generic v fun hv => ?_
    have hzero : ∀ C : FrameVector, det3 (place S A) (place S B) (place S C) = 0 := fun C => by
      rw [hdet]
      simp [hv]
    have part : ∀ e : ℤ × ℤ × ℤ, intDet A.2 B.2 e = 0 := fun e => by
      have h0 := hzero (0, e)
      rw [det3_place] at h0
      have h1 := (mul_eq_zero.1 h0).resolve_left (orientation_ne_zero S)
      simpa [detForm, hk, hl] using h1
    have p0 := part (1, 0, 0)
    have p1 := part (0, 1, 0)
    have p2 := part (0, 0, 1)
    simp only [intDet] at p0 p1 p2
    rcases hcross with hc | hc | hc
    · exact hc (by linarith)
    · exact hc (by linarith)
    · exact hc (by linarith)
  · -- an integral vector against the splitting
    rcases y with (d | s) | ⟨u, w⟩
    · exact absurd (by simp [nodeVector]) hl
    · rw [swap]
      exact neg_ne_zero.2 (mixed s x hx hk)
    · exact absurd (by simp [nodeVector]) hl
  · rcases x with (d | s) | ⟨u, w⟩
    · exact absurd (by simp [nodeVector]) hk
    · exact mixed s y hy hl
    · exact absurd (by simp [nodeVector]) hk

variable {S}

/-- The six vectors at a node. -/
noncomputable def nodeSpace (S : HalfSpaceLattice) (V : List FrameVector) (i : ℕ) : Fin 3 → ℝ :=
  if i < 5 then place S (vectorAt V i) else -S.n

/-- **The code completes the entry of the node.** -/
theorem vectorCode_mem (E : End × End × End) (C C' : Dir × Dir) (hC : C.1.1 ≠ C.2.1)
    (hC' : C'.1.1 ≠ C'.2.1)
    (hform : ∀ G ∈ forms (nodeVectors E C C'),
      formSign (signCode (axisLength S 0 + axisLength S 1 - axisLength S 2)) G ≠ 3)
    (hpairs : ∀ p ∈ innerPairs,
      isOpposite (vectorAt (nodeVectors E C C') p.1) (vectorAt (nodeVectors E C C') p.2) = true ∨
      isTransverse (vectorAt (nodeVectors E C C') p.1) (vectorAt (nodeVectors E C C') p.2) = true)
    (hccw : ccw (vectorCode (nodeSpace S (nodeVectors E C C'))) 0 1 2 = true) :
    vectorCode (nodeSpace S (nodeVectors E C C')) ∈
      completions (formsCode (signCode (orientation S))
          (signCode (axisLength S 0 + axisLength S 1 - axisLength S 2))
          (forms (nodeVectors E C C')))
        (oppositeMask (nodeVectors E C C') innerPairs) := by
  obtain ⟨h0, h1, h2⟩ := axisLength_lt S
  set V := nodeVectors E C C' with hV
  refine vectorCode_mem_completions ?_ ?_ hccw
  · rw [formsCode_eq, show (forms V).length = 10 by simp [forms, innerTriples]]
    refine digitSum_congr fun i hi => ?_
    have key : ∀ a b c, a < 5 → b < 5 → c < 5 →
        detForm (vectorAt V a) (vectorAt V b) (vectorAt V c) ∈ forms V →
        signCode (det3 (nodeSpace S V a) (nodeSpace S V b) (nodeSpace S V c)) =
          signMul (signCode (orientation S))
            (formSign (signCode (axisLength S 0 + axisLength S 1 - axisLength S 2))
              (detForm (vectorAt V a) (vectorAt V b) (vectorAt V c))) := by
      intro a b c ha hb hc hm
      rw [nodeSpace, if_pos ha, nodeSpace, if_pos hb, nodeSpace, if_pos hc, det3_place,
        signCode_mul, signCode_form h0 h1 h2 _ (hform _ hm)]
    interval_cases i <;>
      simp only [tripleSign, triples, forms, innerTriples, List.map_cons, List.getD_cons_zero,
        List.getD_cons_succ] <;>
      refine key _ _ _ (by decide) (by decide) (by decide) ?_ <;> simp [forms, innerTriples]
  · intro i hi
    have key : ∀ a b, a < 5 → b < 5 → (a, b) ∈ innerPairs →
        if (bif isOpposite (vectorAt V a) (vectorAt V b) then 1 else 0 : ℕ) = 1 then
          signCode (det3 (nodeSpace S V a) (nodeSpace S V b) (nodeSpace S V 5)) = 0
        else signCode (det3 (nodeSpace S V a) (nodeSpace S V b) (nodeSpace S V 5)) ≠ 0 := by
      intro a b ha hb hp
      rw [show nodeSpace S V a = place S (vectorAt V a) from if_pos ha,
        show nodeSpace S V b = place S (vectorAt V b) from if_pos hb,
        show nodeSpace S V 5 = -S.n from if_neg (lt_irrefl 5)]
      cases ho : isOpposite (vectorAt V a) (vectorAt V b)
      · rw [cond_false, if_neg Nat.zero_ne_one]
        have ht := (hpairs _ hp).resolve_left (by simp [ho])
        have kind : ∀ m < 5, ∃ z, IsNodeKind z ∧ vectorAt V m = nodeVector z := by
          intro m hm
          interval_cases m
          exacts [⟨Sum.inl E.1, trivial, rfl⟩, ⟨Sum.inl E.2.1, trivial, rfl⟩,
            ⟨Sum.inl E.2.2, trivial, rfl⟩, ⟨Sum.inr C, hC, rfl⟩, ⟨Sum.inr C', hC', rfl⟩]
        obtain ⟨x, hx, hxa⟩ := kind a ha
        obtain ⟨y, hy, hyb⟩ := kind b hb
        simp only [hxa, hyb] at ht ⊢
        exact mt (signCode_eq_zero _).1 (turn_ne_zero S hx hy ht)
      · rw [cond_true, if_pos rfl, signCode_eq_zero, place_eq_neg S ho]
        simp only [det3, Pi.neg_apply]
        ring
    rw [oppositeMask_bit V innerPairs i (by simpa [innerPairs] using hi)]
    interval_cases i <;> simp only [tripleSign, triples, innerPairs, List.getD_cons_zero,
      List.getD_cons_succ, Nat.reduceAdd] <;>
      exact key _ _ (by decide) (by decide) (by decide)

end FurtherTheory.WalkerWang.Frame
