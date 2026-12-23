/-
The parameter `q` of a category of type D is not `±1`.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Counts
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.FourStrands
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Halves
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.TwoBoxes

/-!
# The symmetric case

Suppose that the labels of the powers of an object contain a column that ends in two halves and a
row that ends without a further neighbour, as for the weights of type D of a level. For `q = ±1` the
column and the row give different loop values.

* `TubaWenzl.IsChain.val_two`: the eigenvalue of the step to the side after two steps.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe w v u z

namespace TubaWenzl

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k}

/-- **The eigenvalue of the step to the side after two steps** for `q = ±1`, if the crossings of
three strands differ outside of the generator. -/
theorem IsChain.val_two {x s : ℕ → ι} {N : ℕ} {c : T.OnGraph p γ nb L (x 0)} (hη : P.eta = 0)
    (hw : ∀ a : GraphPath nb (x 0) 2 (x 2), (T.g 0 : End (lpow X 2)) * c.idem a =
      (-(P.q : k)⁻¹) • c.idem a)
    (hs : ∀ a : GraphPath nb (x 0) 2 (s 0), (T.g 0 : End (lpow X 2)) * c.idem a =
      (P.q : k) • c.idem a) (h : IsChain nb x s N) (hN : 1 < N) {z : nb (x 2)} (hz : (z : ι) ≠ x 1)
    (hz' : (z : ι) ∈ nb (s 0)) (hu : ∀ z' ∈ nb (x 2), z' ∈ nb (s 0) → z' = x 1 ∨ z' = z)
    {Z : C} [Simple Z] (hZ : IsEmpty (Z ≅ X)) {f : Z ⟶ lpow X 3}
    (hf : f ≫ (T.g 1 : End (lpow X 3)) ≠ f ≫ (T.incl 2 (T.g 0) : End (lpow X 3))) :
    c.val (h.path 2 hN) z = P.q := by
  have hq := h.val_side_zero hs hN
  have hup : c.val (h.path 1 hN.le) (h.next hN) = P.up 1 :=
    Tower.OnGraph.val_eq_up hw (Tower.OnGraph.good_one _) (h.isStraight_path 2 hN)
  have hne : (P.q : k) ≠ P.up 1 := sub_ne_zero.1 (Column.side_sub_ne (by
    rw [Nat.cast_one]
    exact Param.qz_ne_zero_of_eta hη two_ne_zero))
  refine (Tower.OnGraph.val_two hη (x := h.next (by omega)) (y := h.next hN) (y' := h.side hN)
    (fun e => (h.side_ne 0 hN).2 (congrArg Subtype.val e).symm) (h.ne 0 hN) (h.side_ne 0 hN).1
    (fun y => ?_) hz hz' hu ?_ ?_ hZ hf).trans hq
  · simpa only [Subtype.ext_iff] using h.nb_eq 0 hN y y.2
  · rw [← hup, ← hq] at hne
    exact hne
  · refine Tower.OnGraph.good_cons c.good_nil (Tower.OnGraph.good_one _) (h.ne 0 hN) (v := P.q) ?_
      fun z' h1 h2 => ?_
    · exact fun e => hne (e.symm.trans hup)
    · rcases h.nb_eq 0 hN z' z'.2 with e | e | e
      · exact absurd (Subtype.ext e) h2
      · exact absurd (Subtype.ext e) h1
      · exact (congrArg _ (Subtype.ext e)).trans hq

omit [IsAlgClosed k] [CharZero k] [IsTensor k C] in
/-- The graph of labels over the transposed parameters. -/
theorem Tower.OnGraph.transpose {o : ι} (c : T.OnGraph p γ nb L o) :
    T.transpose.OnGraph p γ nb L o :=
  ⟨c.labelling, c.unit, c.card_nb, c.symm, c.power.incl_eq, c.power.g_eq, c.power.e_eq,
    c.power.loop⟩

omit [IsAlgClosed k] [CharZero k] [IsTensor k C] in
/-- The summands of the paths do not change. -/
theorem Tower.OnGraph.transpose_retract {o : ι} (c : T.OnGraph p γ nb L o) :
    ∀ {n : ℕ} {x : ι} (a : GraphPath nb o n x), c.transpose.retract a = c.retract a
  | _, _, .nil => rfl
  | _, _, .cons a y => congrArg (pushRetract · (c.labelling.step _ y)) (c.transpose_retract a)

section Main

variable {x s x' s' : ℕ → ι} {m N : ℕ} (c : T.OnGraph p γ nb L (x 0))
  (hw : ∀ a : GraphPath nb (x 0) 2 (x 2), (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)
  (hs : ∀ a : GraphPath nb (x 0) 2 (s 0), (T.g 0 : End (lpow X 2)) * c.idem a =
    (P.q : k) • c.idem a)

include hw hs in
/-- The loop value from the row, for `q = ±1`. -/
theorem exists_loop_eq_of_row (hη : P.eta = 0) (h : IsChain nb x' s' N) (hN : 3 ≤ N)
    (h0 : x' 0 = x 0) (h2 : x' 2 = s 0) (hs' : s' 0 = x 2) (hD : s' 1 ∈ nb (x 2))
    (hu : ∀ z ∈ nb (x 2), z ∈ nb (s 0) → z = x' 1 ∨ z = s' 1)
    (hend : ∀ y ∈ nb (x' N), y = x' (N - 1)) {Z : C} [Simple Z] (hZ : IsEmpty (Z ≅ X))
    {f : Z ⟶ lpow X 3}
    (hf : f ≫ (T.g 1 : End (lpow X 3)) ≠ f ≫ (T.incl 2 (T.g 0) : End (lpow X 3)))
    (h1 : P.d ≠ 1 + P.r * P.q) : ∃ j : ℕ, 2 ≤ j ∧ P.d = 1 - j * (P.r * P.q) := by
  have hq := P.sq_q_of_eta_eq_zero hη
  have hq' : (P.q : k)⁻¹ = P.q := inv_eq_of_mul_eq_one_left hq
  have hη' : P.transpose.eta = 0 := P.transpose_eta.trans hη
  have c' : T.transpose.OnGraph p γ nb L (x' 0) := h0 ▸ c.transpose
  have hgen : ∀ o v : ι, o = x 0 → ∀ (c' : T.transpose.OnGraph p γ nb L o) (a : GraphPath nb o 2 v),
      (v = s 0 → (T.transpose.g 0 : End (lpow X 2)) * c'.idem a = (P.q : k) • c'.idem a) ∧
      (v = x 2 → (T.transpose.g 0 : End (lpow X 2)) * c'.idem a = (-(P.q : k)⁻¹) • c'.idem a) := by
    rintro _ v rfl c' a
    have e : c'.idem a = c.idem a := congrArg Retract.idem (c.transpose_retract a)
    rw [e]
    constructor
    · rintro rfl
      exact hs a
    · rintro rfl
      exact hw a
  have hw' : ∀ a : GraphPath nb (x' 0) 2 (x' 2), (T.transpose.g 0 : End (lpow X 2)) * c'.idem a =
      (-(P.transpose.q : k)⁻¹) • c'.idem a := fun a => by
    rw [P.transpose_q, inv_neg, neg_neg, inv_inv]
    exact (hgen _ _ h0 c' a).1 h2
  have hs'' : ∀ a : GraphPath nb (x' 0) 2 (s' 0), (T.transpose.g 0 : End (lpow X 2)) * c'.idem a =
      (P.transpose.q : k) • c'.idem a := fun a => by
    rw [P.transpose_q]
    exact (hgen _ _ h0 c' a).2 hs'
  have h1' : P.transpose.shifted 1 ≠ 0 := fun e => h1 <| by
    have := Param.d_eq_of_shifted_eq_zero hη' e
    rw [P.transpose_d, P.transpose_r, P.transpose_q, hq'] at this
    rw [this]
    push_cast
    ring
  obtain ⟨j, hj, hd⟩ := h.exists_loop_eq hη' hw' hs'' hN hend h1' fun hN => by
    rw [h.val_two hη' hw' hs'' (by omega) (z := h.side hN) (h.side_ne 1 hN).1 (hs' ▸ hD)
      (fun z hz hz' => hu z (hs' ▸ hz') (h2 ▸ hz)) hZ hf]
    exact sub_ne_zero.1 (Column.side_sub_ne (Param.qz_ne_zero_of_eta hη' (by norm_num)))
  refine ⟨j, hj, ?_⟩
  rw [P.transpose_d, P.transpose_r, P.transpose_q, hq'] at hd
  rw [hd]
  ring

omit [IsAlgClosed k] in
/-- The loop values of a column and of a row are different. -/
theorem loop_ne {d a : k} (ha : a * a = 1) (h0 : d ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (hc : d = 1 - a ∨ (∃ j : ℕ, 2 ≤ j ∧ d = 1 + j * a) ∨ d = 2 * (m + 2) * a)
    (hr : d = 1 + a ∨ ∃ j : ℕ, 2 ≤ j ∧ d = 1 - j * a) : False := by
  have key (i j : ℤ) (hij : i ≠ j) (hi : d = i) (hj : d = j) : False :=
    hij (Int.cast_injective (hi.symm.trans hj))
  rcases mul_self_eq_one_iff.1 ha with rfl | rfl
  · rcases hr with hr | ⟨i, hi, hr⟩ <;> rcases hc with hc | ⟨j, hj, hc⟩ | hc
    · exact h0 (by rw [hc]; ring)
    · exact key 2 (1 + j) (by omega) (by rw [hr]; norm_num) (by rw [hc]; push_cast; ring)
    · exact key 2 (2 * (m + 2)) (by omega) (by rw [hr]; norm_num) (by rw [hc]; push_cast; ring)
    · exact h0 (by rw [hc]; ring)
    · exact key (1 - i) (1 + j) (by omega) (by rw [hr]; push_cast; ring)
        (by rw [hc]; push_cast; ring)
    · exact key (1 - i) (2 * (m + 2)) (by omega) (by rw [hr]; push_cast; ring)
        (by rw [hc]; push_cast; ring)
  · rcases hr with hr | ⟨i, hi, hr⟩
    · exact h0 (by rw [hr]; ring)
    · rcases hc with hc | ⟨j, hj, hc⟩ | hc
      · exact key (1 + i) 2 (by omega) (by rw [hr]; push_cast; ring) (by rw [hc]; norm_num)
      · exact key (1 + i) (1 - j) (by omega) (by rw [hr]; push_cast; ring)
          (by rw [hc]; push_cast; ring)
      · exact key (1 + i) (-(2 * (m + 2))) (by omega) (by rw [hr]; push_cast; ring)
          (by rw [hc]; push_cast; ring)

include hw hs in
/-- **The parameter `q` is not `±1`** if the labels contain a column that ends in two halves and a
row that ends without a further neighbour. -/
theorem eta_ne_zero_of_chains [IsSemisimple C] (hγ : γ ≠ 0)
    (h3 : HasThreeSummandSquare X (L (s 0)) (L (x 2))) {b : k}
    (he : HasEigenvalues X (L (s 0)) (L (x 2)) (γ * P.q) (-γ * (P.q : k)⁻¹) b)
    (h : IsChain nb x s (m + 1)) (hm : 1 ≤ m) (h' : IsChain nb x' s' N) (hN : 3 ≤ N)
    (h0 : x' 0 = x 0) (h2 : x' 2 = s 0) (hs' : s' 0 = x 2)
    (hend : ∀ y ∈ nb (x' N), y = x' (N - 1)) (hD : s' 1 ∈ nb (x 2)) (hD' : 1 < m → s 1 = s' 1)
    (hu : ∀ z ∈ nb (x 2), z ∈ nb (s 0) → z = x 1 ∨ z = s' 1)
    {y y' t : nb (x (m + 1))} (ht' : m = 1 → (t : ι) = s' 1)
    (hy : (y : ι) ≠ x m) (hy' : (y' : ι) ≠ x m) (ht : (t : ι) ≠ x m) (hyt : y ≠ t) (hyt' : y' ≠ t)
    (hnb : ∀ z : nb (x (m + 1)), (z : ι) = x m ∨ z = y ∨ z = y' ∨ z = t)
    (hyu : ∀ z ∈ nb (x m), (y : ι) ∈ nb z ∨ (y' : ι) ∈ nb z → z = x (m + 1))
    {z : nb (y : ι)} (hz : (z : ι) ≠ x (m + 1))
    (hzy : ∀ z' : nb (y : ι), (z' : ι) = x (m + 1) ∨ z' = z)
    (hzt : ∀ z' : nb (x (m + 1)), (z : ι) ∈ nb (z' : ι) → z' = y ∨ z' = t) : P.eta ≠ 0 := by
  classical
  intro hη
  let := p
  have hx1 : x' 1 = x 1 :=
    Finset.card_le_one.1 c.card_nb.le _ (h0 ▸ h'.mem 0 (by omega)) _ (h.mem 0 (by omega))
  have hD2 : s' 1 ∈ nb (s 0) := h2 ▸ h'.side_mem 1 (by omega)
  have hD1 : s' 1 ≠ x 1 := hx1 ▸ (h'.side_ne 1 (by omega)).1
  have hB1 : x 1 ∈ nb (x 2) := c.symm (h.mem 1 (by omega))
  have hA1 : x 1 ∈ nb (s 0) := c.symm (h.side_mem 0 (by omega))
  have hAB : nb (s 0) ∩ nb (x 2) = {x 1, s' 1} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz => hu z hz.2 hz.1, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨hA1, hB1⟩, ⟨hD2, hD⟩]
  have hA : nb (s 0) = {x 1, x' 3, s' 1} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz => hx1 ▸ h'.nb_eq 1 (by omega) z (h2 ▸ hz), ?_⟩
    rintro (rfl | rfl | rfl)
    exacts [hA1, h2 ▸ h'.mem 2 (by omega), hD2]
  have hB : 2 < (nb (x 2)).card := by
    rcases hm.eq_or_lt with rfl | hm
    · exact Finset.two_lt_card.2 ⟨x 1, hB1, s' 1, hD, y, y.2, hD1.symm, hy.symm, fun e =>
        hyt (Subtype.ext (e.symm.trans (ht' rfl).symm))⟩
    · exact Finset.two_lt_card.2 ⟨x 1, hB1, s' 1, hD, x 3, h.mem 2 (by omega), hD1.symm,
        (h.ne 1 (by omega)).symm, hD' hm ▸ (h.side_ne 1 (by omega)).2⟩
  -- the crossings of three strands differ
  obtain ⟨Z, hZ, hZX, f, hf⟩ := c.power.exists_comp_ne hγ
    (by rw [sq, P.sq_q_of_eta_eq_zero hη]; norm_num) h3 he
    (by
      rw [c.labelling.finrank_hom_two_steps k, Finset.inter_self, hA]
      exact Finset.card_eq_three.2 ⟨_, _, _, hx1 ▸ (h'.ne 1 (by omega)).symm, hD1.symm,
        (h'.side_ne 1 (by omega)).2.symm, rfl⟩)
    (by rw [c.labelling.finrank_hom_two_steps k, hAB, Finset.card_pair hD1.symm])
    (by rw [c.labelling.finrank_hom_two_steps k, Finset.inter_comm, hAB, Finset.card_pair hD1.symm])
    (by rwa [c.labelling.finrank_hom_two_steps k, Finset.inter_self])
  refine loop_ne (d := P.d) (a := P.r * P.q) ?_ P.d_ne hm ?_ ?_
  · linear_combination P.q ^ 2 * P.sq_r_of_eta_eq_zero hη + P.sq_q_of_eta_eq_zero hη
  · rw [or_iff_not_imp_left]
    intro hne
    refine h.exists_loop_eq_of_halves hη hw hs hm (fun e => hne ?_) (fun hN => ?_) ?_ hy hy' ht hyt
      hyt' hnb hyu hz hzy hzt
    · simpa using Param.d_eq_of_shifted_eq_zero hη e
    · rw [← hD' (by omega)] at hD2 hu
      rw [h.val_two hη hw hs (by omega) (z := h.side hN) (h.side_ne 1 hN).1 hD2 hu hZX hf]
      exact sub_ne_zero.1 (Column.side_sub_ne (Param.qz_ne_zero_of_eta hη (by norm_num)))
    · rintro rfl
      rw [← ht' rfl] at hD2 hu
      exact h.val_two hη hw hs one_lt_two ht hD2 hu hZX hf
  · rw [or_iff_not_imp_left]
    exact exists_loop_eq_of_row c hw hs hη h' hN h0 h2 hs' hD (hx1 ▸ hu) hend hZX hf

end Main

end TubaWenzl
