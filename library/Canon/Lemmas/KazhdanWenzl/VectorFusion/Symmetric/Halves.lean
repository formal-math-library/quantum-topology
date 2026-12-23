/-
A chain of labels that ends in two halves, for `q = ±1`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Merge
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.TwoSteps
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Ways

/-!
# A column that ends in two halves, for `q = ±1`

The last vertex of a chain of labels has two neighbours `y` and `y'` that go on straight, and `y`
has only one more neighbour. The value of the crossing on the way over `y` to this neighbour
determines the loop value.

* `TubaWenzl.IsChain.exists_loop_eq_of_halves`: the loop value.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl.IsChain

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {x s : ℕ → ι} {m : ℕ} {c : T.OnGraph p γ nb L (x 0)}
  (hη : P.eta = 0)
  (hw : ∀ a : GraphPath nb (x 0) 2 (x 2), (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)
  (hs : ∀ a : GraphPath nb (x 0) 2 (s 0), (T.g 0 : End (lpow X 2)) * c.idem a =
    (P.q : k) • c.idem a)

include hη hw hs in
/-- **The loop value of a column that ends in two halves.** -/
theorem exists_loop_eq_of_halves (h : IsChain nb x s (m + 1)) (hm : 1 ≤ m) (h1 : P.shifted 1 ≠ 0)
    (hv : ∀ hN : 2 < m + 1, c.val (h.path 2 hN.le) (h.side hN) ≠ P.up 2)
    {y y' t : nb (x (m + 1))} (hv' : m = 1 → c.val (h.path (m + 1) le_rfl) t = P.q)
    (hy : (y : ι) ≠ x m) (hy' : (y' : ι) ≠ x m) (ht : (t : ι) ≠ x m) (hyt : y ≠ t) (hyt' : y' ≠ t)
    (hnb : ∀ z : nb (x (m + 1)), (z : ι) = x m ∨ z = y ∨ z = y' ∨ z = t)
    (hu : ∀ z ∈ nb (x m), (y : ι) ∈ nb z ∨ (y' : ι) ∈ nb z → z = x (m + 1))
    {z : nb (y : ι)} (hz : (z : ι) ≠ x (m + 1))
    (hzy : ∀ z' : nb (y : ι), (z' : ι) = x (m + 1) ∨ z' = z)
    (hzt : ∀ z' : nb (x (m + 1)), (z : ι) ∈ nb (z' : ι) → z' = y ∨ z' = t) :
    (∃ j : ℕ, 2 ≤ j ∧ P.d = 1 + j * (P.r * P.q)) ∨ P.d = 2 * (m + 2) * (P.r * P.q) := by
  rcases h.good_or_exists (c := c) with hg | ⟨j, hj, hg, he⟩
  swap
  · exact Or.inl ⟨j, h.loop_eq_of_val_eq hη hw hs h1 hv hj hg he⟩
  rw [or_iff_not_imp_left]
  intro hno
  have h2 := h.shifted_two_add_one_ne hη hw hs (by omega) h1
  have hall := h.allGood_path hg (m + 1) le_rfl
  have hst (i : nb (x (m + 1))) (hi : i = y ∨ i = y') :
      ((h.path (m + 1) le_rfl).cons i).IsStraight (x 2) := by
    refine ⟨h.isStraight_path (m + 1) le_rfl, fun h0 => by omega, ?_, fun v hv => Subtype.ext ?_⟩
    · rcases hi with rfl | rfl
      exacts [hy, hy']
    · rcases hi with rfl | rfl
      exacts [hu v v.2 (Or.inl hv), hu v v.2 (Or.inr hv)]
  have hup : c.val (h.path (m + 1) le_rfl) y = P.up (m + 1) :=
    Tower.OnGraph.val_eq_up hw (hg _ _) (hst y (Or.inl rfl))
  have hvt : c.val (h.path (m + 1) le_rfl) t = P.q := by
    classical
    have g := Tower.OnGraph.isTriple hw (h.isStraight_path (m + 1) le_rfl) hall (out := {y, y'})
      (rest := {t}) (v := c.val (h.path (m + 1) le_rfl) t)
      (fun z hz => hst z (by simpa using hz)) (by simp [hyt.symm, hyt'.symm])
      (fun e => ht (congrArg Subtype.val (Finset.mem_singleton.1 e)).symm)
      (fun z => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, or_assoc]
        simpa only [Subtype.ext_iff] using hnb z)
      fun z hz => by rw [Finset.mem_singleton.1 hz]; rfl
    by_cases hm1 : m = 1
    · exact hv' hm1
    · refine g.val_eq fun h0 => hno ⟨m, by omega, ?_⟩
      rw [P.colPoly_side] at h0
      have h3 : P.shifted (1 - (m + 1 : ℕ)) = 0 := by
        simpa only [mul_eq_zero, inv_eq_zero, Units.ne_zero, h2, false_or,
          Param.qz_ne_zero_of_eta hη (show ((m + 1 : ℕ) : ℤ) ≠ 0 by omega)] using h0
      rw [Param.d_eq_of_shifted_eq_zero hη h3]
      push_cast
      ring
  -- the crossing on the way over one half
  obtain ⟨l, G, hl, hl', hG, hlG, hor⟩ := Tower.OnGraph.exists_g_way hη (hg (m + 1) le_rfl) z hz
    hzt (by
      rw [hvt, hup]
      exact sub_ne_zero.1 (Column.side_sub_ne (Param.qz_ne_zero_of_eta hη (by omega))))
  have hG0 : G ≠ 0 := fun h0 => by simp [h0] at hlG
  have hs0 := ((c.isSplitting ((h.path (m + 1) le_rfl).cons y)).back
    (c.isSplitting (((h.path (m + 1) le_rfl).cons y).cons z))
    (Tower.OnGraph.e_mul_eq_zero_of_ne_turn _ z) (c.cond_idem _ z) hl hl').2.1
  have hquad := (c.isSplitting (h.path (m + 1) le_rfl)).quadratic
    (c.isSplitting ((h.path (m + 1) le_rfl).cons y)) (j := c.turn y) (l := z)
    (fun e => hz (congrArg Subtype.val e).symm) (fun v => (hzy v).imp_left fun e => Subtype.ext e)
    (Tower.OnGraph.e_mul_eq_zero_of_ne_turn _ y) (c.cond_idem _ y)
    (Tower.OnGraph.jm_mul_step (hg _ _) y) (Tower.OnGraph.step_mul_jm (hg _ _) y)
    (c.cond_idem _ z) hs0 hG
  rw [hη, add_zero, zero_mul, add_zero] at hquad
  have hdG : P.d * G = 2 * P.r := mul_right_cancel₀ hG0 (by linear_combination hquad)
  rcases hor with hor | ⟨hor, -⟩
  · rw [hor, hvt, hup, Param.up_of_eta hη, Nat.cast_succ] at hlG
    linear_combination (m + 2) * P.q * hdG - P.d * hlG
  · exfalso
    have hG' : -(P.q : k)⁻¹ = G := by
      refine T.scalar_eq_of_braid (c.isLine (((h.path (m + 1) le_rfl).cons y).cons z)).ne_zero
        (neg_ne_zero.2 (inv_ne_zero P.q.ne_zero)) hG0 ?_ hor
      have hm := (c.isSplitting ((h.path (m + 1) le_rfl).cons y)).incl_mul z
      conv_lhs => rw [← hm]
      rw [← mul_assoc, ← map_mul]
      refine (congrArg (T.incl _ · * _) (c.g_mul_idem hw (h.path m m.le_succ)
        (h.next m.lt_succ_self) y (hst y (Or.inl rfl)))).trans ?_
      rw [map_smul, smul_mul_assoc]
      exact congrArg _ hm
    have hq := P.sq_q_of_eta_eq_zero hη
    have hq' : (P.q : k)⁻¹ = P.q := inv_eq_of_mul_eq_one_left hq
    rw [← hG', hq'] at hdG
    refine h2 ?_
    rw [Param.shifted_of_eta hη, zpow_two, hq]
    push_cast
    linear_combination -P.q * hdG - P.d * hq

end TubaWenzl.IsChain
