/-
Symmetries, moves of one column and the extension of a family of placements by one segment.
-/
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.RectSymmetry
import Canon.Lemmas.Grid.Weight.SumClass

/-!
# Moves of families of placements

The classes of families of placements do not see rotations of the torus and its reflection in the
diagonal.  A column slides across columns whose marks are separated from its own, and a
stabilisation followed by such a slide lengthens one placement by a segment next to the end.

## Main results

* `Grid.HasSumClass.mul_finCycle`, `Grid.HasSumClass.inv`: the symmetries.
* `Grid.HasSumClass.slide`: the slide of one column.
* `Grid.HasSumClass.extend`: the extension by a segment.
-/

open Finset

namespace Grid

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A bijection of the empty rectangles over a bijection of the states carries classes along. -/
theorem HasSumClass.map {σ σ' : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    (Φ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n)) (Ψ : EmptyRectB n ≃ EmptyRectB n)
    (hsrc : ∀ r, (Ψ r).src = Φ r.src) (htgt : ∀ r, (Ψ r).tgt = Φ r.tgt)
    (hM : ∀ k (x : Equiv.Perm (Fin n)), maslovSum (σ k) x = maslovSum (σ' k) (Φ x)) :
    HasSumClass σ' b := by
  obtain ⟨v, hv, hne, hbd⟩ := h
  have hcomm : ∀ w, rectSum n (Finsupp.domLCongr (R := ZMod 2) Φ w) =
      Finsupp.domLCongr (R := ZMod 2) Φ (rectSum n w) := by
    intro w
    refine LinearMap.congr_fun (f := rectSum n ∘ₗ (Finsupp.domLCongr (R := ZMod 2) Φ).toLinearMap)
      (g := (Finsupp.domLCongr (R := ZMod 2) Φ).toLinearMap ∘ₗ rectSum n)
      (Finsupp.lhom_ext fun x a => ?_) w
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Finsupp.domLCongr_single, rectSum_single, rectSum_single, map_sum]
    refine (Finset.sum_equiv Ψ (fun r => ?_) fun r _ => ?_).symm
    · simp [hsrc]
    · rw [Finsupp.domLCongr_single, htgt]
  refine ⟨Finsupp.domLCongr (R := ZMod 2) Φ v, by rw [hcomm, hv, map_zero], ?_, fun y hy => ?_⟩
  · rintro ⟨w, hw⟩
    refine hne ⟨(Finsupp.domLCongr (R := ZMod 2) Φ).symm w,
      (Finsupp.domLCongr (R := ZMod 2) Φ).injective ?_⟩
    rw [← hcomm, LinearEquiv.apply_symm_apply, hw]
  · obtain ⟨x, rfl⟩ := Φ.surjective y
    simp only [← hM]
    exact hbd x (by simpa using hy)

/-- **The reflection in the diagonal.** -/
theorem HasSumClass.inv {σ : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    (hn : 2 ≤ n) : HasSumClass (fun k => (σ k)⁻¹) b := by
  refine h.map (Equiv.inv _) ⟨EmptyRectB.transpose, EmptyRectB.transpose,
    EmptyRectB.transpose_transpose, EmptyRectB.transpose_transpose⟩ (fun _ => rfl) (fun _ => rfl)
    fun k x => ?_
  obtain ⟨G, hG⟩ := exists_diagram_O hn (σ k)
  obtain ⟨G', hG'⟩ := exists_diagram_O hn (σ k)⁻¹
  have h' := Diagram.maslov_inv G G' (by rw [hG', hG]) x
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, hG, hG'] at h'
  exact (add_right_cancel h').symm

/-- **A rotation of the columns.** -/
theorem HasSumClass.mul_finCycle {σ : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    (hn : 2 ≤ n) (a : Fin n) : HasSumClass (fun k => σ k * finCycle a) b := by
  have hγ := (isArcPreserving_finCycle a).inv
  have h1 : IsArcPreserving (1 : Equiv.Perm (Fin n)) := IsArcPreserving.one
  refine h.map (Equiv.mulRight (finCycle a)) (EmptyRectB.relabelEquiv h1 hγ) (fun r => ?_)
    (fun r => ?_) fun k x => ?_
  · show (r.relabel h1 hγ).src = _
    simp
  · show (r.relabel h1 hγ).tgt = _
    simp
  obtain ⟨G, hG⟩ := exists_diagram_O hn (σ k)
  obtain ⟨G', hG'⟩ := exists_diagram_O hn (σ k * finCycle a)
  have hc := Diagram.finCycle_eq_finRotate_pow a
  have h' := Diagram.maslov_mul_finRotate_pow (a : ℕ) G G' (by rw [hG', hG, hc]) x
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, hG, hG', ← hc] at h'
  exact (add_right_cancel h').symm

/-- **A rotation of the rows.** -/
theorem HasSumClass.finCycle_mul {σ : ι → Equiv.Perm (Fin n)} {b : ℤ} (h : HasSumClass σ b)
    (hn : 2 ≤ n) (a : Fin n) : HasSumClass (fun k => (finCycle a)⁻¹ * σ k) b := by
  simpa [mul_inv_rev] using ((h.inv hn).mul_finCycle hn a).inv hn

/-- Moving an inserted point one column to the right exchanges the two columns. -/
theorem insertPoint_succ (c : Fin n) (v : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertPoint c.succ v τ = insertPoint c.castSucc v τ * Equiv.swap c.castSucc c.succ := by
  ext1 i
  induction i using Fin.succAboveCases c.succ with
  | x =>
    rw [insertPoint_apply_self, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      insertPoint_apply_self]
  | p i =>
    rw [insertPoint_apply_succAbove, Equiv.Perm.mul_apply]
    by_cases hi : i = c
    · subst hi
      rw [Fin.succAbove_succ_self, Equiv.swap_apply_left]
      rw [← Fin.succAbove_castSucc_self i]
      rw [insertPoint_apply_succAbove]
    · have h1 : c.succ.succAbove i = c.castSucc.succAbove i := by
        have := (Fin.val_ne_iff.2 hi)
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp <;> omega
      rw [Equiv.swap_apply_of_ne_of_ne, h1, insertPoint_apply_succAbove]
      · rw [h1]; exact Fin.succAbove_ne _ _
      · exact Fin.succAbove_ne _ _

/-- **The slide of a column.**  The inserted column moves across columns whose marks lie in the
arc from `ra` to `rb`, while its own marks lie in the arc from `rb` to `ra`. -/
theorem HasSumClass.slide {τ : ι → Equiv.Perm (Fin n)} {v : ι → Fin (n + 1)} {b : ℤ}
    {ra rb : Fin (n + 1)} (hab : ra ≠ rb) (hv : ∀ k, InArc rb ra (v k)) {x y : Fin (n + 1)}
    (hxy : x ≤ y)
    (hτ : ∀ k (i : Fin n), (x : ℕ) ≤ i → (i : ℕ) < y → InArc ra rb ((v k).succAbove (τ k i))) :
    HasSumClass (fun k => insertPoint x (v k) (τ k)) b ↔
      HasSumClass (fun k => insertPoint y (v k) (τ k)) b := by
  induction hd : (y : ℕ) - x generalizing y with
  | zero =>
    have : x = y := Fin.ext (by rw [Fin.le_def] at hxy; omega)
    rw [this]
  | succ d ih =>
    obtain ⟨c, rfl⟩ : ∃ c : Fin n, y = c.succ :=
      ⟨⟨(y : ℕ) - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [Fin.val_succ] at hd
    have hxc : (x : ℕ) ≤ c := by omega
    have h' := ih (y := c.castSucc) (by rw [Fin.le_def, Fin.val_castSucc]; exact hxc)
      (fun k i h1 h2 => hτ k i h1 (by rw [Fin.val_castSucc] at h2; rw [Fin.val_succ]; omega))
      (by rw [Fin.val_castSucc]; omega)
    rw [h']
    simp only [insertPoint_succ]
    have hτc : ∀ k, InArc ra rb (insertPoint c.castSucc (v k) (τ k) c.succ) := fun k => by
      rw [← Fin.succAbove_castSucc_self c, insertPoint_apply_succAbove]
      exact hτ k c hxc (by simp)
    have hvc : ∀ k, InArc rb ra (insertPoint c.castSucc (v k) (τ k) c.castSucc) := fun k => by
      rw [insertPoint_apply_self]
      exact hv k
    refine ⟨fun h => h.commute (by simp) hτc hvc hab, fun h => ?_⟩
    simpa [mul_assoc] using h.commute (i := c.castSucc) (j := c.succ) (by simp)
      (fun k => by simpa using hvc k) (fun k => by simpa using hτc k) hab.symm

/-- **The extension by a segment.**  The placement `a` has a mark in column `c` and row `j`; a new
column `y`, to the right of `c`, and a new row `j.succ` above the row `j` receive a mark of
every placement, and the placement `a` keeps its end in the row `j.castSucc`.  No mark of the
columns between `c` and `y` lies in the row `j`. -/
theorem HasSumClass.extend [DecidableEq ι] {τ : ι → Equiv.Perm (Fin n)} {b : ℤ}
    (h : HasSumClass τ b) (hn : 2 ≤ n) (a : ι) {c j : Fin n} (hτa : τ a c = j)
    {y : Fin (n + 1)} (hcy : (c : ℕ) < y)
    (hbetween : ∀ k (i : Fin n), (c : ℕ) < i → (i : ℕ) < y → τ k i ≠ j) :
    HasSumClass (fun k => insertPoint y (if k = a then j.castSucc else j.succ) (τ k)) (b - 1) := by
  classical
  have h1 := h.stabilise hn c j (p := c.succ) (q := c.castSucc) (rO := j.succ) (rX := j.castSucc)
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (p₀ := fun k => if k = a then c.castSucc else c.succ)
    (fun k => by by_cases hk : k = a <;> simp [hk]) (r₀ := j.succ) (Or.inr rfl)
  have hcard : (univ.filter fun k => (if k = a then c.castSucc else c.succ) = c.castSucc) =
      {a} := by
    ext k
    by_cases hk : k = a <;> simp [hk, Fin.castSucc_lt_succ.ne']
  rw [hcard, card_singleton, Nat.cast_one] at h1
  have h2 : (fun k => insertPoint (if k = a then c.castSucc else c.succ) j.succ (τ k)) =
      fun k => insertPoint c.succ (if k = a then j.castSucc else j.succ) (τ k) := by
    funext k
    by_cases hk : k = a
    · subst hk
      rw [if_pos rfl, if_pos rfl]
      ext1 i
      induction i using Fin.succAboveCases c.succ with
      | x =>
        rw [insertPoint_apply_self]
        rw [← Fin.succAbove_castSucc_self c]
        rw [insertPoint_apply_succAbove, hτa, Fin.succAbove_succ_self]
      | p i =>
        rw [insertPoint_apply_succAbove]
        by_cases hi : i = c
        · subst hi
          rw [Fin.succAbove_succ_self, insertPoint_apply_self, hτa, Fin.succAbove_castSucc_self]
        · have hj : τ k i ≠ j := fun e => hi ((τ k).injective (e.trans hτa.symm))
          have hh : ∀ (m : ℕ) (u w : Fin m), w ≠ u →
              u.succ.succAbove w = u.castSucc.succAbove w := fun m u w hw => by
            have := Fin.val_ne_iff.2 hw
            ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> simp <;> omega
          rw [hh n c i hi, insertPoint_apply_succAbove, hh n j (τ k i) hj]
    · rw [if_neg hk, if_neg hk]
  rw [h2] at h1
  refine (HasSumClass.slide (ra := finRotate _ j.succ) (rb := j.castSucc) ?_ (fun k => ?_) ?_
    (fun k i h3 h4 => ?_)).1 h1
  · have hv := coe_finRotate_eq j.succ
    intro e
    rw [e, Fin.val_castSucc, Fin.val_succ] at hv
    split_ifs at hv <;> omega
  · have hv := coe_finRotate_eq j.succ
    rw [Fin.val_succ] at hv
    unfold InArc
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc]
    by_cases hk : k = a <;> simp only [hk, if_true, if_false, Fin.val_castSucc, Fin.val_succ] <;>
      split_ifs at hv <;> omega
  · rw [Fin.le_def, Fin.val_succ]; omega
  · have hne := Fin.val_ne_iff.2 (hbetween k i (by rw [Fin.val_succ] at h3; omega) h4)
    have hv := coe_finRotate_eq j.succ
    rw [Fin.val_succ] at hv
    have hlt := (τ k i).isLt
    unfold InArc
    simp only [Fin.lt_def, Fin.le_def, Fin.succAbove, Fin.val_castSucc]
    by_cases hk : k = a <;> [rw [if_pos hk]; rw [if_neg hk]] <;>
      simp only [Fin.val_castSucc, Fin.val_succ] <;>
      split_ifs at hv ⊢ <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

end Grid
