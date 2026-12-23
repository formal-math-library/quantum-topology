/-
The state sum of a scan state under a maximum and under a minimum.
-/
import Canon.Lemmas.Hopf.ScanSum

/-!
# The state sum of a scan state under a maximum and under a minimum

The state sum `Hopf.scanSum` of the part of a sliced diagram read by the scan follows the scan
through a maximum and through a minimum: the action `Hopf.pieceOp` of the piece on the state sum
of a scan state is the state sum of the next scan state `Diagram.Sliced.pieceStep`.

## Main results

* `Hopf.pieceOp_scanSum_max`: a maximum adds an arc.
* `Hopf.pieceOp_scanSum_min`: a minimum closes an arc or joins two arcs.
-/

namespace Hopf

open Diagram Diagram.Sliced TensorProduct

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ} {J : Type*}
  [Fintype J]

/-- Inserting two places at `b`, `b + 1` without upper ends there: the places from `b` on move two
steps to the right. -/
theorem splice_two_fin_zero {α : Type*} (b : ℕ) (u : Fin 0 → α) (l : ℕ → α) :
    splice b 2 u l = l ∘ fun x => if b ≤ x then x + 2 else x := by
  funext x
  by_cases h : x < b
  · rw [splice_of_lt _ _ _ _ h]
    simp [Nat.not_le.2 h]
  · rw [splice_of_ge _ _ _ _ (by omega)]
    simp [Nat.not_lt.1 h]

theorem splice_zero_fin_two_left {α : Type*} (b : ℕ) (u : Fin 2 → α) (l : ℕ → α) :
    splice b 0 u l b = u 0 := by
  rw [splice_of_mid _ _ _ _ le_rfl (by omega)]
  congr 1
  ext
  simp

theorem splice_zero_fin_two_right {α : Type*} (b : ℕ) (u : Fin 2 → α) (l : ℕ → α) :
    splice b 0 u l (b + 1) = u 1 := by
  rw [splice_of_mid _ _ _ _ (by omega) (by omega)]
  congr 1
  ext
  simp

/-- Removing the two places `b`, `b + 1`: the places to their right move two steps to the left. -/
theorem splice_zero_fin_two_of_ne {α : Type*} (b : ℕ) (u : Fin 2 → α) (l : ℕ → α) {x : ℕ}
    (h0 : x ≠ b) (h1 : x ≠ b + 1) :
    splice b 0 u l x = l (if b < x then x - 2 else x) := by
  by_cases h : x < b
  · rw [splice_of_lt _ _ _ _ h, if_neg (by omega)]
  · rw [splice_of_ge _ _ _ _ (by omega), if_pos (by omega)]
    rfl

/-- A sum over the pairs of values as a double sum. -/
theorem sum_fin_two_arrow {α M : Type*} [Fintype α] [AddCommMonoid M] (g : (Fin 2 → α) → M) :
    ∑ u, g u = ∑ y₀, ∑ y₁, g ![y₀, y₁] := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv α) _ _ fun u => ?_
  congr 1
  funext j
  fin_cases j <;> rfl

/-- A maximum whose lower ends are the places `b`, `b + 1`. -/
theorem pieceOp_scanSum_max (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (i a b : ℕ) (st : ScanState) (l : ℕ → Bool × Fin n) :
    pieceOp ρ R κ Elementary.max b (scanSum ρ κ aP bP aN bN st) l =
      scanSum ρ κ aP bP aN bN (pieceStep i a b Elementary.max st) l := by
  change ∑ u : Fin 0 → Bool × Fin n,
      pieceWeight ρ R κ Elementary.max (seg l b 2) (List.ofFn u) *
        scanSum ρ κ aP bP aN bN st (splice b 2 u l) =
    ∑ f : Fin st.2.2 → J, (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
      arcsWeight ρ (litOf k κ aP bP aN bN f)
        (st.1.map (Arc.move fun x => if b ≤ x then x + 2 else x) ++
          [(b, b + 1, [((i, false, b), Elementary.max, 0, st.2.2)],
            [((i, false, b + 1), Elementary.max, 1, st.2.2)])]) l
  rw [Fintype.sum_unique, splice_two_fin_zero, show seg l b 2 = [l b, l (b + 1)] by simp [seg],
    show List.ofFn (default : Fin 0 → Bool × Fin n) = [] from rfl, pieceWeight_max_eq]
  unfold scanSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : arcWeight ρ (litOf k κ aP bP aN bN f)
      (b, b + 1, [((i, false, b), Elementary.max, 0, st.2.2)],
        [((i, false, b + 1), Elementary.max, 1, st.2.2)]) l =
      arcEntry (ρ κ) 1 (l b) (l (b + 1)) := by
    simp [arcWeight, litOf, evLit]
  rw [arcsWeight_append, arcsWeight_map_move, arcsWeight_cons, arcsWeight_nil, mul_one, h]
  ring

/-- The weight of a list of arcs without ends at the places `b`, `b + 1`, when these two places
are removed. -/
theorem arcsWeight_splice_zero_fin_two (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A)
    (b : ℕ) (arcs : List Arc) (h0 : b ∉ arcEnds arcs) (h1 : b + 1 ∉ arcEnds arcs)
    (u : Fin 2 → Bool × Fin n) (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit arcs (splice b 0 u l) =
      arcsWeight ρ lit (arcs.map (Arc.move fun x => if b < x then x - 2 else x)) l := by
  rw [arcsWeight_map_move]
  exact arcsWeight_congr ρ lit fun x hx =>
    splice_zero_fin_two_of_ne b u l (fun h => h0 (h ▸ hx)) (fun h => h1 (h ▸ hx))

/-- A minimum over the places `b`, `b + 1` that closes the arc `α` from `b + 1` to `b`. -/
theorem sum_min_arcsWeight_loop (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (lit : Event → A) (b : ℕ) (α : Arc) (rest : List Arc) (hα1 : α.1 = b + 1) (hα2 : α.2.1 = b)
    (hnd : (arcEnds (α :: rest)).Nodup) (l : ℕ → Bool × Fin n) :
    ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ Elementary.min [] (List.ofFn u) *
        arcsWeight ρ lit (α :: rest) (splice b 0 u l) =
      (Matrix.trace (ρ (HopfAlgebra.antipode k κ) * ρ (wordOf lit α.2.2.1)) +
          Matrix.trace (ρ (wordOf lit α.2.2.2))) *
        arcsWeight ρ lit (rest.map (Arc.move fun x => if b < x then x - 2 else x)) l := by
  rw [arcEnds_cons, hα1, hα2, List.nodup_cons, List.nodup_cons] at hnd
  have h1 : b + 1 ∉ arcEnds rest := fun h => hnd.1 (List.mem_cons_of_mem _ h)
  have h0 : b ∉ arcEnds rest := hnd.2.1
  rw [← sum_min_loop ρ R κ, sum_fin_two_arrow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [arcsWeight_cons, arcsWeight_splice_zero_fin_two ρ lit b rest h0 h1, arcWeight, hα1, hα2,
    splice_zero_fin_two_left, splice_zero_fin_two_right, mul_assoc]
  rfl

/-- A minimum over the places `b`, `b + 1` that joins the arc `α` ending at `b` with the arc `β`
starting at `b + 1`. -/
theorem sum_min_arcsWeight_merge (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (lit : Event → A) (b : ℕ) (α β : Arc) (rest : List Arc) (hα2 : α.2.1 = b)
    (hβ1 : β.1 = b + 1) (hnd : (arcEnds (α :: β :: rest)).Nodup) (l : ℕ → Bool × Fin n) :
    ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ Elementary.min [] (List.ofFn u) *
        arcsWeight ρ lit (α :: β :: rest) (splice b 0 u l) =
      arcEntry
          (ρ (wordOf lit β.2.2.1) * ρ (HopfAlgebra.antipode k κ) * ρ (wordOf lit α.2.2.1))
          (ρ (wordOf lit α.2.2.2) * ρ (wordOf lit β.2.2.2))
          (l (if b < α.1 then α.1 - 2 else α.1)) (l (if b < β.2.1 then β.2.1 - 2 else β.2.1)) *
        arcsWeight ρ lit (rest.map (Arc.move fun x => if b < x then x - 2 else x)) l := by
  rw [arcEnds_cons, arcEnds_cons, hα2, hβ1] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hα0, hα1, hαq, -⟩, ⟨-, hβq0, h0⟩, ⟨hβq1, h1⟩, -, -⟩ := hnd
  rw [← sum_min_merge ρ R κ, sum_fin_two_arrow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [arcsWeight_cons, arcsWeight_cons, arcsWeight_splice_zero_fin_two ρ lit b rest h0 h1,
    arcWeight, arcWeight, hα2, hβ1, splice_zero_fin_two_left, splice_zero_fin_two_right,
    splice_zero_fin_two_of_ne b _ l hα0 hα1,
    splice_zero_fin_two_of_ne b _ l (Ne.symm hβq0) (Ne.symm hβq1)]
  change pieceWeight ρ R κ Elementary.min [] [y₀, y₁] *
      (arcEntry _ _ _ y₀ * (arcEntry _ _ y₁ _ * _)) =
    arcEntry _ _ _ y₀ * pieceWeight ρ R κ Elementary.min [] [y₀, y₁] * arcEntry _ _ y₁ _ * _
  ring

/-- A minimum whose upper ends are the places `b`, `b + 1`. -/
theorem pieceOp_scanSum_min (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (aP bP aN bN : J → A) (i a b : ℕ) (st : ScanState) (N : ℕ) (hst : ScanOK st N)
    (hb : b + 1 < N) (l : ℕ → Bool × Fin n) :
    pieceOp ρ R κ Elementary.min b (scanSum ρ κ aP bP aN bN st) l =
      scanSum ρ κ aP bP aN bN (pieceStep i a b Elementary.min st) l := by
  obtain ⟨hnd, hmem, -, -⟩ := hst
  have hnd' : ∀ {arcs : List Arc}, (st.1.map (Arc.orient b)).Perm arcs → (arcEnds arcs).Nodup :=
    fun h => ((arcEnds_perm h).symm.trans (arcEnds_map_orient b st.1)).nodup_iff.2 hnd
  have hL : ∀ f : Fin st.2.2 → J,
      litOf k κ aP bP aN bN f ((i, true, a), Elementary.min, 0, st.2.2) =
        HopfAlgebra.antipode k κ := fun f => rfl
  have hR : ∀ f : Fin st.2.2 → J,
      litOf k κ aP bP aN bN f ((i, true, a + 1), Elementary.min, 1, st.2.2) = 1 := fun f => rfl
  have hsum : pieceOp ρ R κ Elementary.min b (scanSum ρ κ aP bP aN bN st) l =
      ∑ f : Fin st.2.2 → J, (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
        ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ Elementary.min [] (List.ofFn u) *
          arcsWeight ρ (litOf k κ aP bP aN bN f) (st.1.map (Arc.orient b)) (splice b 0 u l) := by
    change ∑ u : Fin 2 → Bool × Fin n, pieceWeight ρ R κ Elementary.min [] (List.ofFn u) *
      ∑ f : Fin st.2.2 → J, (st.2.1.map (loopWeight ρ (litOf k κ aP bP aN bN f))).prod *
        arcsWeight ρ (litOf k κ aP bP aN bN f) st.1 (splice b 0 u l) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => ?_
    rw [arcsWeight_map_orient]
    ring
  rw [hsum]
  change _ = scanSum ρ κ aP bP aN bN (joinStep b ((i, true, a), Elementary.min, 0, st.2.2)
    ((i, true, a + 1), Elementary.min, 1, st.2.2) st) l
  rcases joinStep_cases b ((i, true, a), Elementary.min, 0, st.2.2)
      ((i, true, a + 1), Elementary.min, 1, st.2.2) st hnd ((hmem b).2 (by omega))
      ((hmem (b + 1)).2 hb) with
    ⟨α, rest, hperm, hα1, hα2, hjoin⟩ | ⟨α, β, rest, hperm, hα2, hβ1, -, hjoin⟩
  · rw [hjoin]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [arcsWeight_perm ρ _ hperm]
    rw [sum_min_arcsWeight_loop ρ R κ _ b α rest hα1 hα2 (hnd' hperm), List.map_cons,
      List.prod_cons, loopWeight, wordOf_append, wordOf_append, wordOf_singleton,
      wordOf_singleton, hL, hR, one_mul, map_mul]
    ring
  · rw [hjoin]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [arcsWeight_perm ρ _ hperm]
    rw [sum_min_arcsWeight_merge ρ R κ _ b α β rest hα2 hβ1 (hnd' hperm), List.map_cons,
      arcsWeight_cons]
    simp only [arcWeight, Arc.move, wordOf_append, wordOf_singleton, hL, hR, one_mul, map_mul,
      mul_assoc]

end Hopf
