/-
Crossings among the laws of layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Braid
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Mates

/-!
# Crossings on layered states

* `HandleCalculus.FreeBP.OpsData.cross_inv`, `braid`: crossings form braids.
* `HandleCalculus.FreeBP.OpsData.cup_slide`, `lam_slide`: minima slide across a strand.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- A chord is not in a layout whose chord at one of its ends is another. -/
theorem Good.not_mem_of_has {l : List Chord} (hl : Good l) {u w : Chord} {p : ℕ} (hu : u ∈ l)
    (hup : Has u p) (hwp : Has w p) (hne : w ≠ u) : w ∉ l :=
  fun h => hne (hl.eq_of_has h hu hwp hup)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- Two operations in range, one after the other. -/
theorem act_act_val {g g' : Gen} {i j : ℕ} {s : d.St A}
    (h : i + g.arity ≤ (d.layeredOps A).size s)
    (h' : j + g'.arity ≤ (d.layeredOps A).size s + g.coarity - g.arity) :
    (d.act g' j (d.act g i s)).1 = d.genOp g' j (d.genOp g i s.1) := by
  have e : (d.swapData A).ends (d.act g i s).1 =
      (d.layeredOps A).size s + g.coarity - g.arity := d.size_act g i s h
  rw [d.act_val (show j + g'.arity ≤ _ by rw [e]; exact h'), d.act_val h]

/-- Opposite crossings cancel. -/
theorem cross_inv (o : Bool) (i : ℕ) (s : d.St A) (hi : i + 1 < (d.layeredOps A).size s) :
    (d.layeredOps A).cross (!o) i ((d.layeredOps A).cross o i s) = s := by
  refine Subtype.ext ?_
  show (d.act _ i (d.act _ i s)).1 = s.1
  rw [d.act_act_val (show i + (Gen.cross o).arity ≤ _ from hi)
    (by simp only [Gen.arity, Gen.coarity]; omega)]
  exact SwapData.cross_not_cross _ s.2.isValid

/-- The braid relation. -/
theorem braid (i : ℕ) (s : d.St A) (hi : i + 2 < (d.layeredOps A).size s) :
    (d.layeredOps A).cross true i ((d.layeredOps A).cross true (i + 1)
        ((d.layeredOps A).cross true i s)) =
      (d.layeredOps A).cross true (i + 1) ((d.layeredOps A).cross true i
        ((d.layeredOps A).cross true (i + 1) s)) := by
  have e : ∀ (j : ℕ) (t : d.St A), j + 1 < (d.layeredOps A).size t →
      (d.act (.cross true) j t).1 = (d.swapData A).cross true j t.1 ∧
        (d.layeredOps A).size (d.act (.cross true) j t) = (d.layeredOps A).size t := by
    intro j t hj
    refine ⟨d.act_val (show j + (Gen.cross true).arity ≤ _ from hj), ?_⟩
    exact (d.size_act _ j t (show j + (Gen.cross true).arity ≤ _ from hj)).trans
      (Nat.add_sub_cancel _ _)
  obtain ⟨a₁, n₁⟩ := e i s (by omega)
  obtain ⟨b₁, m₁⟩ := e (i + 1) s (by omega)
  obtain ⟨a₂, n₂⟩ := e (i + 1) (d.act (.cross true) i s) (by omega)
  obtain ⟨b₂, m₂⟩ := e i (d.act (.cross true) (i + 1) s) (by omega)
  obtain ⟨a₃, -⟩ := e i (d.act (.cross true) (i + 1) (d.act (.cross true) i s)) (by omega)
  obtain ⟨b₃, -⟩ := e (i + 1) (d.act (.cross true) i (d.act (.cross true) (i + 1) s)) (by omega)
  refine Subtype.ext ?_
  show (d.act (.cross true) i (d.act (.cross true) (i + 1) (d.act (.cross true) i s))).1 =
    (d.act (.cross true) (i + 1) (d.act (.cross true) i (d.act (.cross true) (i + 1) s))).1
  rw [a₃, b₃, a₂, b₂, a₁, b₁]
  exact SwapData.cross_braid _ i s.2.isValid

/-- An inserted chord slides across the strand next to it. -/
theorem insert_slide {e : 𝟙_ C ⟶ X}
    (he : ∀ {i c}, IsPair c (i, i + 1) →
      (ρ_ X).inv ≫ X ◁ e ≫ d.exch c (i, i + 1) = (λ_ X).inv ≫ e ▷ X)
    (o : Bool) (i : ℕ) {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hi : i < (d.swapData A).ends q) :
    (d.swapData A).cross o i ((d.swapData A).cross o (i + 1)
        (d.blockOp (insertRule i e) A q)) = d.blockOp (insertRule (i + 1) e) A q := by
  obtain ⟨c, t, x, hv, -, rfl, hc⟩ := hq.front hi
  have hne : ∀ u ∈ t, u.1 ≠ i ∧ u.2 ≠ i := fun u hu => by
    have := ((List.pairwise_cons.1 hv.good.apart).1 u hu).not_has hc
    unfold Has at this
    omega
  have hrel : ∀ u : Chord, relabel i (relabel (i + 1) (reChord (genShift .cup i) u)) =
      reChord (genShift .cup (i + 1)) u := fun u => by
    simp only [relabel, reChord, genShift, Gen.arity, Gen.coarity, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hmap : ∀ l : List Chord, ((l.map (reChord (genShift .cup i))).map (relabel (i + 1))).map
      (relabel i) = l.map (reChord (genShift .cup (i + 1))) := fun l => by
    simp only [List.map_map]
    exact List.map_congr_left fun u _ => hrel u
  have hn₁ : relabel (i + 1) (i, i + 1) = (i, i + 2) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  have hn₂ : relabel i (i, i + 2) = (i + 1, i + 2) := by
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  cases o with
  | true =>
    have f₁ := (d.fits_insert (A := A) he i hv.good).valid (pre := []) (post := c :: t) (x := x) hv
    have e₀ := d.insert_cls he i (pre := []) hv
    have e₁ := d.insert_cls he (i + 1) (pre := []) hv
    simp only [insertRule, List.map_nil, List.nil_append, List.cons_append,
      List.length_nil] at f₁
    simp only [List.map_nil, List.nil_append, List.length_nil] at e₀ e₁
    rw [e₀, e₁]
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := true) _ f₁
      (f₁.good.not_mem_of_has List.mem_cons_self (Or.inr rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons f₁.good (Or.inr rfl))
    simp only [List.map_cons, hn₁] at g₁ v₁
    obtain ⟨g₂, -⟩ := SwapData.cross_cls_map (o := true) _ v₁
      (v₁.good.not_mem_of_has List.mem_cons_self (Or.inl rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons v₁.good (Or.inl rfl))
    simp only [List.map_cons, hn₂, hrel, hmap] at g₂
    simp only [List.map_cons] at g₁ ⊢
    rw [g₁, g₂]
  | false =>
    have f₁ := (d.fits_insert (A := A) he i hv.good).valid (pre := [c]) (post := t) (x := x) hv
    have e₀ := d.insert_cls he i (pre := [c]) hv
    have e₁ := d.insert_cls he (i + 1) (pre := [c]) hv
    simp only [insertRule, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.length_singleton] at f₁
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.length_singleton] at e₀ e₁
    rw [e₀, e₁]
    have hc' : Has (reChord (genShift .cup i) c) (i + 2) := by
      rcases hc with h | h
      · exact Or.inl (by simp [reChord, genShift, Gen.arity, Gen.coarity, h])
      · exact Or.inr (by simp [reChord, genShift, Gen.arity, Gen.coarity, h])
    obtain ⟨g₁, v₁⟩ := SwapData.cross_cls_map (o := false) _ f₁
      (f₁.good.not_mem_of_has (u := (i, i + 1)) (by simp) (Or.inr rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons f₁.good hc')
    simp only [List.map_cons, hn₁] at g₁ v₁
    have hc'' : Has (relabel (i + 1) (reChord (genShift .cup i) c)) (i + 1) :=
      (has_relabel_left (i + 1) _).2 hc'
    obtain ⟨g₂, -⟩ := SwapData.cross_cls_map (o := false) _ v₁
      (v₁.good.not_mem_of_has (u := (i, i + 2)) (by simp) (Or.inl rfl) (Or.inl rfl) (by simp))
      (SwapData.above_of_cons v₁.good hc'')
    simp only [List.map_cons, hn₂, hrel, hmap] at g₂
    rw [g₁, g₂]

/-- A minimum slides across a strand. -/
theorem cup_slide (o : Bool) (i : ℕ) (s : d.St A) (hi : i < (d.layeredOps A).size s) :
    (d.layeredOps A).cross o i ((d.layeredOps A).cross o (i + 1) ((d.layeredOps A).cup i s)) =
      (d.layeredOps A).cup (i + 1) s := by
  have h : i + Gen.cup.arity ≤ (d.layeredOps A).size s := Nat.le_of_lt hi
  have n₁ := d.size_act .cup i s h
  have n₂ := d.size_act (.cross o) (i + 1) (d.act .cup i s) (by
    rw [show (d.layeredOps A).size (d.act .cup i s) = _ from n₁]
    simp only [Gen.arity, Gen.coarity]; omega)
  refine Subtype.ext ?_
  show (d.act _ i (d.act _ (i + 1) (d.act .cup i s))).1 = (d.act .cup (i + 1) s).1
  have hb : i + (Gen.cross o).arity ≤
      (d.swapData A).ends (d.act (.cross o) (i + 1) (d.act .cup i s)).1 := by
    change _ ≤ (d.layeredOps A).size (d.act (.cross o) (i + 1) (d.act .cup i s))
    rw [show (d.layeredOps A).size (d.act (.cross o) (i + 1) (d.act .cup i s)) = _ from n₂,
      show (d.layeredOps A).size (d.act .cup i s) = _ from n₁]
    simp only [Gen.arity, Gen.coarity]; omega
  rw [d.act_val hb, d.act_act_val h (by simp only [Gen.arity, Gen.coarity]; omega),
    d.act_val (show i + 1 + Gen.cup.arity ≤ _ from hi)]
  exact d.insert_slide d.unit_exch o i s.2 hi

/-- A minimum with an integral element slides across a strand. -/
theorem lam_slide (o : Bool) (i : ℕ) (s : d.St A) (hi : i < (d.layeredOps A).size s) :
    (d.layeredOps A).cross o i ((d.layeredOps A).cross o (i + 1) ((d.layeredOps A).lam i s)) =
      (d.layeredOps A).lam (i + 1) s := by
  have h : i + Gen.lam.arity ≤ (d.layeredOps A).size s := Nat.le_of_lt hi
  have n₁ := d.size_act .lam i s h
  have n₂ := d.size_act (.cross o) (i + 1) (d.act .lam i s) (by
    rw [show (d.layeredOps A).size (d.act .lam i s) = _ from n₁]
    simp only [Gen.arity, Gen.coarity]; omega)
  refine Subtype.ext ?_
  show (d.act _ i (d.act _ (i + 1) (d.act .lam i s))).1 = (d.act .lam (i + 1) s).1
  have hb : i + (Gen.cross o).arity ≤
      (d.swapData A).ends (d.act (.cross o) (i + 1) (d.act .lam i s)).1 := by
    change _ ≤ (d.layeredOps A).size (d.act (.cross o) (i + 1) (d.act .lam i s))
    rw [show (d.layeredOps A).size (d.act (.cross o) (i + 1) (d.act .lam i s)) = _ from n₂,
      show (d.layeredOps A).size (d.act .lam i s) = _ from n₁]
    simp only [Gen.arity, Gen.coarity]; omega
  rw [d.act_val hb, d.act_act_val h (by simp only [Gen.arity, Gen.coarity]; omega),
    d.act_val (show i + 1 + Gen.lam.arity ≤ _ from hi)]
  exact d.insert_slide d.integral_exch o i s.2 hi

end OpsData

end HandleCalculus.FreeBP
