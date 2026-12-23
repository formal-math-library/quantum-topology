/-
Erasing a chord of a layered state after a crossing, a minimum or a doubling of that chord.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Steps
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# The laws of erasing

An erased chord forgets the crossings at its ends, a copy made by a doubling, and its minimum.
These are the laws of that name of `HandleCalculus.FreeBP.LayeredLaws` for the operations on
layered states.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- Erasing forgets a crossing of one end of the chord with another chord, if the renamings of
the other ends agree. -/
theorem erase_cross (o : Bool) {i p r p' r' : ℕ} (s : d.St A)
    (hi : i + 1 < (d.layeredOps A).size s) (hne : (d.layeredOps A).mate s i ≠ i + 1)
    (hp : (d.layeredOps A).mate s p = r) (hpr : p < r) (hc : relabel i (p, r) = (p', r'))
    (hsh : ∀ z, z ≠ p → z ≠ r →
      eraseShift p' r' (Equiv.swap i (i + 1) z) = eraseShift p r z) :
    d.eraseAct p' (d.act (.cross o) i s) = d.eraseAct p s := by
  refine Subtype.ext ?_
  obtain ⟨l, x, hv, hr, e, ec, hvc⟩ := d.crossAct_sorted o hi
  have hps : p < (d.layeredOps A).size s := d.lt_size_of_mate_ne s (by omega)
  obtain ⟨u, hu, hup⟩ := hr.exists_has hv.good (show p < 2 * l.length by
    rw [← SwapData.ends_cls _ l x, ← e]; exact hps)
  obtain ⟨h₁, h₂⟩ := d.mate_of_layout hv e hu
  have hlt := hv.good.lt u hu
  obtain rfl : u = (p, r) := by
    obtain ⟨u₁, u₂⟩ := u
    rcases hup with h | h <;> simp only at h h₁ h₂ hlt <;> subst h
    · exact Prod.ext rfl (h₁.symm.trans hp)
    · omega
  have hn : (i, i + 1) ∉ l := fun h => hne (d.mate_of_layout hv e h).1
  simp only [SwapData.crossRaw, if_neg hn] at ec hvc
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hu
  simp only [List.map_append, List.map_cons, hc] at ec hvc
  rw [(d.eraseAct_block hvc ec).1, (d.eraseAct_block hv e).1]
  simp only [List.length_map, List.map_map]
  have key : ∀ w ∈ pre ++ post,
      (reChord (eraseShift p' r') ∘ relabel i) w = reChord (eraseShift p r) w := by
    intro w hw
    have := (good_cons_middle hv.good).avoid hw
    exact Prod.ext (hsh _ this.1.1 this.2.1.1) (hsh _ this.1.2 this.2.1.2)
  rw [List.map_congr_left fun w hw => key w (List.mem_append_left _ hw),
    List.map_congr_left fun w hw => key w (List.mem_append_right _ hw)]

/-- The left end of an erased chord passes a crossing to the right. -/
theorem erase_cross_left (o : Bool) (p : ℕ) (s : d.St A)
    (h : (d.layeredOps A).IsLeftEnd s p) (h' : p + 1 < (d.layeredOps A).mate s p) :
    (d.layeredOps A).erase (p + 1) ((d.layeredOps A).cross o p s) =
      (d.layeredOps A).erase p s := by
  have := h.2
  refine d.erase_cross o (r' := (d.layeredOps A).mate s p) s (by omega) (by omega) rfl h.1 ?_ ?_
  · simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · intro z hz hz'
    simp only [eraseShift, swap_succ_apply]
    split_ifs <;> omega

/-- The left end of an erased chord passes a crossing to the left. -/
theorem erase_cross_left' (o : Bool) (p : ℕ) (s : d.St A)
    (h : (d.layeredOps A).IsLeftEnd s (p + 1)) (h' : (d.layeredOps A).mate s (p + 1) ≠ p) :
    (d.layeredOps A).erase p ((d.layeredOps A).cross o p s) =
      (d.layeredOps A).erase (p + 1) s := by
  have h₁ := h.1
  have h₂ := h.2
  refine d.erase_cross o (r' := (d.layeredOps A).mate s (p + 1)) s (by omega) (fun e => ?_) rfl
    h.1 ?_ ?_
  · have hp := (d.mate_spec s (x := p) (by omega)).2.1
    rw [e] at hp
    exact h' hp
  · simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · intro z hz hz'
    simp only [eraseShift, swap_succ_apply]
    split_ifs <;> omega

/-- The right end of an erased chord passes a crossing to the right. -/
theorem erase_cross_right (o : Bool) (p q : ℕ) (s : d.St A)
    (h : (d.layeredOps A).mate s p = q) (hpq : p < q)
    (hq : q + 1 < (d.layeredOps A).size s) :
    (d.layeredOps A).erase p ((d.layeredOps A).cross o q s) = (d.layeredOps A).erase p s := by
  refine d.erase_cross o (r' := q + 1) s hq (fun e => ?_) h hpq ?_ ?_
  · have hp := (d.mate_spec s (x := p) (by omega)).2.1
    rw [h, e] at hp
    omega
  · simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · intro z hz hz'
    simp only [eraseShift, swap_succ_apply]
    split_ifs <;> omega

/-- An erased minimum disappears. -/
theorem erase_cup (L : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).erase i ((d.layeredOps A).cup i s) = s := by
  refine Subtype.ext ?_
  show (d.eraseAct i (d.act .cup i s)).1 = s.1
  obtain ⟨l, x, hv, hr, e⟩ := s.2
  have ec : (d.act .cup i s).1 = (d.swapData A).cls
      ((i, i + 1) :: l.map (reChord (genShift .cup i)), place 0 (insertMap d.unit) x) := by
    rw [d.act_val (g := .cup) hi, ← e]
    exact d.genOp_cup_top i hv
  have hvc : (d.swapData A).Valid
      ((i, i + 1) :: l.map (reChord (genShift .cup i)), place 0 (insertMap d.unit) x) := by
    simpa [insertRule] using
      (d.fits_insert (A := A) d.unit_exch i hv.good).valid (pre := []) (post := l) (x := x) hv
  rw [(d.eraseAct_block (pre := []) hvc ec).1, ← e]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_map]
    refine (List.map_congr_left (g := id) fun w _ => ?_).trans (List.map_id l)
    simp only [Function.comp, reChord, genShift, Gen.arity, Gen.coarity, eraseShift, id]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · show place 0 (removeMap d.counit) (place 0 (insertMap d.unit) x) = x
    rw [place_place _ _ (Nat.zero_le _)]
    rw [show insertMap d.unit ≫ removeMap d.counit = 𝟙 (pow X 0) by
      show (d.unit ≫ (powOne X).inv) ≫ (powOne X).hom ≫ d.counit = 𝟙 (𝟙_ C)
      simp [L.unit_counit]]
    exact place_id 0 0 x

/-- An erased outer copy of a doubled chord. -/
theorem erase_dbl_outer (L : OpsLaws d) (p : ℕ) (s : d.St A)
    (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).erase p ((d.layeredOps A).dbl p s) = s := by
  refine Subtype.ext ?_
  show (d.eraseAct p (d.dblAct p s)).1 = s.1
  obtain ⟨r, l, x, hv, -, hpr, e, -⟩ := d.left_repr s h
  obtain ⟨ed, hvd⟩ := d.dblAct_block (pre := []) hv e.symm
  simp only [List.map_nil, List.nil_append] at ed hvd
  rw [(d.eraseAct_block (pre := []) hvd ed).1, ← e]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.nil_append, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_
      ((List.map_congr_left (g := id) fun w hw => ?_).trans (List.map_id l))
    · simp only [reChord, eraseShift]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · have := hv.good.avoid hw
      simp only [Function.comp, reChord, dblShift, eraseShift, id]
      refine Prod.ext ?_ ?_ <;> simp only at * <;> split_ifs <;> omega
  · show place 0 (removeMap d.counit) (place 0 (splitMap d.comul) x) = x
    have hlen : 0 + 1 ≤ x.1 := by
      have : x.1 = _ := hv.len
      simp only [List.length_cons] at this
      omega
    have h2 : 2 ≤ (place 0 (splitMap d.comul) x).1 := by
      have := place_fst (splitMap d.comul) hlen
      omega
    rw [← place_widen (removeMap d.counit) 1 (by omega), place_place _ _ hlen, atHead_removeMap]
    simp only [splitMap, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% L.comul_counit_left,
      Iso.hom_inv_id]
    exact place_id 0 1 x

/-- An erased inner copy of a doubled chord. -/
theorem erase_dbl_inner (L : OpsLaws d) (p : ℕ) (s : d.St A)
    (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).erase (p + 1) ((d.layeredOps A).dbl p s) = s := by
  refine Subtype.ext ?_
  show (d.eraseAct (p + 1) (d.dblAct p s)).1 = s.1
  obtain ⟨r, l, x, hv, -, hpr, e, -⟩ := d.left_repr s h
  obtain ⟨ed, hvd⟩ := d.dblAct_block (pre := []) hv e.symm
  simp only [List.map_nil, List.nil_append] at ed hvd
  rw [(d.eraseAct_block (pre := [(p, r + 2)]) hvd ed).1, ← e]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp only [List.map_nil, List.map_cons, List.singleton_append, List.map_map]
    refine congrArg₂ List.cons ?_
      ((List.map_congr_left (g := id) fun w hw => ?_).trans (List.map_id l))
    · simp only [reChord, eraseShift]
      refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
    · have := hv.good.avoid hw
      simp only [Function.comp, reChord, dblShift, eraseShift, id]
      refine Prod.ext ?_ ?_ <;> simp only at * <;> split_ifs <;> omega
  · show place 1 (removeMap d.counit) (place 0 (splitMap d.comul) x) = x
    have hlen : 0 + 1 ≤ x.1 := by
      have : x.1 = _ := hv.len
      simp only [List.length_cons] at this
      omega
    have h2 : 2 ≤ (place 0 (splitMap d.comul) x).1 := by
      have := place_fst (splitMap d.comul) hlen
      omega
    have eb := place_behind (k := 0) (j := 1) (removeMap d.counit)
      (x := place 0 (splitMap d.comul) x) (by omega)
    simp only [Nat.add_zero] at eb
    rw [← eb, place_place _ _ hlen, behind_removeMap]
    simp only [splitMap, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% L.comul_counit_right,
      Iso.hom_inv_id]
    exact place_id 0 1 x

end OpsData

end HandleCalculus.FreeBP
