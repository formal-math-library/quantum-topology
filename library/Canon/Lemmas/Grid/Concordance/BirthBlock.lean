/-
Grid diagrams of a braid and of the braid with one more strand, differing by a small unknot.
-/
import Canon.Lemmas.Grid.Concordance.SaddleBlock
import Canon.Lemmas.Grid.Concordance.SplitUnknot
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation

/-!
# A birth or a death as a small unknot beside a column

A jump of a strand of a given label is made in two steps over a row above all rows; the second
step is the column `c`, with its `X` in the top row `j`.  A small unknot in two columns right of
`c` and in two rows just below `j`, or just above it, is a strand that lies above all others and
does not jump past them: the two steps pass it and come back, so the braid is the old one with a
straight strand more.

## Main result

* `Grid.Diagram.exists_birthBlock`: the diagram and the two diagrams with a small unknot.
-/

namespace Grid

namespace Events

variable {H : Type*} [LinearOrder H] {κ : Type*}

/-- A row above all the rows that carry a strand and above all heights of a list of events
carries a strand throughout and changes no jump. -/
private theorem runs_insert_above {A : Finset H} {L : List (H × H)} {h : H}
    (hA : ∀ y ∈ A, y < h) (hL : ∀ e ∈ L, e.1 < h ∧ e.2 < h) (hr : Runs A L) :
    Runs (insert h A) L ∧ jw (insert h A) L = jw A L := by
  induction L generalizing A with
  | nil => exact ⟨trivial, rfl⟩
  | cons e L ih =>
    obtain ⟨h1, h2, h3⟩ := hr
    have he := hL e List.mem_cons_self
    have hstep : step (insert h A) e = insert h (step A e) := by
      unfold step
      rw [Finset.erase_insert_of_ne (ne_of_gt he.1), Finset.insert_comm]
    have hsym : sym (insert h A) e = sym A e := by
      unfold sym
      rw [Finset.erase_insert_of_ne (ne_of_gt he.1), Finset.filter_insert, Finset.filter_insert,
        if_neg (not_lt_of_gt he.1), if_neg (not_lt_of_gt he.2)]
    have hA' : ∀ y ∈ step A e, y < h := by
      intro y hy
      unfold step at hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact he.2
      · exact hA y (Finset.mem_of_mem_erase hy)
    obtain ⟨i1, i2⟩ := ih hA' (fun g hg => hL g (List.mem_cons_of_mem _ hg)) h3
    refine ⟨⟨Finset.mem_insert_of_mem h1, ?_, ?_⟩, ?_⟩
    · rw [Finset.mem_insert, not_or]
      exact ⟨ne_of_lt he.2, h2⟩
    · rw [hstep]
      exact i1
    · simp only [jw]
      rw [hsym, hstep, i2]

/-- A jump without crossing of a valid list made in two steps over a height `P` above all
others, alone and followed by two events that pass one more strand between two heights above all
others and back: the rows before the first event, the colours and the crossings. -/
private theorem block_front {χ : H → κ} {x o P u v : H} {R : List (H × H)} {k : ℕ} {d : Bool}
    {J : List (ℕ × ℕ × Bool)} (hv : Valid ((x, o) :: R)) (hcol : Coloured χ ((x, o) :: R))
    (hj : jw (init ((x, o) :: R)) ((x, o) :: R) = (k, k, d) :: J)
    (hP : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < P) (hu : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < u)
    (hw : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < v) (huP : u ≠ P) (hvP : v ≠ P) (huv : u ≠ v)
    (hχP : χ P = χ x) (hχuv : χ u = χ v) :
    (Valid ((x, P) :: (P, o) :: R) ∧ Coloured χ ((x, P) :: (P, o) :: R) ∧
      strands ((x, P) :: (P, o) :: R) = strands ((x, o) :: R) ∧
      labels χ (init ((x, P) :: (P, o) :: R)) = labels χ (init ((x, o) :: R)) ∧
      ∃ t, k ≤ t ∧ word ((x, P) :: (P, o) :: R) = letters k t ++ letters t k ++ wordOf J) ∧
    Valid ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) ∧
      Coloured χ ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) ∧
      strands ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) = strands ((x, o) :: R) + 1 ∧
      labels χ (init ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R)) =
        labels χ (init ((x, o) :: R)) ++ [χ u] ∧
      ∃ t, k ≤ t ∧ word ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) =
        letters k t ++ letters t k ++ wordOf J := by
  set A := init ((x, o) :: R) with hA
  obtain ⟨hx, ho, hR⟩ : Runs A ((x, o) :: R) := hv.runs_init
  change x ∈ A at hx
  change o ∉ A at ho
  have hfst : ∀ y ∈ A, y ∈ ((x, o) :: R).map Prod.fst := fun y hy =>
    List.mem_toFinset.1 (Finset.mem_filter.1 hy).1
  have hxm : x ∈ ((x, o) :: R).map Prod.fst := List.mem_cons_self
  have hom : o ∈ ((x, o) :: R).map Prod.fst := (hv.2.2.1 o).2 List.mem_cons_self
  have hPE : P ∉ ((x, o) :: R).map Prod.fst := fun h => lt_irrefl _ (hP _ h)
  have hPA : P ∉ A := fun h => hPE (hfst _ h)
  have hPA' : P ∉ A.erase x := fun h => hPA (Finset.mem_of_mem_erase h)
  have hRu : ∀ w, (∀ y ∈ ((x, o) :: R).map Prod.fst, y < w) →
      ∀ e ∈ R, e.1 < w ∧ e.2 < w := fun w hw e he =>
    ⟨hw _ (List.mem_map_of_mem (List.mem_cons_of_mem _ he)),
      hw _ ((hv.2.2.1 _).2 (List.mem_map_of_mem (List.mem_cons_of_mem _ he)))⟩
  have hk : rank A x = k ∧ rank (A.erase x) o = k ∧ jw (step A (x, o)) R = J := by
    simp only [jw] at hj
    obtain ⟨h₁, h₂⟩ := List.cons.inj hj
    exact ⟨congrArg Prod.fst h₁, congrArg (fun t => t.2.1) h₁, h₂⟩
  obtain ⟨hr₁, hr₂, hJ⟩ := hk
  obtain ⟨hχe, hcolR⟩ := coloured_cons.1 hcol
  have hrankP : k ≤ rank (A.erase x) P := by
    have h₁ := rank_erase hx P
    have h₂ := rank_lt_rank hx (hP x hxm)
    rw [if_pos (hP x hxm)] at h₁
    omega
  -- the list with the jump in two steps
  have hv₂ : Valid ((x, P) :: (P, o) :: R) := Valid.split_fwd (L₁ := []) hv hPE
  have hcol₂ : Coloured χ ((x, P) :: (P, o) :: R) :=
    coloured_cons.2 ⟨hχP.symm, coloured_cons.2 ⟨hχP.trans hχe, hcolR⟩⟩
  have hs₁ : step (step A (x, P)) (P, o) = step A (x, o) := by
    unfold step
    rw [Finset.erase_insert hPA']
  have hinit₂ : init ((x, P) :: (P, o) :: R) = A := by
    refine hv₂.init_eq_of_runs ⟨hx, hPA, Finset.mem_insert_self _ _, ?_, ?_⟩ fun y hy => ?_
    · unfold step
      rw [Finset.mem_insert, not_or]
      exact ⟨(hP o hom).ne, fun h => ho (Finset.mem_of_mem_erase h)⟩
    · rw [hs₁]
      exact hR
    · have h := hfst y hy
      simp only [List.map_cons, List.mem_cons] at h ⊢
      tauto
  refine ⟨⟨hv₂, hcol₂, ?_, by rw [hinit₂], rank (A.erase x) P, hrankP, ?_⟩, ?_⟩
  · unfold strands
    rw [hinit₂]
  · have r₁ : rank (step A (x, P)) P = rank (A.erase x) P := by
      unfold step
      rw [rank_insert hPA', if_neg (lt_irrefl _), add_zero]
    have r₂ : rank ((step A (x, P)).erase P) o = k := by
      unfold step
      rw [Finset.erase_insert hPA', hr₂]
    unfold word
    rw [hinit₂]
    simp only [jw, wordOf, List.flatMap_cons]
    rw [hs₁, hJ, List.append_assoc]
    show letters (rank A x) (rank (A.erase x) P) ++
      (letters (rank (step A (x, P)) P) (rank ((step A (x, P)).erase P) o) ++ _) = _
    rw [hr₁, r₁, r₂]
  -- the list with one more strand
  have huE : u ∉ ((x, o) :: R).map Prod.fst := fun h => lt_irrefl _ (hu _ h)
  have hvE : v ∉ ((x, o) :: R).map Prod.fst := fun h => lt_irrefl _ (hw _ h)
  have huA : u ∉ A := fun h => huE (hfst _ h)
  have hvA : v ∉ A := fun h => hvE (hfst _ h)
  have hv₃ : Valid ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) := by
    obtain ⟨n₁, n₂, n₃, n₄⟩ := hv₂
    have hmem : ∀ w, w ∉ ((x, o) :: R).map Prod.fst → w ≠ P →
        w ∉ ((x, P) :: (P, o) :: R).map Prod.fst ∧ w ∉ ((x, P) :: (P, o) :: R).map Prod.snd := by
      intro w hw hwP
      have h₁ : w ∉ ((x, P) :: (P, o) :: R).map Prod.fst := by
        simp only [List.map_cons, List.mem_cons, not_or] at hw ⊢
        exact ⟨hw.1, hwP, hw.2⟩
      exact ⟨h₁, fun h => h₁ ((n₃ w).2 h)⟩
    obtain ⟨u₁, u₂⟩ := hmem u huE huP
    obtain ⟨v₁, v₂⟩ := hmem v hvE hvP
    simp only [List.map_cons, List.mem_cons, not_or, List.nodup_cons] at n₁ n₂ u₁ u₂ v₁ v₂
    refine ⟨?_, ?_, fun y => ?_, fun e he => ?_⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨n₁.1.1, Ne.symm u₁.1, Ne.symm v₁.1, n₁.1.2⟩, ⟨huP.symm, hvP.symm, n₁.2.1⟩,
        ⟨huv, u₁.2.2⟩, v₁.2.2, n₁.2.2⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨n₂.1.1, hvP.symm, huP.symm, n₂.1.2⟩, ⟨Ne.symm v₂.2.1, Ne.symm u₂.2.1, n₂.2.1⟩,
        ⟨huv.symm, v₂.2.2⟩, u₂.2.2, n₂.2.2⟩
    · have := n₃ y
      simp only [List.map_cons, List.mem_cons] at this ⊢
      by_cases hyu : y = u
      · simp [hyu]
      by_cases hyv : y = v
      · simp [hyv]
      simpa [hyu, hyv] using this
    · simp only [List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      · exact n₄ _ (by simp)
      · exact n₄ _ (by simp)
      · exact huv
      · exact huv.symm
      · exact n₄ e (by simp [he])
  have hcol₃ : Coloured χ ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) := by
    obtain ⟨h₁, h₂⟩ := coloured_cons.1 hcol₂
    obtain ⟨h₃, h₄⟩ := coloured_cons.1 h₂
    exact coloured_cons.2 ⟨h₁, coloured_cons.2 ⟨h₃, coloured_cons.2 ⟨hχuv,
      coloured_cons.2 ⟨hχuv.symm, h₄⟩⟩⟩⟩
  have hAu : ∀ y ∈ A, y < u := fun y hy => hu _ (hfst y hy)
  have hA₁ : ∀ w, (∀ y ∈ ((x, o) :: R).map Prod.fst, y < w) → ∀ y ∈ step A (x, o), y < w := by
    intro w hw y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hw _ hom
    · exact hw _ (hfst y (Finset.mem_of_mem_erase hy))
  have hu₁ : u ∉ step A (x, o) := fun h => lt_irrefl _ (hA₁ u hu _ h)
  have hv₁ : v ∉ step A (x, o) := fun h => lt_irrefl _ (hA₁ v hw _ h)
  have hux : u ≠ x := (hu x hxm).ne'
  have hPu : P ∉ insert u (A.erase x) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨huP.symm, hPA'⟩
  have t₁ : step (insert u A) (x, P) = insert P (insert u (A.erase x)) := by
    unfold step
    rw [Finset.erase_insert_of_ne hux]
  have t₂ : step (insert P (insert u (A.erase x))) (P, o) = insert u (step A (x, o)) := by
    unfold step
    rw [Finset.erase_insert hPu, Finset.insert_comm]
  have t₃ : step (insert u (step A (x, o))) (u, v) = insert v (step A (x, o)) := by
    unfold step at hu₁ ⊢
    rw [Finset.erase_insert hu₁]
  have t₄ : step (insert v (step A (x, o))) (v, u) = insert u (step A (x, o)) := by
    unfold step at hv₁ ⊢
    rw [Finset.erase_insert hv₁]
  obtain ⟨rR, jR⟩ := runs_insert_above (hA₁ u hu) (hRu u hu) hR
  have hinit₃ : init ((x, P) :: (P, o) :: (u, v) :: (v, u) :: R) = insert u A := by
    refine hv₃.init_eq_of_runs ?_ fun y hy => ?_
    · refine ⟨Finset.mem_insert_of_mem hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [huP.symm, hPA]
      · rw [t₁]
        exact Finset.mem_insert_self _ _
      · rw [t₁]
        simp only [Finset.mem_insert, not_or]
        exact ⟨(hP o hom).ne, (hu o hom).ne, fun h => ho (Finset.mem_of_mem_erase h)⟩
      · rw [t₁, t₂]
        exact Finset.mem_insert_self _ _
      · rw [t₁, t₂, Finset.mem_insert, not_or]
        exact ⟨huv.symm, hv₁⟩
      · rw [t₁, t₂, t₃]
        exact Finset.mem_insert_self _ _
      · rw [t₁, t₂, t₃, Finset.mem_insert, not_or]
        exact ⟨huv, hu₁⟩
      · rw [t₁, t₂, t₃, t₄]
        exact rR
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · simp
      · have h := hfst y hy
        simp only [List.map_cons, List.mem_cons] at h ⊢
        tauto
  refine ⟨hv₃, hcol₃, ?_, ?_, rank (insert u (A.erase x)) P, hrankP.trans ?_, ?_⟩
  · unfold strands
    rw [hinit₃, Finset.card_insert_of_notMem huA]
  · rw [hinit₃, labels_insert_of_forall_lt hAu]
  · exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  · have r₁ : rank (insert u A) x = k := by
      rw [rank_insert huA, if_neg (not_lt_of_gt (hu x hxm)), add_zero, hr₁]
    have r₂ : rank (insert P (insert u (A.erase x))) P = rank (insert u (A.erase x)) P := by
      rw [rank_insert hPu, if_neg (lt_irrefl _), add_zero]
    have huA' : u ∉ A.erase x := fun h => huA (Finset.mem_of_mem_erase h)
    have r₃ : rank (insert u (A.erase x)) o = k := by
      rw [rank_insert huA', if_neg (not_lt_of_gt (hu o hom)), add_zero, hr₂]
    have r₄ : ∀ w, (∀ y ∈ ((x, o) :: R).map Prod.fst, y < w) →
        rank (step A (x, o)) w = (step A (x, o)).card := fun w hw => by
      unfold rank
      rw [Finset.filter_true_of_mem (hA₁ w hw)]
    unfold word
    rw [hinit₃]
    simp only [jw, wordOf, List.flatMap_cons]
    rw [t₁, t₂, t₃, t₄, jR, hJ]
    show letters (rank (insert u A) x) (rank ((insert u A).erase x) P) ++
      (letters (rank (insert P (insert u (A.erase x))) P)
          (rank ((insert P (insert u (A.erase x))).erase P) o) ++
        (letters (rank (insert u (step A (x, o))) u)
            (rank ((insert u (step A (x, o))).erase u) v) ++
          (letters (rank (insert v (step A (x, o))) v)
              (rank ((insert v (step A (x, o))).erase v) u) ++ _))) = _
    rw [Finset.erase_insert_of_ne hux, Finset.erase_insert hPu, Finset.erase_insert hu₁,
      Finset.erase_insert hv₁, r₁, r₂, r₃, rank_insert hu₁, rank_insert hv₁,
      if_neg (lt_irrefl _), if_neg (lt_irrefl _), add_zero, add_zero, r₄ u hu, r₄ v hw,
      List.append_assoc]
    simp [letters]

/-- A word that goes up and comes down again the same way is trivial in the braid group. -/
private theorem mk_finWord_letters (s : ℕ) {k t : ℕ} (hkt : k ≤ t) (w : List (ℕ × Bool)) :
    Braid.BraidGroup.mk s (FreeGroup.mk (finWord s (letters k t ++ letters t k ++ w))) =
      Braid.BraidGroup.mk s (FreeGroup.mk (finWord s w)) := by
  have hrev : finWord s (letters t k) = FreeGroup.invRev (finWord s (letters k t)) := by
    rcases hkt.eq_or_lt with rfl | hlt
    · simp [letters, finWord, FreeGroup.invRev]
    · simp only [letters, if_pos hkt, if_neg (not_le.2 hlt), finWord, FreeGroup.invRev,
        List.filterMap_map, List.map_filterMap, List.filterMap_reverse]
      congr 2
      funext i
      by_cases h : i < s - 1 <;> simp [h]
  have happ : ∀ a b, finWord s (a ++ b) = finWord s a ++ finWord s b := fun a b =>
    List.filterMap_append
  rw [happ, happ, hrev, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
    mul_inv_cancel, one_mul]

/-- Inserting a height into increasing heights at a place where it fits keeps them increasing. -/
private theorem strictMono_insertNth {n : ℕ} {β : Fin n → ℝ} (hβ : StrictMono β)
    (r : Fin (n + 1)) (h : ℝ) (hlo : ∀ i, i.castSucc < r → β i < h)
    (hhi : ∀ i, r ≤ i.castSucc → h < β i) :
    StrictMono (Fin.insertNth (α := fun _ => ℝ) r h β) := by
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove r a with ha | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove r b with hb | ⟨j, rfl⟩
  · exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
  · rw [ha] at hab ⊢
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact hhi j (Fin.lt_succAbove_iff_le_castSucc _ _ |>.1 hab)
  · rw [hb] at hab ⊢
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact hlo i (Fin.succAbove_lt_iff_castSucc_lt _ _ |>.1 hab)
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    exact hβ (Fin.succAbove_lt_succAbove_iff.1 hab)

/-- The list of a tuple with an entry inserted. -/
private theorem ofFn_insertNth {α : Type*} {n : ℕ} (p : Fin (n + 1)) (a : α) (g : Fin n → α) :
    List.ofFn (Fin.insertNth (α := fun _ => α) p a g) = (List.ofFn g).insertIdx p a := by
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · rw [List.length_ofFn, List.length_insertIdx, List.length_ofFn, if_pos (by omega)]
  rw [List.getElem_ofFn, List.getElem_insertIdx]
  rcases Fin.eq_self_or_eq_succAbove p ⟨i, by simpa using h₁⟩ with h | ⟨k, h⟩
  · rw [h, Fin.insertNth_apply_same]
    have := congrArg Fin.val h
    simp only at this
    simp [this]
  · rw [h, Fin.insertNth_apply_succAbove]
    have hv := congrArg Fin.val h
    simp only at hv
    rcases lt_or_ge k.castSucc p with hk | hk
    · rw [Fin.succAbove_of_castSucc_lt _ _ hk] at hv
      simp only [Fin.val_castSucc, Fin.lt_def] at hv hk
      rw [dif_pos (by omega), List.getElem_ofFn]
      exact congrArg g (Fin.ext hv.symm)
    · rw [Fin.succAbove_of_le_castSucc _ _ hk] at hv
      simp only [Fin.val_succ, Fin.le_def, Fin.val_castSucc] at hv hk
      rw [dif_neg (by omega), dif_neg (by omega), List.getElem_ofFn]
      exact congrArg g (Fin.ext (by simp only; omega))

end Events

namespace Diagram

open Events

/-- The list of the columns of a diagram with a small unknot in the place `p`, `r`. -/
theorem exists_eventsAt_splitUnknot {n : ℕ} (D : Diagram n) {β : Fin n → ℝ} (hβ : StrictMono β)
    (p r : Fin (n + 1)) (b : Bool) {h₁ h₂ : ℝ} (h12 : h₁ < h₂)
    (hlo : ∀ i, i.castSucc < r → β i < h₁) (hhi : ∀ i, r ≤ i.castSucc → h₂ < β i) :
    ∃ β' : Fin (n + 2) → ℝ, StrictMono β' ∧
      (∀ i, β' ((D.splitUnknot p r b).X (p.succ.succAbove (p.succAbove i))) = β (D.X i)) ∧
      β' ((D.splitUnknot p r b).X p.castSucc) = (if b then h₂ else h₁) ∧
      β' ((D.splitUnknot p r b).X p.succ) = (if b then h₁ else h₂) ∧
      (D.splitUnknot p r b).eventsAt β' =
        (((D.eventsAt β).insertIdx p (if b then (h₂, h₁) else (h₁, h₂))).insertIdx (p.succ : ℕ)
          (if b then (h₁, h₂) else (h₂, h₁))) := by
  set β₁ := Fin.insertNth (α := fun _ => ℝ) r h₁ β with hβ₁
  set β₂ := Fin.insertNth (α := fun _ => ℝ) r.succ h₂ β₁ with hβ₂
  have m₁ : StrictMono β₁ :=
    strictMono_insertNth hβ r h₁ hlo fun i hi => h12.trans (hhi i hi)
  have m₂ : StrictMono β₂ := by
    refine strictMono_insertNth m₁ _ _ (fun i hi => ?_) fun i hi => ?_
    · rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
      · rwa [hβ₁, Fin.insertNth_apply_same]
      · rw [hβ₁, Fin.insertNth_apply_succAbove]
        refine (hlo j ?_).trans h12
        rw [Fin.castSucc_lt_succ_iff] at hi
        exact (Fin.succAbove_lt_iff_castSucc_lt _ _).1 (lt_of_le_of_ne hi (Fin.succAbove_ne _ _))
    · rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
      · exact absurd hi (by simp [Fin.le_def])
      · rw [hβ₁, Fin.insertNth_apply_succAbove]
        refine hhi j ?_
        rw [Fin.succ_le_castSucc_iff] at hi
        exact (Fin.lt_succAbove_iff_le_castSucc _ _).1 hi
  have v₂ : β₂ r.succ = h₂ := by rw [hβ₂, Fin.insertNth_apply_same]
  have v₁ : β₂ r.castSucc = h₁ := by
    rw [hβ₂, ← Fin.succAbove_succ_self r, Fin.insertNth_apply_succAbove, hβ₁,
      Fin.insertNth_apply_same]
  have v₀ : ∀ (s : Fin (n + 2)), s = r.succ ∨ s = r.castSucc → ∀ u : Fin n,
      β₂ (s.succAbove (r.succAbove u)) = β u := by
    intro s hs u
    have heq : s.succAbove (r.succAbove u) = r.succ.succAbove (r.succAbove u) := by
      rcases hs with rfl | rfl
      · rfl
      · have hne := Fin.succAbove_ne r u
        generalize r.succAbove u = y at hne ⊢
        simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, ne_eq] at hne ⊢
        split_ifs <;> simp at * <;> omega
    rw [heq, hβ₂, Fin.insertNth_apply_succAbove, hβ₁, Fin.insertNth_apply_succAbove]
  have hps : p.succ.succAbove p = p.castSucc := Fin.succAbove_succ_self p
  have xo : ∀ i, β₂ ((D.splitUnknot p r b).X (p.succ.succAbove (p.succAbove i))) = β (D.X i) ∧
      β₂ ((D.splitUnknot p r b).O (p.succ.succAbove (p.succAbove i))) = β (D.O i) := by
    intro i
    simp only [splitUnknot, insertPoint_apply_succAbove]
    exact ⟨v₀ _ (by cases b <;> simp) _, v₀ _ (by cases b <;> simp) _⟩
  have xp : β₂ ((D.splitUnknot p r b).X p.castSucc) = (if b then h₂ else h₁) ∧
      β₂ ((D.splitUnknot p r b).O p.castSucc) = (if b then h₁ else h₂) := by
    rw [← hps]
    simp only [splitUnknot, insertPoint_apply_succAbove, insertPoint_apply_self]
    cases b
    · simp [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, v₁, v₂]
    · simp [Fin.succAbove_succ_self, Fin.succAbove_castSucc_self, v₁, v₂]
  have xq : β₂ ((D.splitUnknot p r b).X p.succ) = (if b then h₁ else h₂) ∧
      β₂ ((D.splitUnknot p r b).O p.succ) = (if b then h₂ else h₁) := by
    simp only [splitUnknot, insertPoint_apply_self]
    cases b <;> simp [v₁, v₂]
  refine ⟨β₂, m₂, fun i => (xo i).1, xp.1, xq.1, ?_⟩
  rw [eventsAt, eventsAt, ← ofFn_insertNth, ← ofFn_insertNth]
  congr 1
  funext j
  rcases Fin.eq_self_or_eq_succAbove p.succ j with rfl | ⟨j, rfl⟩
  · rw [Fin.insertNth_apply_same, xq.1, xq.2]
    cases b <;> rfl
  rw [Fin.insertNth_apply_succAbove]
  rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨j, rfl⟩
  · rw [Fin.insertNth_apply_same, hps, xp.1, xp.2]
    cases b <;> rfl
  · rw [Fin.insertNth_apply_succAbove, (xo j).1, (xo j).2]

/-- **A birth or a death as a small unknot.**  For a labelled braid `w` on `s` strands with a
strand of the label `a`, and a label `a'`, there are a grid diagram `G` with this labelled braid
and a column `c` of the label `a`, with its `X` in the row `j`, such that the diagrams
`G.splitUnknot c.succ j.castSucc false` and `G.splitUnknot c.succ j.succ true`, the old columns
keeping their labels and the two new ones having the label `a'`, have as labelled braid the braid
with one more straight strand of the label `a'`. -/
theorem exists_birthBlock {l s : ℕ} (w : List (Fin (s - 1) × Bool)) (f : Fin s → Fin l)
    (hf : ∀ k, f (Braid.strandPerm w k) = f k) (k : Fin s) (a' : Fin l) :
    ∃ (n : ℕ) (G : Diagram n) (lab : Fin n → Fin l) (c j : Fin n),
      lab c = f k ∧ G.X c = j ∧ (∀ i, lab (G.next i) = lab i) ∧
      (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
          (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l)) =
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), f⟩ ∧
      ∀ b : Bool, ∃ lab' : Fin (n + 2) → Fin l,
        (∀ i, lab' (c.succ.succ.succAbove (c.succ.succAbove i)) = lab i) ∧
        lab' c.succ.castSucc = a' ∧ lab' c.succ.succ = a' ∧
        (∀ i, lab' ((G.splitUnknot c.succ (if b then j.succ else j.castSucc) b).next i) =
          lab' i) ∧
        (⟨(G.splitUnknot c.succ (if b then j.succ else j.castSucc) b).braidStrands,
            Braid.BraidGroup.mk _ (FreeGroup.mk
              (G.splitUnknot c.succ (if b then j.succ else j.castSucc) b).braidWord),
            (G.splitUnknot c.succ (if b then j.succ else j.castSucc) b).strandLabel lab'⟩ :
            (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l)) =
          ⟨s + 1, Braid.BraidGroup.inclSucc s (Braid.BraidGroup.mk s (FreeGroup.mk w)),
            Fin.snoc f a'⟩ := by
  obtain ⟨χ, hχ⟩ := exists_denseColours a'.pos
  have hw : ∀ x ∈ w.map (Prod.map Fin.val id), x.1 + 1 < s := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    have := a.1.isLt
    simp only [Prod.map_fst]
    omega
  obtain ⟨E₀, hv₀, hs₀, hcol₀, hl₀, hj₀⟩ := exists_valid_jw hχ s _ hw (List.ofFn f)
    List.length_ofFn ((labelsAfter_ofFn_eq_self_iff f w).2 hf)
  obtain ⟨E₁, hv₁, -, hs₁, hcol₁, hl₁, hj₁⟩ := exists_insert_hop hχ hv₀ hcol₀ (J₁ := [])
    (J₂ := (w.map (Prod.map Fin.val id)).map unitJump ++ closing s)
    (by rw [List.nil_append]; exact hj₀) (p := k) (by rw [hs₀]; exact k.isLt) true
  rw [List.nil_append] at hj₁
  obtain ⟨⟨x, o⟩, R, rfl⟩ : ∃ e R, E₁ = e :: R := by
    cases E₁ with
    | nil => simp [jw] at hj₁
    | cons e R => exact ⟨e, R, rfl⟩
  rw [hs₀] at hs₁
  rw [hl₀] at hl₁
  have hχx : χ x = f k := by
    obtain ⟨hx, -, -⟩ := hv₁.runs_init
    have h := getElem?_labels (χ := χ) hx
    simp only [jw] at hj₁
    have hr : rank (init ((x, o) :: R)) x = (k : ℕ) := congrArg Prod.fst (List.cons.inj hj₁).1
    rw [hr, hl₁,
      List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at h
    exact (Option.some.inj h).symm
  -- four heights above all others
  obtain ⟨M, hM⟩ := Finset.exists_le (((x, o) :: R).map Prod.fst).toFinset
  obtain ⟨u₁, hMu, -, hu₁⟩ := hχ a' M (M + 1) (lt_add_one M)
  obtain ⟨u₂, hu12, -, hu₂⟩ := hχ a' u₁ (u₁ + 1) (lt_add_one u₁)
  obtain ⟨P, huP, -, hP⟩ := hχ (f k) u₂ (u₂ + 1) (lt_add_one u₂)
  obtain ⟨v₁, hPv, -, hv1⟩ := hχ a' P (P + 1) (lt_add_one P)
  obtain ⟨v₂, hv12, -, hv2⟩ := hχ a' v₁ (v₁ + 1) (lt_add_one v₁)
  have hbelow : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < u₁ := fun y hy =>
    (hM y (List.mem_toFinset.2 hy)).trans_lt hMu
  have hbP : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < P := fun y hy =>
    ((hbelow y hy).trans hu12).trans huP
  obtain ⟨⟨hv, hcol, hs, hl, t, hkt, hwd⟩, -⟩ := block_front (u := u₁) (v := u₂) hv₁ hcol₁ hj₁
    hbP hbelow (fun y hy => (hbelow y hy).trans hu12) (hu12.trans huP).ne huP.ne hu12.ne
    (hP.trans hχx.symm) (hu₁.trans hu₂.symm)
  have hwJ := wordOf_map_unitJump_append_closing s (w.map (Prod.map Fin.val id))
  rw [hwJ] at hwd
  -- the diagram
  obtain ⟨n, D, β, hβ, hD⟩ : ∃ (n : ℕ) (D : Diagram n), D.IsDiagOf ((x, P) :: (P, o) :: R) :=
    ⟨_, hv.exists_isDiagOf⟩
  have hn : 1 < n := by
    have := congrArg List.length hD
    simp at this
    omega
  have hDe : D.eventsAt β = (x, P) :: (P, o) :: R := hD.symm
  have hcD : Coloured χ (D.eventsAt β) := by rw [hDe]; exact hcol
  set c : Fin n := ⟨1, hn⟩ with hc
  have hXc : β (D.X c) = P := by
    have h := List.getElem_of_eq hDe (show 1 < (D.eventsAt β).length by simpa [eventsAt] using hn)
    simp only [eventsAt, List.getElem_ofFn] at h
    simpa using congrArg Prod.fst h
  have hrow : ∀ r, β r ∈ ((x, P) :: (P, o) :: R).map Prod.fst := fun r => by
    rw [← hDe]
    exact List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨D.X.symm r, rfl⟩, by simp⟩
  have hrowP : ∀ r, β r ≠ P → β r < u₁ := fun r hr => by
    refine hbelow _ ?_
    have h := hrow r
    simp only [List.map_cons, List.mem_cons] at h ⊢
    tauto
  obtain ⟨hn₀, hσ₀⟩ := D.sigma_labelledBraid_of_isDiagOf hβ hcD (s := s)
    (γ := Braid.BraidGroup.mk s (FreeGroup.mk w)) (f := f)
    (by rw [hDe, hs, hs₁]) (by rw [hDe, hwd, mk_finWord_letters s hkt, finWord_map_val])
    (by rw [hDe, hl, hl₁])
  refine ⟨n, D, fun i => χ (β (D.X i)), c, D.X c, ?_, rfl, hn₀, hσ₀, fun b => ?_⟩
  · show χ (β (D.X c)) = f k
    rw [hXc, hP]
  -- the small unknot
  set h₁ := if b then v₁ else u₁ with hh₁
  set h₂ := if b then v₂ else u₂ with hh₂
  have h12 : h₁ < h₂ := by cases b <;> assumption
  have hlo : ∀ i : Fin n, i.castSucc < (if b then (D.X c).succ else (D.X c).castSucc) →
      β i < h₁ := by
    intro i hi
    cases b
    · refine hrowP i (ne_of_lt ?_)
      rw [← hXc]
      exact hβ (Fin.castSucc_lt_castSucc_iff.1 hi)
    · refine lt_of_le_of_lt ?_ hPv
      rw [← hXc]
      exact hβ.monotone (Fin.castSucc_lt_succ_iff.1 hi)
  have hhi : ∀ i : Fin n, (if b then (D.X c).succ else (D.X c).castSucc) ≤ i.castSucc →
      h₂ < β i := by
    intro i hi
    cases b
    · refine lt_of_lt_of_le huP ?_
      rw [← hXc]
      exact hβ.monotone (Fin.castSucc_le_castSucc_iff.1 hi)
    · exfalso
      have hlt : P < β i := by
        rw [← hXc]
        exact hβ (Fin.succ_le_castSucc_iff.1 hi)
      exact lt_asymm hlt ((hrowP i hlt.ne').trans (hu12.trans huP))
  obtain ⟨β', hβ', hX, hXp, hXq, hev⟩ := D.exists_eventsAt_splitUnknot hβ c.succ _ b h12 hlo hhi
  have hev' : (D.splitUnknot c.succ (if b then (D.X c).succ else (D.X c).castSucc) b).eventsAt β' =
      (x, P) :: (P, o) :: (if b then h₂ else h₁, if b then h₁ else h₂) ::
        (if b then h₁ else h₂, if b then h₂ else h₁) :: R := by
    rw [hev, hDe]
    cases b <;> simp [hc]
  have hu : ∀ y ∈ ((x, o) :: R).map Prod.fst, y < h₁ ∧ y < h₂ := fun y hy => by
    have hy₁ : y < v₁ := (hbP y hy).trans hPv
    cases b
    · exact ⟨hbelow y hy, (hbelow y hy).trans hu12⟩
    · exact ⟨hy₁, hy₁.trans hv12⟩
  have hne : h₁ ≠ P ∧ h₂ ≠ P := by
    cases b
    · exact ⟨(hu12.trans huP).ne, huP.ne⟩
    · exact ⟨hPv.ne', (hPv.trans hv12).ne'⟩
  have hχ₁ : χ h₁ = a' ∧ χ h₂ = a' := by cases b <;> exact ⟨by assumption, by assumption⟩
  obtain ⟨-, hv', hcol', hs', hl', t', hkt', hwd'⟩ := block_front
    (u := if b then h₂ else h₁) (v := if b then h₁ else h₂) hv₁ hcol₁ hj₁ hbP
    (fun y hy => by cases b; exacts [(hu y hy).1, (hu y hy).2])
    (fun y hy => by cases b; exacts [(hu y hy).2, (hu y hy).1])
    (by cases b; exacts [hne.1, hne.2]) (by cases b; exacts [hne.2, hne.1])
    (by cases b; exacts [h12.ne, h12.ne']) (hP.trans hχx.symm)
    (by cases b <;> simp [hχ₁.1, hχ₁.2])
  rw [hwJ] at hwd'
  obtain ⟨hn', hσ'⟩ := (D.splitUnknot c.succ (if b then (D.X c).succ else (D.X c).castSucc)
    b).sigma_labelledBraid_of_isDiagOf hβ' (χ := χ) (by rw [hev']; exact hcol') (s := s + 1)
    (γ := Braid.BraidGroup.inclSucc s (Braid.BraidGroup.mk s (FreeGroup.mk w)))
    (f := Fin.snoc f a') (by rw [hev', hs', hs₁])
    (by
      rw [hev', hwd', mk_finWord_letters (s + 1) hkt', ← Braid.BraidGroup.mk_map_liftLetter,
        ← finWord_map_val (s + 1) (w.map Braid.liftLetter), List.map_map]
      rfl)
    (by rw [hev', hl', hl₁, List.ofFn_succ']; cases b <;> simp [hχ₁, List.concat_eq_append])
  refine ⟨fun i => χ (β' ((D.splitUnknot c.succ (if b then (D.X c).succ else (D.X c).castSucc)
    b).X i)), fun i => ?_, ?_, ?_, hn', hσ'⟩
  · exact congrArg χ (hX i)
  · show χ (β' _) = a'
    rw [hXp]
    cases b <;> simp [hχ₁]
  · show χ (β' _) = a'
    rw [hXq]
    cases b <;> simp [hχ₁]

end Diagram

end Grid
