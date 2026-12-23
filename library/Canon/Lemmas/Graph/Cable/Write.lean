import Canon.Lemmas.Graph.Cable.Basic

/-!
# The words of the two cables of a diagram code, read from the word of the diagram

The cable graphs of the code of a diagram (`Graph.Cable.ofCode`, `Graph.Cable.ofCode₂`) are
lists of edges on numbered darts and corners. This file writes the lists in natural numbers,
from the tables of the arcs and of the over strands that are read from the word of the diagram,
and shows that the numbers are computed in polynomial time.

* `Graph.Cable.rawEdges`, `Graph.Cable.map_graph`: the edges of a cable graph as triples of
  numbers, from functions on numbers that agree with the arcs, the rotation and the classes.
* `Graph.Cable.numbers`, `Graph.Cable.polyTime_numbers`,
  `JonesCounting.IsRecordOf.natListCode_numbers`: the word of the first cable.
* `Graph.Cable.numbers₂`, `Graph.Cable.polyTime_numbers₂`,
  `JonesCounting.IsRecordOf.natListCode_numbers₂`: the word of the second cable.
-/

namespace Graph.Cable

open Complexity Computability Diagram Diagram.PD JonesCounting

/-! ### The edges of a cable graph in numbers -/

/-- The edges of a cable graph on `N` numbered darts as triples of numbers, the two ends and
the class: for the arcs `e` and the rotation `t` given on the numbers, first `(d, e d, c₀)` for
the `d` below `N` with `d < e d`, then `(d, t d, c d)` for all `d` below `N`. -/
def rawEdges (N : ℕ) (e t c : ℕ → ℕ) (c₀ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (((List.range N).filter fun d => decide (d < e d)).map fun d => (d, e d, c₀)) ++
    (List.range N).map fun d => (d, t d, c d)

/-- **The edges of a cable graph in numbers**, from functions on the numbers that agree with
the arcs, the rotation and the classes of the corner edges. -/
theorem map_graph {N r : ℕ} (ε ρ : Fin N → Fin N) (c₀ : Fin r) (cl : Fin N → Fin r)
    {e t c : ℕ → ℕ} (he : ∀ i : Fin N, e i = ε i) (ht : ∀ i : Fin N, t i = ρ i)
    (hc : ∀ i : Fin N, c i = cl i) :
    ((graph ε ρ c₀ cl).2.map fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ), (x.2 : ℕ))) =
      rawEdges N e t c c₀ := by
  have hfilter : (List.finRange N).filter ((fun d => decide (d < e d)) ∘ Fin.val) =
      (List.finRange N).filter fun d => decide (d < ε d) :=
    List.filter_congr fun i _ => by
      simp only [Function.comp_apply, he, Fin.lt_def]
  unfold graph rawEdges
  rw [← List.map_coe_finRange_eq_range, List.filter_map, hfilter, List.map_append, List.map_map,
    List.map_map, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, he]
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ht, hc]

/-- The word of a cable graph from its edges in numbers. -/
theorem code_graph {N r : ℕ} (ε ρ : Fin N → Fin N) (c₀ : Fin r) (cl : Fin N → Fin r)
    {e t c : ℕ → ℕ} (he : ∀ i : Fin N, e i = ε i) (ht : ∀ i : Fin N, t i = ρ i)
    (hc : ∀ i : Fin N, c i = cl i) :
    (graph ε ρ c₀ cl).code =
      natListCode (N :: (rawEdges N e t c c₀).flatMap fun x => [x.1, x.2.1, x.2.2]) := by
  rw [← map_graph ε ρ c₀ cl he ht hc, List.flatMap_map]
  rfl

/-- The pairs of ends of the edges of a cable graph from its edges in numbers. -/
theorem map_edges_graph {N r : ℕ} (ε ρ : Fin N → Fin N) (c₀ : Fin r) (cl : Fin N → Fin r)
    {e t c : ℕ → ℕ} (he : ∀ i : Fin N, e i = ε i) (ht : ∀ i : Fin N, t i = ρ i)
    (hc : ∀ i : Fin N, c i = cl i) :
    ((graph ε ρ c₀ cl).edges.map fun x => ((x.1 : ℕ), (x.2 : ℕ))) =
      (rawEdges N e t c c₀).map fun x => (x.1, x.2.1) := by
  rw [← map_graph ε ρ c₀ cl he ht hc, Classed.edges, List.map_map, List.map_map]
  rfl

/-- The edges of a cable graph in numbers are computed in polynomial time from a number of
darts given in unary and functions computed in polynomial time. -/
theorem polyTime_rawEdges {γ : Type} [PCode γ] {N : γ → ℕ} {e t c : γ → ℕ → ℕ} (c₀ : ℕ)
    (hN : PolyTime fun x => List.replicate (N x) ())
    (he : PolyTime fun q : γ × ℕ => e q.1 q.2) (ht : PolyTime fun q : γ × ℕ => t q.1 q.2)
    (hc : PolyTime fun q : γ × ℕ => c q.1 q.2) :
    PolyTime fun x => rawEdges (N x) (e x) (t x) (c x) c₀ := by
  have hr : PolyTime fun x => List.range (N x) := PolyTime.listRange hN
  have hf : PolyTime fun x => (List.range (N x)).filter fun d => decide (d < e x d) :=
    PolyTime.filter (p := fun (x : γ) (d : ℕ) => decide (d < e x d)) (by fun_prop) hr
  have ha : PolyTime fun x =>
      ((List.range (N x)).filter fun d => decide (d < e x d)).map fun d => (d, e x d, c₀) :=
    PolyTime.map (g := fun (x : γ) (d : ℕ) => (d, e x d, c₀)) (by fun_prop) hf
  have hb : PolyTime fun x => (List.range (N x)).map fun d => (d, t x d, c x d) :=
    PolyTime.map (g := fun (x : γ) (d : ℕ) => (d, t x d, c x d)) (by fun_prop) hr
  exact ha.append hb

/-! ### The first cable -/

/-- The number of the class of a corner edge is computed in polynomial time. -/
theorem polyTime_cornerClass {γ : Type} [PCode γ] {o : γ → Bool} {d : γ → ℕ} (ho : PolyTime o)
    (hd : PolyTime d) : PolyTime fun x => (cornerClass (o x) (d x) : ℕ) := by
  have h : PolyTime fun x =>
      bif o x then (if d x % 4 = 0 then 3 else if d x % 4 = 3 then 3 else 4)
      else (if d x % 4 = 0 then 1 else if d x % 4 = 3 then 1 else 2) := by
    fun_prop
  refine h.congr fun x => ?_
  unfold cornerClass
  cases o x <;> by_cases h0 : d x % 4 = 0 <;> by_cases h3 : d x % 4 = 3 <;> simp [h0, h3]

/-- The edges of the first cable in numbers, read from the numbers and bits of the word of a
diagram. -/
def rawEdges₁ (p : List ℕ × List Bool) : List (ℕ × ℕ × ℕ) :=
  rawEdges (4 * crossingsOf p) (edgeAt p) (turnAt 1)
    (fun d => (cornerClass (overAt p d) d : ℕ)) 0

/-- The numbers of the word of the first cable, read from the numbers and bits of the word of a
diagram: the number of the darts, then the two ends and the class of every edge. -/
def numbers (p : List ℕ × List Bool) : List ℕ :=
  4 * crossingsOf p :: (rawEdges₁ p).flatMap fun x => [x.1, x.2.1, x.2.2]

/-- The edges of the first cable in numbers are computed in polynomial time. -/
theorem polyTime_rawEdges₁ : PolyTime rawEdges₁ := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  exact polyTime_rawEdges (e := fun p d => edgeAt p d) (t := fun _ d => turnAt 1 d)
    (c := fun p d => (cornerClass (overAt p d) d : ℕ)) 0
    (polyTime_replicate_four_mul_crossingsOf hid) (by fun_prop) (by fun_prop)
    (polyTime_cornerClass (by fun_prop) (by fun_prop))

/-- The numbers of the word of the first cable are read in polynomial time. -/
theorem polyTime_numbers : PolyTime numbers := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hn : PolyTime fun p : List ℕ × List Bool => crossingsOf p := polyTime_crossingsOf hid
  have he := polyTime_rawEdges₁
  have hf : PolyTime fun p : List ℕ × List Bool =>
      (rawEdges₁ p).flatMap fun x => [x.1, x.2.1, x.2.2] :=
    PolyTime.flatMap (g := fun (_ : List ℕ × List Bool) (x : ℕ × ℕ × ℕ) => [x.1, x.2.1, x.2.2])
      (by fun_prop) he
  unfold numbers
  fun_prop

/-! ### The second cable: the numbers of the corners -/

/-- The number of a corner. -/
theorem coe_cornerEquiv (N : ℕ) (x : (Fin N × Fin 3) × Bool) :
    (cornerEquiv N x : ℕ) = 2 * (3 * x.1.1 + x.1.2) + (bif x.2 then 1 else 0) := by
  obtain ⟨⟨d, t⟩, s⟩ := x
  have h2 : ∀ b : Bool, ((finTwoEquiv.symm b : Fin 2) : ℕ) = bif b then 1 else 0 := by decide
  simp only [cornerEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    finProdFinEquiv_apply_val, h2]
  omega

/-- The dart, the place and the side of a corner from its number. -/
theorem cornerEquiv_symm_spec (N : ℕ) (i : Fin (N * 3 * 2)) :
    (((cornerEquiv N).symm i).1.1 : ℕ) = i / 2 / 3 ∧
      (((cornerEquiv N).symm i).1.2 : ℕ) = i / 2 % 3 ∧
        ((cornerEquiv N).symm i).2 = decide ((i : ℕ) % 2 = 1) := by
  have h := coe_cornerEquiv N ((cornerEquiv N).symm i)
  rw [Equiv.apply_symm_apply] at h
  generalize (cornerEquiv N).symm i = x at h
  obtain ⟨⟨d, t⟩, s⟩ := x
  have ht := t.isLt
  cases s
  · simp only [cond_false, add_zero] at h
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [eq_comm, decide_eq_false_iff_not]
      omega
  · simp only [cond_true] at h
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [eq_comm, decide_eq_true_iff]
      omega

/-- The pairing of the medial map on the numbers of the corners. -/
def rawMedFlip (i : ℕ) : ℕ :=
  if i % 2 = 1 then 2 * (3 * (i / 2 / 3) + (i / 2 % 3 + 1) % 3)
  else 2 * (3 * (i / 2 / 3) + (i / 2 % 3 + 2) % 3) + 1

/-- The flip of the truncation on the numbers `3 * d + t` of its darts, from the arcs `e`, the
rotation `r` and the inverse rotation `r'` on the numbers of the darts. -/
def rawTruncFlip (e r r' : ℕ → ℕ) (y : ℕ) : ℕ :=
  if y % 3 = 0 then 3 * e (y / 3) else if y % 3 = 1 then 3 * r (y / 3) + 2
  else 3 * r' (y / 3) + 1

/-- The rotation of the medial map on the numbers of the corners, from the flip `α` on the
numbers of the darts of the truncation. -/
def rawMedRot (α : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 1 then 2 * (i / 2) else 2 * α (i / 2) + 1

/-- The class of a corner edge of the second cable on the numbers of the corners, from the
arcs, the rotation, the inverse rotation and the classes `c` of the corner edges of the first
cable on the numbers of the darts. -/
def rawClass₂ (e r r' c : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i / 2 < rawTruncFlip e r r' (i / 2) then 1
  else (if i % 2 = 1 then 3 else 2) +
    2 * (if i / 2 % 3 = 0 then 0 else if i / 2 % 3 = 1 then c (i / 2 / 3)
      else c (r' (i / 2 / 3)))

/-- The pairing of the medial map on the numbers of the corners. -/
theorem rawMedFlip_eq (N : ℕ) (i : Fin (N * 3 * 2)) :
    rawMedFlip i = (cornerEquiv N (medFlip ((cornerEquiv N).symm i)) : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := cornerEquiv_symm_spec N i
  rw [coe_cornerEquiv]
  generalize (cornerEquiv N).symm i = x at h1 h2 h3
  obtain ⟨⟨d, t⟩, s⟩ := x
  dsimp only at h1 h2 h3
  have key : ∀ t : Fin 3, ((t + 1 : Fin 3) : ℕ) = ((t : ℕ) + 1) % 3 ∧
      ((t + 2 : Fin 3) : ℕ) = ((t : ℕ) + 2) % 3 := by decide
  unfold rawMedFlip medFlip
  by_cases hs : (i : ℕ) % 2 = 1
  · rw [if_pos hs]
    rw [decide_eq_true hs] at h3
    subst h3
    simp only [if_true, cond_false, (key t).1]
    omega
  · rw [if_neg hs]
    rw [decide_eq_false hs] at h3
    subst h3
    simp only [Bool.false_eq_true, if_false, cond_true, (key t).2]
    omega

/-- The flip of the truncation on the numbers of its darts. -/
theorem rawTruncFlip_eq {N : ℕ} (ε ρ ρ' : Fin N → Fin N) {e r r' : ℕ → ℕ}
    (he : ∀ i : Fin N, e i = ε i) (hr : ∀ i : Fin N, r i = ρ i)
    (hr' : ∀ i : Fin N, r' i = ρ' i) (y : Fin N × Fin 3) :
    rawTruncFlip e r r' (finProdFinEquiv y : Fin (N * 3)) =
      (finProdFinEquiv (truncFlip ε ρ ρ' y) : Fin (N * 3)) := by
  obtain ⟨d, t⟩ := y
  have ht := t.isLt
  have h3 : ((t : ℕ) + 3 * (d : ℕ)) / 3 = d := by omega
  have h3' : ((t : ℕ) + 3 * (d : ℕ)) % 3 = t := by omega
  unfold rawTruncFlip truncFlip
  simp only [finProdFinEquiv_apply_val, h3, h3', he, hr, hr']
  by_cases h0 : t = 0
  · subst h0
    simp
  · by_cases h1 : t = 1
    · subst h1
      simp
      omega
    · have h0' : (t : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : (t : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
      simp [h0, h1, h0', h1']
      omega

/-- The rotation of the medial map on the numbers of the corners. -/
theorem rawMedRot_eq {N : ℕ} (ε ρ ρ' : Fin N → Fin N) {e r r' : ℕ → ℕ}
    (he : ∀ i : Fin N, e i = ε i) (hr : ∀ i : Fin N, r i = ρ i)
    (hr' : ∀ i : Fin N, r' i = ρ' i) (i : Fin (N * 3 * 2)) :
    rawMedRot (rawTruncFlip e r r') i =
      (cornerEquiv N (medRot (truncFlip ε ρ ρ') ((cornerEquiv N).symm i)) : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := cornerEquiv_symm_spec N i
  rw [coe_cornerEquiv]
  generalize (cornerEquiv N).symm i = x at h1 h2 h3
  obtain ⟨⟨d, t⟩, s⟩ := x
  dsimp only at h1 h2 h3
  have hy : (i : ℕ) / 2 = (finProdFinEquiv (d, t) : Fin (N * 3)) := by
    rw [finProdFinEquiv_apply_val]
    dsimp only
    omega
  unfold rawMedRot medRot
  by_cases hs : (i : ℕ) % 2 = 1
  · rw [if_pos hs]
    rw [decide_eq_true hs] at h3
    subst h3
    simp only [if_true, cond_false]
    omega
  · rw [if_neg hs, hy, rawTruncFlip_eq ε ρ ρ' he hr hr', finProdFinEquiv_apply_val]
    rw [decide_eq_false hs] at h3
    subst h3
    simp only [Bool.false_eq_true, if_false, cond_true]
    omega

/-- The classes of the corner edges of the second cable on the numbers of the corners. -/
theorem rawClass₂_eq {N : ℕ} (ε ρ ρ' : Fin N → Fin N) (cl : Fin N → Fin 5) {e r r' c : ℕ → ℕ}
    (he : ∀ i : Fin N, e i = ε i) (hr : ∀ i : Fin N, r i = ρ i)
    (hr' : ∀ i : Fin N, r' i = ρ' i) (hc : ∀ i : Fin N, c i = cl i) (i : Fin (N * 3 * 2)) :
    rawClass₂ e r r' c i =
      ((if finProdFinEquiv ((cornerEquiv N).symm i).1 <
            finProdFinEquiv (truncFlip ε ρ ρ' ((cornerEquiv N).symm i).1) then 1
        else secondClass (if ((cornerEquiv N).symm i).1.2 = 0 then 0
          else if ((cornerEquiv N).symm i).1.2 = 1 then cl ((cornerEquiv N).symm i).1.1
          else cl (ρ' ((cornerEquiv N).symm i).1.1)) ((cornerEquiv N).symm i).2 : Fin 12) :
        ℕ) := by
  obtain ⟨h1, h2, h3⟩ := cornerEquiv_symm_spec N i
  generalize (cornerEquiv N).symm i = x at h1 h2 h3
  obtain ⟨⟨d, t⟩, s⟩ := x
  dsimp only at h1 h2 h3 ⊢
  have hy : (i : ℕ) / 2 = (finProdFinEquiv (d, t) : Fin (N * 3)) := by
    rw [finProdFinEquiv_apply_val]
    dsimp only
    omega
  have ht := t.isLt
  have hd3 : (i : ℕ) / 2 / 3 = d := h1.symm
  have ht3 : (i : ℕ) / 2 % 3 = t := h2.symm
  unfold rawClass₂
  rw [hd3, ht3, hy, rawTruncFlip_eq ε ρ ρ' he hr hr']
  by_cases hlt : (finProdFinEquiv (d, t) : Fin (N * 3)) < finProdFinEquiv (truncFlip ε ρ ρ' (d, t))
  · rw [if_pos hlt, if_pos (Fin.lt_def.1 hlt)]
    rfl
  · rw [if_neg hlt, if_neg fun h => hlt (Fin.lt_def.2 h)]
    have hs : (if (i : ℕ) % 2 = 1 then 3 else 2) = if s = true then 3 else 2 := by
      rw [h3]
      simp
    unfold secondClass
    dsimp only
    rw [hs]
    congr 2
    by_cases h0 : t = 0
    · subst h0
      simp
    · by_cases h1 : t = 1
      · subst h1
        simp [hc]
      · have h0' : (t : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : (t : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
        simp [h0, h1, h0', h1', hr', hc]

/-- **The edges of the second cable in numbers**, from functions on the numbers of the darts
that agree with the arcs, the rotation, the inverse rotation and the classes of the corner
edges of the first cable. -/
theorem map_graph₂ {N : ℕ} (ε ρ ρ' : Fin N → Fin N) (cl : Fin N → Fin 5) {e r r' c : ℕ → ℕ}
    (he : ∀ i : Fin N, e i = ε i) (hr : ∀ i : Fin N, r i = ρ i)
    (hr' : ∀ i : Fin N, r' i = ρ' i) (hc : ∀ i : Fin N, c i = cl i) :
    ((graph₂ ε ρ ρ' cl).2.map fun x => ((x.1.1 : ℕ), (x.1.2 : ℕ), (x.2 : ℕ))) =
      rawEdges (N * 3 * 2) rawMedFlip (rawMedRot (rawTruncFlip e r r')) (rawClass₂ e r r' c) 0 :=
  map_graph _ _ 0 _ (rawMedFlip_eq N) (rawMedRot_eq ε ρ ρ' he hr hr')
    (rawClass₂_eq ε ρ ρ' cl he hr hr' hc)

/-- The edges of the second cable in numbers, read from the numbers and bits of the word of a
diagram. -/
def rawEdges₂ (p : List ℕ × List Bool) : List (ℕ × ℕ × ℕ) :=
  rawEdges (4 * crossingsOf p * 3 * 2) rawMedFlip
    (rawMedRot (rawTruncFlip (edgeAt p) (turnAt 1) (turnAt 3)))
    (rawClass₂ (edgeAt p) (turnAt 1) (turnAt 3) fun d => (cornerClass (overAt p d) d : ℕ)) 0

/-- The numbers of the word of the second cable, read from the numbers and bits of the word of
a diagram: the number of the corners, then the two ends and the class of every edge. -/
def numbers₂ (p : List ℕ × List Bool) : List ℕ :=
  4 * crossingsOf p * 3 * 2 :: (rawEdges₂ p).flatMap fun x => [x.1, x.2.1, x.2.2]

/-- The number of the corners is read in polynomial time, in unary. -/
theorem polyTime_replicate_corners :
    PolyTime fun p : List ℕ × List Bool => List.replicate (4 * crossingsOf p * 3 * 2) () :=
  PolyTime.unaryMul (b := fun _ => 2)
    (PolyTime.unaryMul (b := fun _ => 3) (polyTime_replicate_four_mul_crossingsOf polyTime_id)
      (polyTime_const _)) (polyTime_const _)

/-- The edges of the second cable in numbers are computed in polynomial time. -/
theorem polyTime_rawEdges₂ : PolyTime rawEdges₂ := by
  have hflip : PolyTime fun q : (List ℕ × List Bool) × ℕ => rawMedFlip q.2 := by
    unfold rawMedFlip
    fun_prop
  have hrot : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      rawMedRot (rawTruncFlip (edgeAt q.1) (turnAt 1) (turnAt 3)) q.2 := by
    unfold rawMedRot rawTruncFlip
    fun_prop
  have hc1 : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      (cornerClass (overAt q.1 (q.2 / 2 / 3)) (q.2 / 2 / 3) : ℕ) :=
    polyTime_cornerClass (by fun_prop) (by fun_prop)
  have hc2 : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      (cornerClass (overAt q.1 (turnAt 3 (q.2 / 2 / 3))) (turnAt 3 (q.2 / 2 / 3)) : ℕ) :=
    polyTime_cornerClass (by fun_prop) (by fun_prop)
  have hclass : PolyTime fun q : (List ℕ × List Bool) × ℕ =>
      rawClass₂ (edgeAt q.1) (turnAt 1) (turnAt 3)
        (fun d => (cornerClass (overAt q.1 d) d : ℕ)) q.2 := by
    unfold rawClass₂ rawTruncFlip
    fun_prop
  exact polyTime_rawEdges (e := fun _ i => rawMedFlip i)
    (t := fun p i => rawMedRot (rawTruncFlip (edgeAt p) (turnAt 1) (turnAt 3)) i)
    (c := fun p i => rawClass₂ (edgeAt p) (turnAt 1) (turnAt 3)
      (fun d => (cornerClass (overAt p d) d : ℕ)) i) 0
    polyTime_replicate_corners hflip hrot hclass

/-- The numbers of the word of the second cable are read in polynomial time. -/
theorem polyTime_numbers₂ : PolyTime numbers₂ := by
  have hid : PolyTime fun p : List ℕ × List Bool => p := polyTime_id
  have hn : PolyTime fun p : List ℕ × List Bool => crossingsOf p := polyTime_crossingsOf hid
  have he := polyTime_rawEdges₂
  have hf : PolyTime fun p : List ℕ × List Bool =>
      (rawEdges₂ p).flatMap fun x => [x.1, x.2.1, x.2.2] :=
    PolyTime.flatMap (g := fun (_ : List ℕ × List Bool) (x : ℕ × ℕ × ℕ) => [x.1, x.2.1, x.2.2])
      (by fun_prop) he
  unfold numbers₂
  fun_prop

end Graph.Cable

namespace JonesCounting

open Complexity Computability Diagram Diagram.PD Graph Graph.Cable

variable {D : PD} {o : D.Orientation} {p : List ℕ × List Bool}

/-- The other end of an arc read from the word, on the numbers of the darts. -/
theorem IsRecordOf.edgeAt_eq_edgeFin (h : IsRecordOf D o p) (i : Fin (4 * D.numCrossings)) :
    edgeAt p i = (edgeFin D i : ℕ) := by
  have h1 := h.edgeAt_eq (D.dartEquiv.symm i)
  rwa [← coe_dartEquiv, Equiv.apply_symm_apply] at h1

/-- The over strands read from the word, on the numbers of the darts. -/
theorem IsRecordOf.overAt_eq_isOver (h : IsRecordOf D o p) (i : Fin (4 * D.numCrossings)) :
    overAt p i = D.isOver (D.dartEquiv.symm i) := by
  have h1 := h.overAt_eq (D.dartEquiv.symm i)
  rwa [← coe_dartEquiv, Equiv.apply_symm_apply] at h1

/-- The quarter turn about the crossings on the numbers of the darts. -/
theorem turnAt_one_eq_rotFin (D : PD) (i : Fin (4 * D.numCrossings)) :
    turnAt 1 i = (rotFin D i : ℕ) := by
  have h1 := turnAt_dartNumber D 1 (D.dartEquiv.symm i)
  rw [← coe_dartEquiv, Equiv.apply_symm_apply, Nat.cast_one] at h1
  exact h1

/-- The quarter turn back about the crossings on the numbers of the darts. -/
theorem turnAt_three_eq_rotInvFin (D : PD) (i : Fin (4 * D.numCrossings)) :
    turnAt 3 i = (rotInvFin D i : ℕ) := by
  have key : ∀ j : ZMod 4, j + ((3 : ℕ) : ZMod 4) = j - 1 := by decide
  have h1 := turnAt_dartNumber D 3 (D.dartEquiv.symm i)
  rw [← coe_dartEquiv, Equiv.apply_symm_apply, key] at h1
  exact h1

/-- The classes of the corner edges read from the word, on the numbers of the darts. -/
theorem IsRecordOf.cornerClass_eq_classFin (h : IsRecordOf D o p)
    (i : Fin (4 * D.numCrossings)) :
    (cornerClass (overAt p i) i : ℕ) = (classFin D i : ℕ) := by
  rw [h.overAt_eq_isOver, classFin]

/-- **The word of the first cable is read from the word of the diagram.** -/
theorem IsRecordOf.natListCode_numbers (h : IsRecordOf D o p) :
    natListCode (numbers p) = (ofCode D).code := by
  rw [ofCode, code_graph (edgeFin D) (rotFin D) 0 (classFin D)
    (c := fun d => (cornerClass (overAt p d) d : ℕ)) h.edgeAt_eq_edgeFin
    (turnAt_one_eq_rotFin D) h.cornerClass_eq_classFin, numbers, rawEdges₁, h.crossingsOf_eq]
  rfl

/-- The pairs of ends of the edges of the first cable read from the word of a diagram. -/
theorem IsRecordOf.map_rawEdges₁ (h : IsRecordOf D o p) :
    ((rawEdges₁ p).map fun x => (x.1, x.2.1)) =
      (ofCode D).edges.map fun x => ((x.1 : ℕ), (x.2 : ℕ)) := by
  rw [ofCode, map_edges_graph (edgeFin D) (rotFin D) 0 (classFin D)
    (c := fun d => (cornerClass (overAt p d) d : ℕ)) h.edgeAt_eq_edgeFin
    (turnAt_one_eq_rotFin D) h.cornerClass_eq_classFin, rawEdges₁, h.crossingsOf_eq]
  rfl

/-- **The word of the second cable is read from the word of the diagram.** -/
theorem IsRecordOf.natListCode_numbers₂ (h : IsRecordOf D o p) :
    natListCode (numbers₂ p) = (ofCode₂ D).code := by
  rw [numbers₂, rawEdges₂, h.crossingsOf_eq,
    ← map_graph₂ (edgeFin D) (rotFin D) (rotInvFin D) (classFin D)
      (c := fun d => (cornerClass (overAt p d) d : ℕ)) h.edgeAt_eq_edgeFin
      (turnAt_one_eq_rotFin D) (turnAt_three_eq_rotInvFin D) h.cornerClass_eq_classFin,
    List.flatMap_map]
  rfl

/-- The pairs of ends of the edges of the second cable read from the word of a diagram. -/
theorem IsRecordOf.map_rawEdges₂ (h : IsRecordOf D o p) :
    ((rawEdges₂ p).map fun x => (x.1, x.2.1)) =
      (ofCode₂ D).edges.map fun x => ((x.1 : ℕ), (x.2 : ℕ)) := by
  rw [rawEdges₂, h.crossingsOf_eq,
    ← map_graph₂ (edgeFin D) (rotFin D) (rotInvFin D) (classFin D)
      (c := fun d => (cornerClass (overAt p d) d : ℕ)) h.edgeAt_eq_edgeFin
      (turnAt_one_eq_rotFin D) (turnAt_three_eq_rotInvFin D) h.cornerClass_eq_classFin,
    Classed.edges, List.map_map, List.map_map]
  rfl

end JonesCounting
