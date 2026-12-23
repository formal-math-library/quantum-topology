import Canon.Lemmas.Links2.Proofs.Subfactor.LoopFunction

/-!
# Lowest weight vectors in the planar algebra of a graph

The cap-free functions of the proofs are functions on the closed walks of a finite graph: the sum
over the choices of each vertex is zero, and a turn by one vertex multiplies them by a number `η`.
They correspond to the official lowest weight vectors with eigenvalue `η ^ 2` in the planar algebra
of the graph, for every positive weight of the vertices.

## Main definitions

* `Published2.Links.LoopFunction.walkFun`: the function on closed walks for an element of the planar
  algebra

## Main result

* `Published2.Links.LoopFunction.bijOn_loopFun`
-/

open ShadedPlanar BipartiteMultigraph Subfactor

namespace Published2.Links.LoopFunction

universe u

variable {V : Type u} {G : BipartiteMultigraph V} {μ : V → ℝ}

/-! ### Closed walks and loops -/

/-- Every closed walk is that of a loop. -/
theorem exists_loop {s : Bool} {m : ℕ} {M : ZMod (2 * m + 2) → V}
    (hM : CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M) (hs : G.side (M 0) = s) :
    ∃ l : G.Loop (s, m + 1), vertices (2 * m + 2) l.1 = M := by
  have key (k : ℕ) : ∃ L : List G.Dart, L.length = k ∧ IsPath (M 0) L (M k) ∧
      ∀ i ≤ k, vertexAt (M 0, L) i = M i := by
    induction k with
    | zero => exact ⟨[], rfl, by simp [IsPath], fun i hi => by simp [Nat.le_zero.1 hi, vertexAt]⟩
    | succ k ih =>
      obtain ⟨L, hL, hp, hv⟩ := ih
      let d : G.Dart := ⟨M k, M (k + 1), ⟨0, Nat.pos_of_ne_zero (hM k)⟩⟩
      refine ⟨L ++ [d], by simp [hL], hp.append ⟨rfl, ?_⟩, fun i hi => ?_⟩
      · exact congrArg M (by push_cast; rfl)
      · rcases hi.eq_or_lt with rfl | hi
        · rw [← hL, Checks.HalfTop.vertexAt_append_cons, hL]
          exact congrArg M (by push_cast; rfl)
        · rw [vertexAt_append_left _ _ (by omega), hv i (by omega)]
  obtain ⟨L, hL, hp, hv⟩ := key (2 * m + 2)
  have h0 : M ((2 * m + 2 : ℕ) : ZMod (2 * m + 2)) = M 0 := by rw [ZMod.natCast_self]
  refine ⟨⟨(M 0, L), hs, hL, h0 ▸ hp⟩, funext fun j => ?_⟩
  rw [vertices, hv _ (ZMod.val_lt j).le, ZMod.natCast_zmod_val]

/-- In a graph without multiple edges a loop is determined by its vertices. -/
theorem vertices_injective (hG : ∀ v w, G.adj v w ≤ 1) {s : Bool} {m : ℕ} :
    Function.Injective fun l : G.Loop (s, m + 1) => vertices (2 * m + 2) l.1 := by
  rintro ⟨⟨v, L⟩, h⟩ ⟨⟨v', L'⟩, h'⟩ he
  have hv : v = v' := by simpa [vertices, vertexAt, ZMod.val_zero] using congrFun he 0
  subst hv
  have hL : L.length = 2 * (m + 1) := h.2.1
  have hL' : L'.length = 2 * (m + 1) := h'.2.1
  refine Subtype.ext (Prod.ext rfl (List.ext_getElem (hL.trans hL'.symm) fun k h1 h2 => ?_))
  have key (L : List G.Dart) (h : G.IsLoop (s, m + 1) (v, L)) (hk : k < L.length) :
      vertices (2 * m + 2) (v, L) k = L[k].src ∧
        vertices (2 * m + 2) (v, L) (k + 1) = L[k].dst := by
    have e : L = L.take k ++ L[k] :: L.drop (k + 1) := by
      rw [← List.drop_eq_getElem_cons, List.take_append_drop]
    have hk' : (L.take k).length = k := List.length_take_of_le hk.le
    have h' := h
    rw [e] at h'
    have h3 := vertices_length h'
    have h4 := vertices_length_add_one h'
    rw [← e, hk'] at h3 h4
    exact ⟨h3, h4⟩
  obtain ⟨h3, h4⟩ := key L h h1
  obtain ⟨h3', h4'⟩ := key L' h' h2
  have hs : L[k].src = L'[k].src := h3.symm.trans ((congrFun he _).trans h3')
  have ht : L[k].dst = L'[k].dst := h4.symm.trans ((congrFun he _).trans h4')
  generalize L[k] = d at hs ht
  generalize L'[k] = d' at hs ht
  obtain ⟨a, b, i⟩ := d
  obtain ⟨a', b', i'⟩ := d'
  obtain rfl : a = a' := hs
  obtain rfl : b = b' := ht
  have := Fin.subsingleton_iff_le_one.2 (hG a b)
  rw [Subsingleton.elim i i']

variable (μ) in
open Classical in
/-- A function on loops as a function on closed walks. -/
noncomputable def walkFun {s : Bool} {m : ℕ} (f : G.Loop (s, m + 1) → ℂ)
    (M : ZMod (2 * m + 2) → V) : ℂ :=
  if h : ∃ l : G.Loop (s, m + 1), vertices (2 * m + 2) l.1 = M then
    weight μ h.choose.1 * f h.choose else 0

/-- The value of the function on closed walks at the walk of a loop. -/
theorem walkFun_vertices (hG : ∀ v w, G.adj v w ≤ 1) {s : Bool} {m : ℕ}
    (f : G.Loop (s, m + 1) → ℂ) (l : G.Loop (s, m + 1)) :
    walkFun μ f (vertices (2 * m + 2) l.1) = weight μ l.1 * f l := by
  have h : ∃ l' : G.Loop (s, m + 1), vertices (2 * m + 2) l'.1 = vertices (2 * m + 2) l.1 :=
    ⟨l, rfl⟩
  rw [walkFun, dif_pos h, vertices_injective hG h.choose_spec]

/-- The function on closed walks gives back the element of the planar algebra. -/
theorem loopFun_walkFun (hμ : IsSpinVector μ) (hG : ∀ v w, G.adj v w ≤ 1) {s : Bool} {m : ℕ}
    (f : G.Loop (s, m + 1) → ℂ) : loopFun μ (walkFun μ f) = f := by
  funext l
  rw [loopFun, walkFun_vertices hG, mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.2 (weight_pos hμ _).ne'

/-! ### The actions of the caps and of the rotation -/

variable [Fintype V] (hμ : IsSpinVector μ) (hG : ∀ v w, G.adj v w ≤ 1) {s : Bool} {m : ℕ}

include hG in
/-- The cap after the vertex `i` sums over the vertices that can be inserted there. -/
theorem act_cap_loopFun {F : (ZMod (2 * m + 2) → V) → ℂ}
    (hF : ∀ M, F M ≠ 0 → CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M)
    (i : Fin (2 * m + 1)) (l : G.Loop (s, m)) :
    (G.planarAlgebra μ hμ).act (AnnularTangle.cap s m i) (fun _ => loopFun μ F) l =
      (∑ b, F (insertVertex (2 * m + 2) l.1 i b)) /
        ((μ (vertexAt l.1 i) * weight μ l.1 : ℝ) : ℂ) := by
  obtain ⟨⟨v, L⟩, h⟩ := l
  have hL : (L.take i).length = i := List.length_take_of_le (by
    have := h.2.1; have := i.2; dsimp only at *; omega)
  have e := List.take_append_drop i L
  have h' := h
  rw [← e] at h'
  have key := sum_backtrack hμ hG h' rfl hF
  rw [hL, e, ← vertexAt_append_left v (L.drop i) hL.ge, e] at key
  exact (AnnularTangle.act_cap hμ _ i _).trans key

/-- The vertices of a row that starts with another vertex. -/
def consVertex (n : ℕ) (r : G.Row) (b : V) (j : ZMod n) : V :=
  if j = 0 then b else vertexAt r (j.val - 1)

omit [Fintype V] in
/-- The vertices of a row with an edge before and an edge after it. -/
theorem vertices_cons (b : V) (d e : G.Dart) {L : List G.Dart} (hL : L.length = 2 * m) :
    vertices (2 * m + 2) (b, d :: (L ++ [e])) = consVertex (2 * m + 2) (d.dst, L) b := by
  funext j
  rw [vertices, consVertex]
  split_ifs with hj
  · rw [hj, ZMod.val_zero]
    rfl
  · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero ((ZMod.val_ne_zero j).2 hj)
    have h := ZMod.val_lt j
    rw [hp]
    exact Checks.HalfTop.vertexAt_cons_append b d L e (by omega)

include hμ hG in
/-- The sums of the last cap run over the vertices that can be put before a loop. -/
theorem sum_lastCap_loopFun {F : (ZMod (2 * m + 2) → V) → ℂ}
    (hF : ∀ M, F M ≠ 0 → CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M) {v : V}
    {L : List G.Dart} (h : G.IsLoop (!s, m) (v, L)) :
    (∑ e : Σ w : V, Fin (G.adj v w), (μ e.1 / μ v : ℂ) * ((√(μ e.1 / μ v) : ℂ) *
      extend (loopFun μ F : G.Loop (s, m + 1) → ℂ)
        (e.1, Dart.rev ⟨v, e.1, e.2⟩ :: (L ++ [⟨v, e.1, e.2⟩])))) =
      (∑ b, F (consVertex (2 * m + 2) (v, L) b)) / ((μ v * weight μ (v, L) : ℝ) : ℂ) := by
  rw [Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (hG v b)) with hb | hb
  · have : IsEmpty (Fin (G.adj v b)) := by rw [hb]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm, div_eq_zero_iff]
    refine Or.inl (by_contra fun hne => ?_)
    have h1 := hF _ hne 0
    have : Fact (1 < 2 * m + 2) := ⟨by omega⟩
    rw [zero_add, consVertex, if_pos rfl, consVertex, if_neg one_ne_zero, ZMod.val_one,
      G.adj_comm] at h1
    exact h1 hb
  · have : Unique (Fin (G.adj v b)) := by rw [hb]; infer_instance
    have hs : G.side b = s := by
      have h1 := G.side_ne v b (by rw [hb]; exact one_ne_zero)
      have h2 : G.side v = !s := h.1
      rw [h2] at h1
      exact (Bool.eq_not.2 h1.symm).trans (Bool.not_not s)
    have h' : G.IsLoop (s, m + 1)
        (b, Dart.rev ⟨v, b, default⟩ :: (L ++ [(⟨v, b, default⟩ : G.Dart)])) :=
      ⟨hs, by have := h.2.1; simp at this ⊢; omega, rfl, h.2.2.append ⟨rfl, rfl⟩⟩
    rw [Fintype.sum_unique, Checks.HalfTop.extend_of_isLoop _ h']
    change _ * (_ * (F (vertices (2 * m + 2) _) / (weight μ _ : ℝ))) = _
    rw [vertices_cons b _ _ h.2.1]
    have hw : weight μ (b, Dart.rev ⟨v, b, default⟩ :: (L ++ [(⟨v, b, default⟩ : G.Dart)])) =
        μ b * √(μ b) * √(μ v) * (weight μ (v, L) / μ v) := by
      rw [weight, weight, mul_div_cancel_left₀ _ (hμ v).ne']
      simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons, List.prod_append,
        List.prod_nil, mul_one]
      rw [show (Dart.rev (⟨v, b, default⟩ : G.Dart)).src = b from rfl]
      ring
    have h1 : (√(μ b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hμ b)).ne'
    have h2 : (√(μ v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hμ v)).ne'
    have h3 : (μ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ b).ne'
    have h4 : (μ v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hμ v).ne'
    have h5 : (weight μ (v, L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos hμ _).ne'
    have h6 : (μ v : ℂ) = (√(μ v) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hμ v).le]
    rw [hw, Real.sqrt_div (hμ b).le]
    push_cast
    field_simp
    rw [h6]
    rfl

/-- The rotation turns a closed walk by two vertices. -/
theorem act_rotation_loopFun (F : (ZMod (2 * m + 2) → V) → ℂ) (l : G.Loop (s, m + 1)) :
    (G.planarAlgebra μ hμ).act (AnnularTangle.rotation s m) (fun _ => loopFun μ F) l =
      F (fun j => vertices (2 * m + 2) l.1 (j + 1 + 1)) / weight μ l.1 := by
  obtain ⟨⟨v, L⟩, h⟩ := l
  obtain ⟨α, d, e, γ, rfl, hα⟩ := exists_eq_append_cons_cons (L := L) (i := 0)
    (by have := h.2.1; dsimp only at this; omega)
  obtain rfl := List.length_eq_zero_iff.1 hα
  obtain ⟨v', w, k⟩ := d
  obtain ⟨w', x, k'⟩ := e
  obtain rfl : v' = v := h.2.2.1
  obtain rfl : w' = w := h.2.2.2.1
  refine (AnnularTangle.act_rotation hμ _ h).trans ?_
  have hγ : γ.length = 2 * m := by have := h.2.1; simp at this; omega
  have h' : G.IsLoop (s, m + 1) (x, γ ++ [(⟨v', w', k⟩ : G.Dart), ⟨w', x, k'⟩]) := by
    refine ⟨?_, by simp [hγ]; omega, h.2.2.2.2.append ⟨rfl, rfl, rfl⟩⟩
    have h1 := G.side_ne v' w' k.pos.ne'
    have h2 := G.side_ne w' x k'.pos.ne'
    have h3 : G.side v' = s := h.1
    rw [← h3]
    exact (Bool.eq_not.2 h2.symm).trans (Bool.eq_not.2 h1).symm
  have hv : vertices (2 * m + 2) (x, γ ++ [(⟨v', w', k⟩ : G.Dart), ⟨w', x, k'⟩]) = fun j =>
      vertices (2 * m + 2) (v', [] ++ (⟨v', w', k⟩ : G.Dart) :: ⟨w', x, k'⟩ :: γ) (j + 1 + 1) := by
    funext j
    have hj := ZMod.val_lt j
    rcases Nat.lt_or_ge (2 * m) j.val with h1 | h1
    · have h2 : j.val = γ.length + 1 := by omega
      have h3 : j + 1 + 1 = ((0 : ℕ) + 1 : ZMod (2 * m + 2)) := by
        have h4 := congrArg (Nat.cast : ℕ → ZMod (2 * m + 2)) h2
        rw [ZMod.natCast_zmod_val, hγ] at h4
        have h5 := ZMod.natCast_self (2 * m + 2)
        push_cast at h4 h5 ⊢
        linear_combination h4 + h5
      rw [vertices, h2, Checks.HalfTop.vertexAt_append_cons, h3]
      exact (vertices_length_add_one (α := []) h).symm
    · have h2 : j + 1 + 1 = ((2 + j.val : ℕ) : ZMod (2 * m + 2)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        push_cast
        ring
      rw [vertices, vertexAt_append_left x _ (h1.trans_eq hγ.symm), h2]
      refine Eq.trans ?_ (vertices_natCast h (by omega)).symm
      exact (vertexAt_append_right v' [(⟨v', w', k⟩ : G.Dart), ⟨w', x, k'⟩] γ j.val).symm
  rw [Checks.HalfTop.extend_of_isLoop _ h']
  change _ * (F (vertices (2 * m + 2) _) / (weight μ _ : ℝ)) = _
  have hw : weight μ (x, γ ++ [(⟨v', w', k⟩ : G.Dart), ⟨w', x, k'⟩]) = μ x / μ v' *
      weight μ (v', [] ++ (⟨v', w', k⟩ : G.Dart) :: ⟨w', x, k'⟩ :: γ) := by
    have h1 := (hμ v').ne'
    simp only [weight, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil]
    field_simp
  have hc : (μ x / μ v' : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.2 (hμ x).ne') (Complex.ofReal_ne_zero.2 (hμ v').ne')
  rw [hv, hw, Complex.ofReal_mul, Complex.ofReal_div, ← mul_div_assoc, mul_div_mul_left _ _ hc]

/-! ### Lowest weight vectors -/

omit [Fintype V] in
/-- A walk that is turned is closed exactly if the walk is. -/
theorem isClosedWalk_add_iff {n : ℕ} {adj : V → V → Prop} {M : ZMod n → V} (a : ZMod n) :
    CupInsertion.IsClosedWalk adj (fun j => M (j + a)) ↔ CupInsertion.IsClosedWalk adj M := by
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · have := h (j - a)
    dsimp only at this
    rwa [add_right_comm, sub_add_cancel] at this
  · dsimp only
    rw [add_right_comm]
    exact h _

omit [Fintype V] in
/-- The vertices next to an inserted vertex are equal. -/
theorem insertVertex_add_two {r : G.Row} (h : G.IsLoop (s, m) r) {i : ℕ} (hi : i < 2 * m + 1)
    (b : V) : insertVertex (2 * m + 2) r i b (i + 1 + 1) = vertexAt r i := by
  have e : (i + 1 + 1 : ZMod (2 * m + 2)) = ((i + 2 : ℕ) : ZMod (2 * m + 2)) := by
    push_cast
    ring
  rw [e]
  rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi'
  · rw [ZMod.natCast_self, insertVertex, ZMod.val_zero, if_pos (Nat.zero_le _), ← h.2.1]
    exact (Checks.HalfTop.vertexAt_length_of_isPath h.2.2).symm
  · rw [insertVertex, ZMod.val_natCast_of_lt (by omega), if_neg (by omega), if_neg (by omega)]
    rfl

omit [Fintype V] in
/-- Another first vertex. -/
theorem update_consVertex {n : ℕ} {r : G.Row} (b c : V) :
    Function.update (consVertex n r b) 0 c = consVertex n r c := by
  funext j
  by_cases hj : j = 0
  · rw [hj, Function.update_self, consVertex, if_pos rfl]
  · rw [Function.update_of_ne hj, consVertex, consVertex, if_neg hj, if_neg hj]

omit [Fintype V] in
/-- The two vertices next to a vertex put before a row. -/
theorem consVertex_one (r : G.Row) (b : V) :
    consVertex (2 * m + 2) r b (0 - 1) = vertexAt r (2 * m) ∧
      consVertex (2 * m + 2) r b (0 + 1) = r.1 := by
  have : Fact (1 < 2 * m + 2) := ⟨by omega⟩
  have e : (0 - 1 : ZMod (2 * m + 2)) = ((2 * m + 1 : ℕ) : ZMod (2 * m + 2)) := by
    have := ZMod.natCast_self (2 * m + 2)
    push_cast at this ⊢
    linear_combination -this
  have h1 : (0 - 1 : ZMod (2 * m + 2)) ≠ 0 := by
    rw [zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  constructor
  · rw [consVertex, if_neg h1, e, ZMod.val_natCast_of_lt (by omega), Nat.add_sub_cancel]
  · rw [zero_add, consVertex, if_neg one_ne_zero, ZMod.val_one]
    rfl

omit [Fintype V] in
/-- The steps of a closed walk change the side. -/
theorem side_add_one {n : ℕ} {M : ZMod n → V}
    (hM : CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M) (j : ZMod n) :
    G.side (M (j + 1)) = !G.side (M j) :=
  Bool.eq_not.2 (G.side_ne _ _ (hM j)).symm

omit [Fintype V] in
/-- The function on closed walks is supported on the walks of the loops. -/
theorem exists_of_walkFun_ne_zero {f : G.Loop (s, m + 1) → ℂ} {M : ZMod (2 * m + 2) → V}
    (h : walkFun μ f M ≠ 0) : ∃ l : G.Loop (s, m + 1), vertices (2 * m + 2) l.1 = M :=
  by_contra fun h' => h (dif_neg h')

omit [Fintype V] in
/-- The function on closed walks vanishes elsewhere. -/
theorem isClosedWalk_of_walkFun_ne_zero {f : G.Loop (s, m + 1) → ℂ} {M : ZMod (2 * m + 2) → V}
    (h : walkFun μ f M ≠ 0) : CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M := by
  obtain ⟨l, rfl⟩ := exists_of_walkFun_ne_zero h
  exact isClosedWalk_vertices (m := m + 1) l.2

omit [Fintype V] in
/-- The function on closed walks is supported on walks that start at one side. -/
theorem side_of_walkFun_ne_zero {f : G.Loop (s, m + 1) → ℂ} {M : ZMod (2 * m + 2) → V}
    (h : walkFun μ f M ≠ 0) : G.side (M 0) = s := by
  obtain ⟨l, rfl⟩ := exists_of_walkFun_ne_zero h
  exact l.2.1

variable {ω : ℂ} {f : G.Loop (s, m + 1) → ℂ}

include hG in
/-- The rotation of a lowest weight vector, on closed walks. -/
theorem walkFun_add_two (hf : AnnularTangle.IsLowestWeightVector (G.planarAlgebra μ hμ) ω f)
    (M : ZMod (2 * m + 2) → V) :
    walkFun μ f (fun j => M (j + 1 + 1)) = ω * walkFun μ f M := by
  by_cases h : ∃ l : G.Loop (s, m + 1), vertices (2 * m + 2) l.1 = M
  · obtain ⟨l, rfl⟩ := h
    have h1 := act_rotation_loopFun hμ (walkFun μ f) l
    rw [loopFun_walkFun hμ hG] at h1
    have h2 := h1.symm.trans (congrFun hf.act_rotation l)
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 (weight_pos hμ l.1).ne')] at h2
    rw [h2, walkFun_vertices hG, Pi.smul_apply, smul_eq_mul]
    ring
  · have h1 : walkFun μ f M = 0 := by_contra fun h1 => h (exists_of_walkFun_ne_zero h1)
    rw [h1, mul_zero]
    by_contra h2
    have h3 : CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) fun j => M (j + (1 + 1)) := by
      simpa only [add_assoc] using isClosedWalk_of_walkFun_ne_zero h2
    rw [isClosedWalk_add_iff] at h3
    refine h (exists_loop h3 ?_)
    rw [← side_of_walkFun_ne_zero h2, side_add_one h3, side_add_one h3, Bool.not_not]

include hG in
/-- The caps of a lowest weight vector, on closed walks. -/
theorem sum_walkFun_update (hf : AnnularTangle.IsLowestWeightVector (G.planarAlgebra μ hμ) ω f)
    (M : ZMod (2 * m + 2) → V) (t : ZMod (2 * m + 2)) (h : M (t - 1) = M (t + 1)) :
    ∑ b, walkFun μ f (Function.update M t b) = 0 := by
  by_contra hne
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨l, hl⟩ := exists_of_walkFun_ne_zero hb₀
  have : Fact (1 < 2 * m + 2) := ⟨by omega⟩
  have hl' : vertices (2 * m + 2) l.1 (t - 1) = vertices (2 * m + 2) l.1 (t + 1) := by
    rw [hl, Function.update_of_ne (by simp), Function.update_of_ne (by simp), h]
  have hu (b : V) : Function.update M t b = Function.update (vertices (2 * m + 2) l.1) t b := by
    rw [hl, Function.update_idem]
  simp only [hu] at hne
  have hF := loopFun_walkFun hμ hG f
  obtain ⟨⟨v, L⟩, hL⟩ := l
  by_cases ht : t = 0
  · subst ht
    obtain ⟨d, γ, e, rfl⟩ : ∃ d γ e, L = d :: (γ ++ [e]) := by
      have h1 : L.length = 2 * m + 2 := hL.2.1
      obtain ⟨d, L, rfl⟩ := List.exists_cons_of_length_pos (l := L) (by omega)
      have h2 : L ≠ [] := fun h2 => by simp [h2] at h1
      exact ⟨d, L.dropLast, L.getLast h2, by rw [List.dropLast_append_getLast]⟩
    have hγ : γ.length = 2 * m := by have := hL.2.1; simp at this; omega
    have h0 : G.IsLoop (!s, m) (d.dst, γ) := by
      dsimp only at hl'
      rw [vertices_cons v d e hγ, (consVertex_one _ _).1, (consVertex_one _ _).2] at hl'
      have h1 := (isPath_append_iff.1 hL.2.2.2).1
      rw [hγ, hl'] at h1
      have h2 : d.src = v := hL.2.2.1
      have h3 : G.side v = s := hL.1
      refine ⟨?_, hγ, h1⟩
      rw [← h3, ← h2]
      exact Bool.eq_not.2 (G.side_ne _ _ d.index.pos.ne').symm
    have h1 := sum_lastCap_loopFun hμ hG (F := walkFun μ f)
      (fun _ => isClosedWalk_of_walkFun_ne_zero) h0
    rw [hF, (AnnularTangle.act_lastCap_eq_zero_iff hμ f).1 hf.act_lastCap _ _ h0, eq_comm,
      div_eq_iff (Complex.ofReal_ne_zero.2 (mul_pos (hμ _) (weight_pos hμ _)).ne')] at h1
    simp only [vertices_cons v d e hγ, update_consVertex] at hne
    exact hne (h1.trans (zero_mul _))
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero ((ZMod.val_ne_zero t).2 ht)
    have hi' : i < 2 * m + 1 := by have := ZMod.val_lt t; omega
    obtain rfl : t = i + 1 := by
      rw [← ZMod.natCast_zmod_val t, hi]
      push_cast
      rfl
    obtain ⟨α, d, e, β, rfl, rfl⟩ := exists_eq_append_cons_cons (L := L) (i := i)
      (by have := hL.2.1; dsimp only at this; omega)
    have he : e.src = d.dst := (isPath_append_iff.1 hL.2.2).2.2.1
    obtain ⟨hM0, hM1, hM2⟩ := vertices_two_edges hL
    rw [add_sub_cancel_right] at hl'
    obtain rfl : e = d.rev := (eq_rev_iff hG he).2 (hM0.symm.trans (hl'.trans hM2))
    obtain ⟨h0, hd⟩ := isLoop_backtrack_iff.1 hL
    have h1 := act_cap_loopFun hμ hG (F := walkFun μ f)
      (fun _ => isClosedWalk_of_walkFun_ne_zero) ⟨α.length, hi'⟩ ⟨_, h0⟩
    rw [hF, hf.act_cap, eq_comm, div_eq_iff (Complex.ofReal_ne_zero.2
      (mul_pos (hμ _) (weight_pos hμ _)).ne')] at h1
    have hi'' : α.length + 1 < 2 * m + 2 := by omega
    simp only [vertices_eq_insertVertex hd, update_insertVertex hi''] at hne
    exact hne (h1.trans (zero_mul _))

include hG in
/-- **Cap-free functions are lowest weight vectors.** The cap-free functions of the proofs with
rotation eigenvalue `η` on the closed walks of length `2 * m + 2` correspond to the official lowest
weight vectors with eigenvalue `η ^ 2`, which live on the loops that start at one side. -/
theorem bijOn_loopFun (η : ℂ) :
    Set.BijOn (fun g : (ZMod (2 * m + 2) → V) → ℂ => (loopFun μ g : G.Loop (s, m + 1) → ℂ))
      {g | CupInsertion.IsCapFree (fun v w => G.adj v w ≠ 0) g η}
      {f | AnnularTangle.IsLowestWeightVector (G.planarAlgebra μ hμ) (η ^ 2) f} := by
  refine ⟨fun g hg => ⟨fun i => funext fun l => ?_,
    (AnnularTangle.act_lastCap_eq_zero_iff hμ _).2 fun v L hL => ?_, funext fun l => ?_⟩,
    fun g hg g' hg' h => ?_, fun f hf => ?_⟩
  · have h := hg.cap (insertVertex (2 * m + 2) l.1 i l.1.1) ((i : ℕ) + 1) (by
      rw [add_sub_cancel_right, insertVertex_natCast (by omega), insertVertex_add_two l.2 i.2])
    simp only [update_insertVertex (n := 2 * m + 2) (Nat.add_lt_add_right i.2 1)] at h
    refine (act_cap_loopFun hμ hG hg.supp i l).trans ?_
    rw [h, zero_div]
    rfl
  · have h := hg.cap (consVertex (2 * m + 2) (v, L) v) 0 (by
      rw [(consVertex_one _ _).1, (consVertex_one _ _).2, ← hL.2.1]
      exact Checks.HalfTop.vertexAt_length_of_isPath hL.2.2)
    simp only [update_consVertex] at h
    rw [sum_lastCap_loopFun hμ hG hg.supp hL, h, zero_div]
  · refine (act_rotation_loopFun hμ g l).trans ?_
    rw [hg.rot fun j => vertices (2 * m + 2) l.1 (j + 1), hg.rot (vertices (2 * m + 2) l.1),
      ← mul_assoc, ← sq]
    exact mul_div_assoc _ _ _
  · have h1 : ∀ M, CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M → G.side (M 0) = s →
        g M = g' M := by
      intro M hM hs
      obtain ⟨l, rfl⟩ := exists_loop hM hs
      exact (div_left_inj' (Complex.ofReal_ne_zero.2 (weight_pos hμ l.1).ne')).1 (congrFun h l)
    funext M
    by_cases hM : CupInsertion.IsClosedWalk (fun v w => G.adj v w ≠ 0) M
    · by_cases hs : G.side (M 0) = s
      · exact h1 M hM hs
      · have h2 := h1 (fun j => M (j + -1)) ((isClosedWalk_add_iff _).2 hM) (by
          have := side_add_one hM (0 + -1)
          rw [zero_add, neg_add_cancel] at this
          rw [zero_add]
          cases h1 : G.side (M (-1)) <;> cases s <;> simp_all)
        have h3 := hg.rot fun j => M (j + -1)
        have h4 := hg'.rot fun j => M (j + -1)
        simp only [add_neg_cancel_right] at h3 h4
        rw [h3, h4, h2]
    · rw [by_contra fun h2 => hM (hg.supp M h2), by_contra fun h2 => hM (hg'.supp M h2)]
  · refine ⟨fun M => walkFun μ f M + η * walkFun μ f fun j => M (j + -1),
      ⟨fun M hM => ?_, fun M t h => ?_, fun M => ?_⟩, ?_⟩
    · by_contra h
      rw [by_contra fun h2 => h (isClosedWalk_of_walkFun_ne_zero h2), by_contra fun h2 => h
        ((isClosedWalk_add_iff _).1 (isClosedWalk_of_walkFun_ne_zero h2)), mul_zero, add_zero] at hM
      exact hM rfl
    · have h1 (b : V) : (fun j => Function.update M t b (j + -1)) =
          Function.update (fun j => M (j + -1)) (t + 1) b := by
        funext j
        by_cases hj : j = t + 1
        · rw [hj, add_neg_cancel_right, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne fun h => hj (by rw [← h]; ring)]
      simp only [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_walkFun_update hμ hG hf M t h,
        sum_walkFun_update hμ hG hf _ (t + 1) (by simpa [sub_eq_add_neg] using h), mul_zero,
        add_zero]
    · have h1 := walkFun_add_two hμ hG hf fun j => M (j + -1)
      simp only [add_neg_cancel_right] at h1
      simp only [neg_add_cancel_right]
      rw [h1]
      ring
    · funext l
      have h1 : walkFun μ f (fun j => vertices (2 * m + 2) l.1 (j + -1)) = 0 := by
        by_contra h1
        have h2 := isClosedWalk_of_walkFun_ne_zero h1
        have h3 := side_add_one h2 0
        have h4 := side_of_walkFun_ne_zero h1
        have h5 : G.side (vertices (2 * m + 2) l.1 0) = s := l.2.1
        rw [h4, zero_add, add_neg_cancel, h5] at h3
        exact absurd h3 (by simp)
      dsimp only
      rw [loopFun, h1, mul_zero, add_zero]
      exact congrFun (loopFun_walkFun hμ hG f) l

end Published2.Links.LoopFunction
