/-
The order of two loops at the two ends of a shared edge.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Slots

/-!
# The order of two loops at the two ends of an edge

Twice the point of a visit with its inward vector is twice the centre of the square, so along an
edge the inward vectors of two squares change by a multiple of the edge while the edge is turned
round. The order on the middle of the edge is then reversed, as soon as neither square is seen
edge on and the two are not in one plane with the edge on one side of it. For a piece of a
segment the latter is where the genericity of `f` enters.

## Main results

* `FurtherTheory.WalkerWang.edgeFirst_otherEnd`: the order is reversed at the other end.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang

namespace OtherEnd

variable {S : HalfSpaceLattice}

/-- The sum of two axis vectors in space. -/
def diag (u w : Fin 3 × Bool) (l : Fin 3) : ℝ := axisVec u l + axisVec w l

/-- The integer coordinates of a point. -/
def coord (p : Point) : Fin 3 → ℤ := ![p.1, p.2.1, p.2.2]

/-- Twice the centre of a square. -/
def centre (P : Plaquette) (l : Fin 3) : ℤ :=
  2 * coord P.1 l + axisVec (P.2 + 1, true) l + axisVec (P.2 + 2, true) l

/-- The value along `f` of an axis with a sign. -/
def height (S : HalfSpaceLattice) (d : Fin 3 × Bool) : ℝ := (if d.2 then 1 else -1) * S.f d.1

/-- An end of a corner between the axes `u` and `w` that the loop may take at a node. -/
def OnCorner (S : HalfSpaceLattice) (x : Node) (u w : Fin 3 × Bool) : End → Prop
  | Sum.inl d => d = u ∨ d = w
  | Sum.inr s =>
    if s then min (S.nodeOf x.1 u : ℕ) (S.nodeOf x.1 w) ≤ x.2 ∧
      (x.2 : ℕ) < max (S.nodeOf x.1 u : ℕ) (S.nodeOf x.1 w)
    else min (S.nodeOf x.1 u : ℕ) (S.nodeOf x.1 w) < x.2 ∧
      (x.2 : ℕ) ≤ max (S.nodeOf x.1 u : ℕ) (S.nodeOf x.1 w)

/-- A square is determined by its centre. -/
theorem centre_injective : Function.Injective centre := by
  rintro ⟨⟨a, b, c⟩, n⟩ ⟨⟨a', b', c'⟩, n'⟩ h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  fin_cases n <;> fin_cases n' <;> simp [centre, coord, axisVec] at h₀ h₁ h₂ ⊢ <;> omega

/-- A visit of a corner lies between its two axes. -/
theorem cornerVisits_data {p : Point} {u w : Fin 3 × Bool} {v : Visit}
    (hv : v ∈ S.cornerVisits p u w) :
    v.node.1 = p ∧ v.inward = diag u w ∧ OnCorner S v.node u w v.back ∧
      OnCorner S v.node u w v.forth := by
  simp only [HalfSpaceLattice.cornerVisits, List.mem_map, List.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  have hi := (S.nodeOf p u).isLt
  have hj := (S.nodeOf p w).isLt
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [Visit.back, Visit.forth, Visit.node]
  all_goals by_cases hij : (S.nodeOf p u : ℕ) ≤ S.nodeOf p w
  all_goals simp only [hij, if_true, if_false, decide_true, decide_false, Bool.not_true,
    Bool.not_false]
  on_goal 1 => by_cases h : (S.nodeOf p u : ℕ) + t = S.nodeOf p u
  on_goal 3 => by_cases h : (S.nodeOf p u : ℕ) - t = S.nodeOf p u
  on_goal 5 => by_cases h : (S.nodeOf p u : ℕ) + t = S.nodeOf p w
  on_goal 7 => by_cases h : (S.nodeOf p u : ℕ) - t = S.nodeOf p w
  all_goals first
    | (rw [if_pos h]; simp [OnCorner])
    | (rw [if_neg h]; simp [OnCorner]; omega)

/-- **What a visit shows**: the two axes of its corner, the centre of its square, and ends between
the two axes. -/
theorem exists_corner (P : Plaquette) (i : Fin (loopLength S P)) :
    ∃ u w : Fin 3 × Bool, u.1 ≠ w.1 ∧ (visit S P i).inward = diag u w ∧
      (∀ l, 2 * coord (visit S P i).node.1 l + axisVec u l + axisVec w l = centre P l) ∧
      OnCorner S (visit S P i).node u w (visit S P i).back ∧
      OnCorner S (visit S P i).node u w (visit S P i).forth := by
  obtain ⟨⟨a, b, c⟩, n⟩ := P
  have hv : visit S ((a, b, c), n) i ∈ S.visits ((a, b, c), n) := List.get_mem _ _
  simp only [HalfSpaceLattice.visits, List.mem_append] at hv
  have hne : ∀ n : Fin 3, n + 1 ≠ n + 2 ∧ n + 2 ≠ n + 1 := by decide
  rcases hv with ((hv | hv) | hv) | hv <;> obtain ⟨hp, hm, hb, hf⟩ := cornerVisits_data hv <;>
    refine ⟨_, _, ?_, hm, fun l => ?_, hb, hf⟩ <;>
    first
    | exact (hne n).1
    | exact (hne n).2
    | (rw [hp]
       fin_cases n <;> fin_cases l <;>
         simp [centre, coord, axisVec, HalfSpaceLattice.step] <;> ring)

/-- Different squares at one point have different inward vectors. -/
theorem diag_ne {P Q : Plaquette} (hPQ : P ≠ Q) {p : Point} {u w u' w' : Fin 3 × Bool}
    (h : ∀ l, 2 * coord p l + axisVec u l + axisVec w l = centre P l)
    (h' : ∀ l, 2 * coord p l + axisVec u' l + axisVec w' l = centre Q l) :
    diag u w ≠ diag u' w' := fun e => hPQ <| centre_injective <| funext fun l => by
  have h₀ := congrFun e l
  simp only [diag] at h₀
  norm_cast at h₀
  have := h l
  have := h' l
  omega

/-- An axis seen from the viewer is no line of sight of an axis of another kind. -/
theorem det3_axis_ne_zero {d w : Fin 3 × Bool} (h : d.1 ≠ w.1) :
    det3 (fun i => (axisVec d i : ℝ)) (diag d w) (-S.n) ≠ 0 := by
  let v : Fin 3 → ℤ := ![axisVec d 1 * axisVec w 2 - axisVec d 2 * axisVec w 1,
    axisVec d 2 * axisVec w 0 - axisVec d 0 * axisVec w 2,
    axisVec d 0 * axisVec w 1 - axisVec d 1 * axisVec w 0]
  have hv : v ≠ 0 := by
    revert d w
    decide
  have := S.n_generic v hv
  contrapose! this
  simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  simp only [det3, diag, Pi.neg_apply] at this
  linarith

/-- Two squares at an edge on one side of it span space with it. -/
theorem det3_axis_diag_ne_zero {d w w' : Fin 3 × Bool} (h : d.1 ≠ w.1) (h' : d.1 ≠ w'.1)
    (hne : diag d w ≠ diag d w')
    (hside : (0 < det3 (fun i => (axisVec d i : ℝ)) (diag d w) (-S.n)) ↔
      0 < det3 (fun i => (axisVec d i : ℝ)) (diag d w') (-S.n)) :
    det3 (fun i => (axisVec d i : ℝ)) (diag d w) (diag d w') ≠ 0 := by
  have hw := det3_axis_ne_zero (S := S) h
  obtain ⟨a, s⟩ := d
  obtain ⟨b, t⟩ := w
  obtain ⟨c, r⟩ := w'
  fin_cases a <;> fin_cases b <;> fin_cases c <;> cases t <;> cases r <;>
    simp [det3, diag, axisVec] at h h' hne hside hw ⊢ <;> cases s <;> simp at * <;>
    first
    | done
    | (rcases lt_or_gt_of_ne hw with k | k <;>
        first
        | linarith [hside.1 (by linarith)]
        | linarith [hside.2 (by linarith)])

/-- A diagonal at a piece of a segment is not seen along it. -/
theorem det3_segment_ne_zero {u w : Fin 3 × Bool} (h : u.1 ≠ w.1) :
    det3 S.f (diag u w) (-S.n) ≠ 0 := by
  intro e
  apply S.f_transverse_diagonal u w h
  simp only [det3, diag, Pi.neg_apply] at e ⊢
  linarith

/-- Two diagonals in one plane with `f` on one side of it that share the axis of their first
vectors: their intervals along `f` do not overlap. -/
theorem not_overlap_of_shared {u w u' w' : Fin 3 × Bool} (hu : u.1 = u'.1) (hw : w.1 ≠ w'.1)
    (h : u.1 ≠ w.1) (h' : u'.1 ≠ w'.1)
    (hdet : det3 S.f (diag u w) (diag u' w') = 0)
    (hside : (0 < det3 S.f (diag u w) (-S.n)) ↔ 0 < det3 S.f (diag u' w') (-S.n))
    (h₁ : min (height S u) (height S w) < max (height S u') (height S w'))
    (h₂ : min (height S u') (height S w') < max (height S u) (height S w)) : False := by
  obtain ⟨x, σ⟩ := u
  obtain ⟨y, ρ⟩ := w
  obtain ⟨x', τ⟩ := u'
  obtain ⟨z, π⟩ := w'
  obtain rfl : x = x' := hu
  simp only at hw h h'
  have hW₀ : height S (y, ρ) ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num) (S.f_ne_zero y)
  have hW₁ : height S (z, π) ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num) (S.f_ne_zero z)
  have hf : ∀ l, S.f l = height S (y, ρ) * diag (x, σ) (y, ρ) l +
      height S (z, π) * diag (x, τ) (z, π) l := by
    intro l
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at hw h h' <;>
      cases σ <;> cases ρ <;> cases τ <;> cases π <;>
      simp [det3, diag, axisVec] at hdet <;>
      fin_cases l <;> simp [diag, height, axisVec] <;> linarith
  have hD := det3_segment_ne_zero (S := S) (u := (x, σ)) (w := (y, ρ)) h
  have hzero : height S (y, ρ) * det3 S.f (diag (x, σ) (y, ρ)) (-S.n) +
      height S (z, π) * det3 S.f (diag (x, τ) (z, π)) (-S.n) = 0 := by
    simp only [det3]
    rw [hf 0, hf 1, hf 2]
    ring
  have hneg : height S (y, ρ) * height S (z, π) < 0 := by
    rcases lt_or_gt_of_ne hD with k | k
    · have k' := not_lt.1 (mt hside.2 k.asymm)
      rcases lt_or_gt_of_ne hW₀ with a | a <;> rcases lt_or_gt_of_ne hW₁ with b | b <;> nlinarith
    · have k' := hside.1 k
      rcases lt_or_gt_of_ne hW₀ with a | a <;> rcases lt_or_gt_of_ne hW₁ with b | b <;> nlinarith
  have hx := hf x
  have hU : height S (x, σ) =
      height S (y, ρ) + (if σ = τ then 1 else -1) * height S (z, π) := by
    cases σ <;> cases τ <;> simp [diag, axisVec, h, h'] at hx ⊢ <;>
      simp only [height, if_true, if_false, Bool.false_eq_true] at hx ⊢ <;> linarith
  have hU' : height S (x, τ) =
      (if σ = τ then 1 else -1) * height S (y, ρ) + height S (z, π) := by
    cases σ <;> cases τ <;> simp [diag, axisVec, h, h'] at hx ⊢ <;>
      simp only [height, if_true, if_false, Bool.false_eq_true] at hx ⊢ <;> linarith
  rw [hU, hU'] at h₁ h₂
  generalize height S (y, ρ) = W at h₁ h₂ hneg
  generalize height S (z, π) = W' at h₁ h₂ hneg
  simp only [min_lt_iff, lt_max_iff] at h₁ h₂
  rcases mul_neg_iff.1 hneg with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at h₁ h₂ <;>
    rcases h₁ with (_ | _) | (_ | _) <;> rcases h₂ with (_ | _) | (_ | _) <;> linarith

/-- **Two squares at a piece of a segment on one side of it** span space with it. -/
theorem det3_segment_diag_ne_zero {u w u' w' : Fin 3 × Bool} (h : u.1 ≠ w.1) (h' : u'.1 ≠ w'.1)
    (hne : diag u w ≠ diag u' w')
    (hside : (0 < det3 S.f (diag u w) (-S.n)) ↔ 0 < det3 S.f (diag u' w') (-S.n))
    (h₁ : min (height S u) (height S w) < max (height S u') (height S w'))
    (h₂ : min (height S u') (height S w') < max (height S u) (height S w)) :
    det3 S.f (diag u w) (diag u' w') ≠ 0 := by
  intro hdet
  have hcomm : ∀ a b, diag a b = diag b a := fun a b => funext fun l => add_comm _ _
  wlog hu : u.1 = u'.1 generalizing u w u' w'
  · have hax : ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' → a ≠ a' → a = b' ∨ b = a' ∨ b = b' := by
      decide
    rcases hax _ _ _ _ h h' hu with e | e | e
    · exact this h h'.symm (hcomm u' w' ▸ hne) (hcomm u' w' ▸ hside)
        (by rwa [max_comm (height S w')]) (by rwa [min_comm (height S w')]) (hcomm u' w' ▸ hdet) e
    · exact this h.symm h' (hcomm u w ▸ hne) (hcomm u w ▸ hside)
        (by rwa [min_comm (height S w)]) (by rwa [max_comm (height S w)]) (hcomm u w ▸ hdet) e
    · exact this h.symm h'.symm (hcomm u' w' ▸ hcomm u w ▸ hne)
        (hcomm u' w' ▸ hcomm u w ▸ hside)
        (by rwa [min_comm (height S w), max_comm (height S w')])
        (by rwa [max_comm (height S w), min_comm (height S w')])
        (hcomm u' w' ▸ hcomm u w ▸ hdet) e
  by_cases hw : w.1 = w'.1
  · have hD := det3_segment_ne_zero (S := S) h
    obtain ⟨x, σ⟩ := u
    obtain ⟨y, ρ⟩ := w
    obtain ⟨x', τ⟩ := u'
    obtain ⟨z, π⟩ := w'
    obtain rfl : x = x' := hu
    obtain rfl : y = z := hw
    have := S.f_ne_zero
    fin_cases x <;> fin_cases y <;> simp at h <;> cases σ <;> cases ρ <;> cases τ <;> cases π <;>
      simp [det3, diag, axisVec] at hdet hne hside hD <;>
      first
      | (exact this _ hdet)
      | (rcases lt_or_gt_of_ne hD with k | k <;>
          first
          | linarith [hside.1 (by linarith)]
          | linarith [hside.2 (by linarith)])
      | exact hdet.elim (this _) fun k => by norm_num at k
  · exact not_overlap_of_shared hu hw h h' hdet hside h₁ h₂

/-- Higher along `f` is later along a segment. -/
theorem height_lt_of_nodeOf_lt {p : Point} {a b : Fin 3 × Bool}
    (h : (S.nodeOf p a : ℕ) < S.nodeOf p b) : height S a < height S b := by
  classical
  have hh : ∀ d, height S d = ∑ i, S.endVec (Sum.inl d) i * S.f i := fun d => by
    obtain ⟨x, s⟩ := d
    fin_cases x <;> cases s <;>
      simp [height, HalfSpaceLattice.endVec, axisVec]
  by_contra hlt
  rw [not_lt, hh, hh] at hlt
  simp only [HalfSpaceLattice.nodeOf] at h
  have := Finset.card_le_card (Finset.monotone_filter_right
    (Finset.univ : Finset (Fin 3 × Bool))
    fun d' _ (hd : HalfSpaceLattice.HasAxis p d' ∧ ∑ i, S.endVec (Sum.inl d') i * S.f i <
      ∑ i, S.endVec (Sum.inl b) i * S.f i) => (⟨hd.1, hd.2.trans_le hlt⟩ :
      HalfSpaceLattice.HasAxis p d' ∧ ∑ i, S.endVec (Sum.inl d') i * S.f i <
      ∑ i, S.endVec (Sum.inl a) i * S.f i))
  omega

/-- Two corners with one piece of a segment overlap along `f`. -/
theorem overlap_of_onCorner {x : Node} {u w u' w' : Fin 3 × Bool} {s : Bool}
    (h : OnCorner S x u w (Sum.inr s)) (h' : OnCorner S x u' w' (Sum.inr s)) :
    min (height S u) (height S w) < max (height S u') (height S w') ∧
      min (height S u') (height S w') < max (height S u) (height S w) := by
  have key : ∀ a b a' b' : Fin 3 × Bool,
      min (S.nodeOf x.1 a : ℕ) (S.nodeOf x.1 b) <
        max (S.nodeOf x.1 a' : ℕ) (S.nodeOf x.1 b') →
      min (height S a) (height S b) < max (height S a') (height S b') := by
    intro a b a' b' hlt
    simp only [min_lt_iff, lt_max_iff] at hlt ⊢
    exact hlt.imp (Or.imp height_lt_of_nodeOf_lt height_lt_of_nodeOf_lt)
      (Or.imp height_lt_of_nodeOf_lt height_lt_of_nodeOf_lt)
  cases s <;> simp only [OnCorner, if_true, if_false, Bool.false_eq_true] at h h' <;>
    exact ⟨key _ _ _ _ (by omega), key _ _ _ _ (by omega)⟩

/-- Reversing the edge and moving both vectors along it reverses the order. -/
theorem edgeFirst_neg {d m m' : Fin 3 → ℝ} {c : ℝ} (h : det3 d m (-S.n) ≠ 0)
    (h' : det3 d m' (-S.n) ≠ 0)
    (hd : ((0 < det3 d m (-S.n)) ↔ 0 < det3 d m' (-S.n)) → det3 d m m' ≠ 0) :
    edgeFirst S (-d) (fun l => m l - c * d l) (fun l => m' l - c * d l) =
      !edgeFirst S d m m' := by
  have e : ∀ x y, det3 (-d) (fun l => x l - c * d l) y = -det3 d x y := fun x y => by
    simp only [det3, Pi.neg_apply]
    ring
  have e' : det3 d m (fun l => m' l - c * d l) = det3 d m m' := by
    simp only [det3]
    ring
  simp only [edgeFirst, e, e']
  generalize det3 d m (-S.n) = a at h hd ⊢
  generalize det3 d m' (-S.n) = b at h' hd ⊢
  generalize det3 d m m' = D at hd ⊢
  rcases lt_or_gt_of_ne h with ha | ha <;> rcases lt_or_gt_of_ne h' with hb | hb <;>
    simp [ha, hb, ha.not_gt, hb.not_gt] at hd ⊢
  all_goals rcases lt_or_gt_of_ne hd with k | k <;> simp [k.le, k.not_ge]

/-- **The two ends of an edge**: opposite vectors, and the points differ by the axis or not at
all. -/
theorem ends_of_endEdge_eq {x y : Node} {e e' : End} (he : e ∈ S.ends x) (he' : e' ∈ S.ends y)
    (hne : x ≠ y) (h : endEdge x e = endEdge y e') :
    S.endVec e' = -S.endVec e ∧
      ((∃ d, e = Sum.inl d ∧ ∀ l, coord y.1 l = coord x.1 l + axisVec d l) ∨
        ∃ s, e = Sum.inr s ∧ y.1 = x.1) := by
  have hs : End.sense e ≠ End.sense e' := fun hs => hne (endEdge_inj he he' h hs).1
  obtain ⟨⟨x₀, x₁, x₂⟩, k⟩ := x
  obtain ⟨⟨y₀, y₁, y₂⟩, m⟩ := y
  simp only [HalfSpaceLattice.ends, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
  rcases e with ⟨i, s⟩ | s <;> rcases e' with ⟨i', s'⟩ | s'
  · simp only [endEdge, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hp, rfl⟩ := h
    obtain ⟨hx, -⟩ := he
    obtain ⟨hy, -⟩ := he'
    have hs' : s' = !s := by cases s <;> cases s' <;> simp_all [End.sense]
    subst hs'
    refine ⟨funext fun l => ?_, Or.inl ⟨_, rfl, fun l => ?_⟩⟩
    · cases s <;> fin_cases i <;> fin_cases l <;> simp [HalfSpaceLattice.endVec, axisVec]
    · cases s <;> fin_cases i <;> fin_cases l <;>
        simp [HalfSpaceLattice.HasAxis, coord, axisVec] at hp hx hy ⊢ <;> omega
  · simp [endEdge] at h
  · simp [endEdge] at h
  · simp only [endEdge, Sum.inr.injEq] at h
    obtain ⟨hp, -⟩ := Sigma.mk.inj_iff.1 h
    refine ⟨funext fun l => ?_, Or.inr ⟨s, rfl, hp.symm⟩⟩
    cases s <;> cases s' <;> simp_all [HalfSpaceLattice.endVec, End.sense]

end OtherEnd

open OtherEnd in
/-- **The order of two loops on the middle of a shared edge is reversed at its other end.** -/
theorem edgeFirst_otherEnd {S : HalfSpaceLattice} {P Q : Plaquette} (hPQ : P ≠ Q)
    (i i' : Fin (loopLength S P)) (j j' : Fin (loopLength S Q))
    (h : (visit S P i).node = (visit S Q j).node)
    (h' : (visit S P i').node = (visit S Q j').node)
    (hne : (visit S P i).node ≠ (visit S P i').node) {e e' : End}
    (hP : e = (visit S P i).back ∨ e = (visit S P i).forth)
    (hQ : e = (visit S Q j).back ∨ e = (visit S Q j).forth)
    (he' : e' ∈ S.ends (visit S P i').node)
    (hedge : endEdge (visit S P i).node e = endEdge (visit S P i').node e') :
    edgeFirst S (S.endVec e') (visit S P i').inward (visit S Q j').inward =
      !edgeFirst S (S.endVec e) (visit S P i).inward (visit S Q j).inward := by
  obtain ⟨u, w, huw, hm, hc, hb, hf⟩ := exists_corner P i
  obtain ⟨u', w', huw', hm', hc', hb', hf'⟩ := exists_corner Q j
  obtain ⟨a, b, -, hM, hC, -, -⟩ := exists_corner P i'
  obtain ⟨a', b', -, hM', hC', -, -⟩ := exists_corner Q j'
  rw [← h] at hc' hb' hf'
  rw [← h'] at hC'
  have heP : OnCorner S (visit S P i).node u w e := by
    rcases hP with rfl | rfl
    exacts [hb, hf]
  have heQ : OnCorner S (visit S P i).node u' w' e := by
    rcases hQ with rfl | rfl
    exacts [hb', hf']
  have he : e ∈ S.ends (visit S P i).node := by
    rcases hP with rfl | rfl
    exacts [(visit_mem_ends (S := S) P i).1, (visit_mem_ends (S := S) P i).2.1]
  obtain ⟨hvec, hcase⟩ := ends_of_endEdge_eq he he' hne hedge
  have hneD := diag_ne hPQ hc hc'
  rw [hM, hM', hm, hm', hvec]
  rcases hcase with ⟨d, rfl, hy⟩ | ⟨s, rfl, hy⟩
  · have hcoord : ∀ (r₁ r₂ r₃ r₄ : Fin 3 × Bool) (C : Fin 3 → ℤ),
        (∀ l, 2 * coord (visit S P i).node.1 l + axisVec r₁ l + axisVec r₂ l = C l) →
        (∀ l, 2 * coord (visit S P i').node.1 l + axisVec r₃ l + axisVec r₄ l = C l) →
        diag r₃ r₄ = fun l => diag r₁ r₂ l - 2 * S.endVec (Sum.inl d) l := by
      intro r₁ r₂ r₃ r₄ C k₁ k₂
      funext l
      have := k₁ l
      have := k₂ l
      have := hy l
      have : axisVec r₃ l + axisVec r₄ l = axisVec r₁ l + axisVec r₂ l - 2 * axisVec d l := by
        omega
      simp only [diag, HalfSpaceLattice.endVec]
      exact_mod_cast this
    rw [hcoord _ _ _ _ _ hc hC, hcoord _ _ _ _ _ hc' hC']
    have hcomm : ∀ r t, diag r t = diag t r := fun r t => funext fun l => add_comm _ _
    obtain ⟨z, hz, hzd⟩ : ∃ z, d.1 ≠ z.1 ∧ diag u w = diag d z := by
      rcases (heP : d = u ∨ d = w) with rfl | rfl
      exacts [⟨w, huw, rfl⟩, ⟨u, huw.symm, hcomm _ _⟩]
    obtain ⟨z', hz', hzd'⟩ : ∃ z', d.1 ≠ z'.1 ∧ diag u' w' = diag d z' := by
      rcases (heQ : d = u' ∨ d = w') with rfl | rfl
      exacts [⟨w', huw', rfl⟩, ⟨u', huw'.symm, hcomm _ _⟩]
    rw [hzd, hzd'] at hneD ⊢
    exact edgeFirst_neg (det3_axis_ne_zero hz) (det3_axis_ne_zero hz')
      (det3_axis_diag_ne_zero hz hz' hneD)
  · have hsame : ∀ (r₁ r₂ r₃ r₄ : Fin 3 × Bool) (C : Fin 3 → ℤ),
        (∀ l, 2 * coord (visit S P i).node.1 l + axisVec r₁ l + axisVec r₂ l = C l) →
        (∀ l, 2 * coord (visit S P i').node.1 l + axisVec r₃ l + axisVec r₄ l = C l) →
        diag r₃ r₄ = fun l => diag r₁ r₂ l - 0 * S.endVec (Sum.inr s) l := by
      intro r₁ r₂ r₃ r₄ C k₁ k₂
      funext l
      have := k₁ l
      have k := k₂ l
      rw [hy] at k
      have : axisVec r₃ l + axisVec r₄ l = axisVec r₁ l + axisVec r₂ l := by omega
      simp only [diag, zero_mul, sub_zero]
      exact_mod_cast this
    rw [hsame _ _ _ _ _ hc hC, hsame _ _ _ _ _ hc' hC']
    obtain ⟨h₁, h₂⟩ := overlap_of_onCorner heP heQ
    have hscale : ∀ x y, det3 (S.endVec (Sum.inr s)) x y =
        (if s then 1 else -1) * det3 S.f x y := fun x y => by
      cases s
      · simp [HalfSpaceLattice.endVec, det3]
        ring
      · simp [HalfSpaceLattice.endVec, det3]
    have hs0 : (if s then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have n₁ := det3_segment_ne_zero (S := S) huw
    have n₂ := det3_segment_ne_zero (S := S) huw'
    refine edgeFirst_neg ?_ ?_ fun hside => ?_
    · rw [hscale]; exact mul_ne_zero hs0 n₁
    · rw [hscale]; exact mul_ne_zero hs0 n₂
    · rw [hscale] at hside ⊢
      rw [hscale] at hside
      refine mul_ne_zero hs0 (det3_segment_diag_ne_zero huw huw' hneD ?_ h₁ h₂)
      cases s
      · simp only [if_false, Bool.false_eq_true, neg_one_mul, neg_pos] at hside
        constructor <;> intro k
        · exact (lt_or_gt_of_ne n₂).resolve_left fun k' => absurd (hside.2 k') k.asymm
        · exact (lt_or_gt_of_ne n₁).resolve_left fun k' => absurd (hside.1 k') k.asymm
      · simpa using hside

end FurtherTheory.WalkerWang
