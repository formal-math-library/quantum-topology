import Canon.Jacobi.Union
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.Kirchhoff
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Grafting a fork at a leg of a uni-trivalent graph

Replacing a leg `x` of a graph by a trivalent vertex that carries `x` and one new leg is the
operation that appears on the right of the relations of Le, Murakami and Ohtsuki between the
elements `T_m` and `T_{m-1}` ("`T_{m-1}` with one extra trivalent vertex").

## Main definitions

* `Jacobi.Diagram.lollipop`: one trivalent vertex with a loop and one leg.
* `Jacobi.Diagram.graft D x`: the graph `D` with a fork grafted at the leg `x`.
* `Jacobi.Space.graft R x`: the induced linear map on the spaces of diagrams.
* `LMO.graftEquiv p`: the names of the legs after grafting, the new leg being the point `p`.

## Main results

* `Jacobi.Space.graft_relabelLegs`: grafting commutes with renaming the legs.
* `Jacobi.Space.relabelLegs_swap_graft`: exchanging the two prongs of the fork changes the sign.
* `Jacobi.Space.graft_graft_comm`: grafting at two different legs can be done in either order.
* `Jacobi.Space.graft_graft_sub`: grafting twice at one leg, minus the same with the two new legs
  exchanged, is a fork grafted at the first new leg (an instance of IHX).
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- The pairing of the lollipop. -/
def lollipopFun : HalfEdge Unit Unit → HalfEdge Unit Unit
  | Sum.inl ((), 0) => Sum.inl ((), 2)
  | Sum.inl ((), 1) => Sum.inr ()
  | Sum.inl ((), 2) => Sum.inl ((), 0)
  | Sum.inr () => Sum.inl ((), 1)

theorem lollipopFun_involutive : Function.Involutive lollipopFun := by
  rintro (⟨⟨⟩, i⟩ | ⟨⟩)
  · fin_cases i <;> rfl
  · rfl

/-- The lollipop: one trivalent vertex whose half-edges `0` and `2` are joined by a loop and whose
half-edge `1` is joined to the single leg. -/
def lollipop : Diagram Unit Unit where
  pair := lollipopFun_involutive.toPerm
  pair_pair := lollipopFun_involutive
  pair_ne := by
    rintro (⟨⟨⟩, i⟩ | ⟨⟩)
    · fin_cases i <;> simp [Function.Involutive.toPerm, lollipopFun]
    · simp [Function.Involutive.toPerm, lollipopFun]

variable [DecidableEq V] [DecidableEq L]

/-- The graph obtained from `D` by grafting a fork at the leg `x`: a new trivalent vertex is put
on the edge that ends at `x`, and a new leg is joined to it. The half-edges of the new vertex
are, in their cyclic order: `0` towards the rest of the graph, `1` the new leg, `2` the leg `x`.
The old vertices and legs are the left summands, the new vertex and the new leg the right
ones. -/
def graft (D : Diagram V L) (x : L) : Diagram (V ⊕ Unit) (L ⊕ Unit) :=
  (D.sum lollipop).conj (Equiv.swap (Sum.inr (Sum.inl x)) (Sum.inl (Sum.inr (), 0)))

/-- In the grafted graph the leg `x` is joined to the half-edge `2` of the new vertex. -/
theorem graft_pair_leg (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr (), 2) := by
  have h : (D.sum lollipop).pair (sumEquiv V Unit L Unit (Sum.inr (Sum.inl ((), 0)))) =
      sumEquiv V Unit L Unit (Sum.inr (Sum.inl ((), 2))) := sum_pair_inr D lollipop _
  simp only [sumEquiv_inr_inl] at h
  have h2 : Equiv.swap (Sum.inr (Sum.inl x) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2)) = Sum.inl (Sum.inr (), 2) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp [graft, conj, h, h2]

/-- In the grafted graph the new leg is joined to the half-edge `1` of the new vertex. -/
theorem graft_pair_new (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inr (Sum.inr ())) = Sum.inl (Sum.inr (), 1) := by
  have h : (D.sum lollipop).pair (sumEquiv V Unit L Unit (Sum.inr (Sum.inr ()))) =
      sumEquiv V Unit L Unit (Sum.inr (Sum.inl ((), 1))) := sum_pair_inr D lollipop _
  simp only [sumEquiv_inr_inr, sumEquiv_inr_inl] at h
  have h1 : Equiv.swap (Sum.inr (Sum.inl x) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 0)) (Sum.inr (Sum.inr ())) = Sum.inr (Sum.inr ()) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have h2 : Equiv.swap (Sum.inr (Sum.inl x) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 1)) = Sum.inl (Sum.inr (), 1) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp [graft, conj, h, h1, h2]

/-- In the grafted graph the half-edge `0` of the new vertex is joined to the half-edge that was
joined to the leg `x`. -/
theorem graft_pair_base (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inl (Sum.inr (), 0)) =
      sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inr x))) := by
  have h : (D.sum lollipop).pair (sumEquiv V Unit L Unit (Sum.inl (Sum.inr x))) =
      sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inr x))) := sum_pair_inl D lollipop _
  simp only [sumEquiv_inl_inr] at h
  have hne : D.pair (Sum.inr x) ≠ Sum.inr x := D.pair_ne _
  have h1 : sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inr x))) ≠ Sum.inr (Sum.inl x) := by
    rw [← sumEquiv_inl_inr (V := V) (W := Unit) (M := Unit) x]
    exact fun h' => hne (Sum.inl_injective ((sumEquiv V Unit L Unit).injective h'))
  have h2 : sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inr x))) ≠ Sum.inl (Sum.inr (), 0) := by
    rw [← sumEquiv_inr_inl (V := V) (L := L) (M := Unit) () 0]
    exact fun h' => by simpa using (sumEquiv V Unit L Unit).injective h'
  simp [graft, conj, h, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Away from the leg `x` and the half-edge joined to it, the grafted graph is paired as `D`. -/
theorem graft_pair_of_ne (D : Diagram V L) (x : L) {y : HalfEdge V L} (hy : y ≠ Sum.inr x)
    (hy' : D.pair y ≠ Sum.inr x) :
    (D.graft x).pair (sumEquiv V Unit L Unit (Sum.inl y)) =
      sumEquiv V Unit L Unit (Sum.inl (D.pair y)) := by
  have key : ∀ z : HalfEdge V L, z ≠ Sum.inr x →
      Equiv.swap (Sum.inr (Sum.inl x) : HalfEdge (V ⊕ Unit) (L ⊕ Unit)) (Sum.inl (Sum.inr (), 0))
        (sumEquiv V Unit L Unit (Sum.inl z)) = sumEquiv V Unit L Unit (Sum.inl z) := by
    intro z hz
    apply Equiv.swap_apply_of_ne_of_ne
    · rw [← sumEquiv_inl_inr (V := V) (W := Unit) (M := Unit) x]
      exact fun h' => hz (Sum.inl_injective ((sumEquiv V Unit L Unit).injective h'))
    · rw [← sumEquiv_inr_inl (V := V) (L := L) (M := Unit) () 0]
      exact fun h' => by simpa using (sumEquiv V Unit L Unit).injective h'
  rw [graft, conj, map_pair, Equiv.symm_swap, key y hy, sum_pair_inl, key _ hy']

omit [DecidableEq V] [DecidableEq L] in
/-- Exchanges of partners along two commuting permutations can be done in either order. -/
theorem conj_conj_comm (D : Diagram V L) {g h : Equiv.Perm (HalfEdge V L)} (hgh : Commute g h) :
    (D.conj g).conj h = (D.conj h).conj g := by
  rw [← conj_mul, ← conj_mul, hgh.eq]

/-- Grafting commutes with renaming the old vertices. -/
theorem graft_relabel {W : Type*} [DecidableEq W] (D : Diagram V L) (x : L) (f : V ≃ W) :
    (D.relabel f).graft x = (D.graft x).relabel (Equiv.sumCongr f (Equiv.refl Unit)) := by
  rw [graft, graft, sum_relabel_left, relabel_conj_swap]
  rfl

/-- Grafting commutes with an exchange of the partners of two half-edges at old vertices. -/
theorem graft_conj_swap (D : Diagram V L) (x : L) (a b : V × Fin 3) :
    (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).graft x =
      (D.graft x).conj (Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2))) := by
  by_cases hab : a = b
  · subst hab
    simp [conj]
  rw [graft, graft, sum_conj_swap_left]
  refine conj_conj_comm _ (Equiv.Perm.Disjoint.commute ?_)
  refine Equiv.Perm.disjoint_swap_swap ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact hab (Sum.inl_injective ((sumEquiv V Unit L Unit).injective.comp Sum.inl_injective h))
  · rw [← sumEquiv_inl_inr (V := V) (W := Unit) (M := Unit) x]
    intro h
    simpa using (sumEquiv V Unit L Unit).injective h
  · rw [← sumEquiv_inr_inl (V := V) (L := L) (M := Unit) () 0]
    intro h
    simpa using (sumEquiv V Unit L Unit).injective h
  · rw [← sumEquiv_inl_inr (V := V) (W := Unit) (M := Unit) x]
    intro h
    simpa using (sumEquiv V Unit L Unit).injective h
  · rw [← sumEquiv_inr_inl (V := V) (L := L) (M := Unit) () 0]
    intro h
    simpa using (sumEquiv V Unit L Unit).injective h
  · simp

section more

variable [DecidableEq M]

/-- Renaming the legs by a transposition exchanges the partners of the two legs. -/
theorem relabelLegs_swap (D : Diagram V L) (l₁ l₂ : L) :
    D.relabelLegs (Equiv.swap l₁ l₂) = D.conj (Equiv.swap (Sum.inr l₁) (Sum.inr l₂)) :=
  congrArg (fun g : Equiv.Perm (HalfEdge V L) => D.map g)
    (Equiv.Perm.sumCongr_refl_swap (α := V × Fin 3) l₁ l₂)

/-- Grafting commutes with renaming the legs. -/
theorem graft_relabelLegs (D : Diagram V L) (x : L) (e : L ≃ M) :
    (D.relabelLegs e).graft (e x) =
      (D.graft x).relabelLegs (Equiv.sumCongr e (Equiv.refl Unit)) := by
  have h := sum_map D lollipop (legEquiv V e) (Equiv.refl _)
  rw [map_refl] at h
  have h2 : sumMapEquiv (legEquiv V e) (Equiv.refl (HalfEdge Unit Unit)) =
      legEquiv (V ⊕ Unit) (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext z
    rcases z with ⟨v | w, i⟩ | l | m <;> rfl
  rw [graft, graft, relabelLegs, h, h2, relabelLegs, map_conj_swap]
  rfl

/-- Exchanging the two prongs of a grafted fork changes the sign of the class. -/
theorem cls_graft_swap {R : Type*} [CommRing R] [Fintype V] (D : Diagram V L) (x : L) :
    ((D.graft x).relabelLegs (Equiv.swap (Sum.inl x) (Sum.inr ()))).cls R =
      - (D.graft x).cls R := by
  rw [relabelLegs_swap, ← conj_swap_pair, graft_pair_leg, graft_pair_new]
  exact cls_swap_slots _ _ (by decide)

/-- The bijection of the half-edges of a graph with two extra vertices and two extra legs that
exchanges the two extra vertices and the two extra legs. -/
def twoEquiv (V L : Type*) [DecidableEq V] [DecidableEq L] :
    Equiv.Perm (HalfEdge ((V ⊕ Unit) ⊕ Unit) ((L ⊕ Unit) ⊕ Unit)) :=
  (legEquiv _ (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))).trans
    (vertexEquiv _ (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ())))

theorem twoEquiv_old (d : HalfEdge V L) :
    twoEquiv V L (sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit
      (Sum.inl (sumEquiv V Unit L Unit (Sum.inl d)))) =
      sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit (Sum.inl (sumEquiv V Unit L Unit (Sum.inl d))) := by
  rcases d with ⟨v, i⟩ | l
  · simp only [sumEquiv_inl_inl, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inl (Sum.inl (Sum.inl v), i)) = _
    rw [vertexEquiv_inl, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  · simp only [sumEquiv_inl_inr, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inr (Equiv.swap _ _ (Sum.inl (Sum.inl l)))) = _
    rw [vertexEquiv_inr, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]

theorem twoEquiv_first (d : HalfEdge Unit Unit) :
    twoEquiv V L (sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit
      (Sum.inl (sumEquiv V Unit L Unit (Sum.inr d)))) =
      sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit (Sum.inr d) := by
  rcases d with ⟨v, i⟩ | l
  · simp only [sumEquiv_inr_inl, sumEquiv_inl_inl, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inl (Sum.inl (Sum.inr v), i)) = _
    rw [vertexEquiv_inl, Equiv.swap_apply_left]
  · simp only [sumEquiv_inr_inr, sumEquiv_inl_inr, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inr (Equiv.swap _ _ (Sum.inl (Sum.inr l)))) = _
    rw [vertexEquiv_inr, Equiv.swap_apply_left]

theorem twoEquiv_second (d : HalfEdge Unit Unit) :
    twoEquiv V L (sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit (Sum.inr d)) =
      sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit
        (Sum.inl (sumEquiv V Unit L Unit (Sum.inr d))) := by
  rcases d with ⟨v, i⟩ | l
  · simp only [sumEquiv_inr_inl, sumEquiv_inl_inl, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inl (Sum.inr v, i)) = _
    rw [vertexEquiv_inl, Equiv.swap_apply_right]
  · simp only [sumEquiv_inr_inr, sumEquiv_inl_inr, twoEquiv, Equiv.trans_apply]
    change vertexEquiv _ _ (Sum.inr (Equiv.swap _ _ (Sum.inr l))) = _
    rw [vertexEquiv_inr, Equiv.swap_apply_right]

/-- The disjoint union with two copies of one graph is symmetric in the two copies. -/
theorem sum_sum_map_twoEquiv (D : Diagram V L) (E : Diagram Unit Unit) :
    ((D.sum E).sum E).map (twoEquiv V L) = (D.sum E).sum E := by
  ext h
  obtain ⟨h, rfl⟩ := (twoEquiv V L).surjective h
  rw [map_pair_apply]
  obtain ⟨h, rfl⟩ := (sumEquiv (V ⊕ Unit) Unit (L ⊕ Unit) Unit).surjective h
  rcases h with h | d
  · obtain ⟨h, rfl⟩ := (sumEquiv V Unit L Unit).surjective h
    rcases h with d | d
    · rw [sum_pair_inl, sum_pair_inl, twoEquiv_old, twoEquiv_old, sum_pair_inl, sum_pair_inl]
    · rw [sum_pair_inl, sum_pair_inr, twoEquiv_first, twoEquiv_first, sum_pair_inr]
  · rw [sum_pair_inr, twoEquiv_second, twoEquiv_second, sum_pair_inl, sum_pair_inr]

/-- Grafting at two different legs can be done in either order. -/
theorem graft_graft_comm (D : Diagram V L) {x y : L} (hxy : x ≠ y) :
    (D.graft x).graft (Sum.inl y) = ((D.graft y).graft (Sum.inl x)).map (twoEquiv V L) := by
  have hx : ∀ z : L, (D.graft z).sum lollipop = ((D.sum lollipop).sum lollipop).conj
      (Equiv.swap (Sum.inr (Sum.inl (Sum.inl z))) (Sum.inl (Sum.inl (Sum.inr ()), 0))) := by
    intro z
    rw [graft, sum_conj_swap_left]
    rfl
  have e1 : ∀ z : L, twoEquiv V L (Sum.inr (Sum.inl (Sum.inl z))) = Sum.inr (Sum.inl (Sum.inl z)) :=
    fun z => twoEquiv_old (Sum.inr z)
  have e2 : twoEquiv V L (Sum.inl (Sum.inl (Sum.inr ()), 0)) = Sum.inl (Sum.inr (), 0) :=
    twoEquiv_first (Sum.inl ((), 0))
  have e3 : twoEquiv V L (Sum.inl (Sum.inr (), 0)) = Sum.inl (Sum.inl (Sum.inr ()), 0) :=
    twoEquiv_second (Sum.inl ((), 0))
  rw [graft, hx x, graft, hx y, map_conj_swap, map_conj_swap, sum_sum_map_twoEquiv, e1, e1, e2, e3]
  refine conj_conj_comm _ (Equiv.Perm.Disjoint.commute ?_)
  refine Equiv.Perm.disjoint_swap_swap ?_
  simp [hxy]

end more

section double

variable (D : Diagram V L) (x : L)

theorem graft_graft_pair_zero :
    ((D.graft x).graft (Sum.inl x)).pair (Sum.inl (Sum.inr (), 0)) =
      Sum.inl (Sum.inl (Sum.inr ()), 2) := by
  rw [graft_pair_base, graft_pair_leg]
  rfl

theorem graft_graft_pair_two :
    ((D.graft x).graft (Sum.inl x)).pair (Sum.inl (Sum.inl (Sum.inr ()), 2)) =
      Sum.inl (Sum.inr (), 0) := by
  rw [← graft_graft_pair_zero, pair_pair]

theorem graft_graft_pair_old :
    ((D.graft x).graft (Sum.inl x)).pair (Sum.inr (Sum.inl (Sum.inr ()))) =
      Sum.inl (Sum.inl (Sum.inr ()), 1) := by
  have h := graft_pair_of_ne (D.graft x) (Sum.inl x) (y := Sum.inr (Sum.inr ())) (by simp)
    (by rw [graft_pair_new]; simp)
  rw [graft_pair_new] at h
  exact h

/-- The two ways of grafting twice at the same place differ by exchanging two half-edges. -/
theorem graft_graft_conj :
    ((D.graft x).graft (Sum.inl x)).conj
        (Equiv.swap (Sum.inl (Sum.inl (Sum.inr ()), 1)) (Sum.inl (Sum.inr (), 2))) =
      ((D.graft x).graft (Sum.inr ())).conj
        (Equiv.swap (Sum.inl (Sum.inl (Sum.inr ()), 1)) (Sum.inl (Sum.inl (Sum.inr ()), 2))) := by
  set F := (D.graft x).sum lollipop with hF
  have hX : F.pair (Sum.inr (Sum.inl (Sum.inl x))) = Sum.inl (Sum.inl (Sum.inr ()), 2) := by
    have := sum_pair_inl (D.graft x) lollipop (Sum.inr (Sum.inl x))
    rw [graft_pair_leg] at this
    exact this
  have hN : F.pair (Sum.inr (Sum.inl (Sum.inr ()))) = Sum.inl (Sum.inl (Sum.inr ()), 1) := by
    have := sum_pair_inl (D.graft x) lollipop (Sum.inr (Sum.inr ()))
    rw [graft_pair_new] at this
    exact this
  have hW : F.pair (Sum.inl (Sum.inr (), 0)) = Sum.inl (Sum.inr (), 2) :=
    sum_pair_inr (D.graft x) lollipop (Sum.inl ((), 0))
  have h1 : (D.graft x).graft (Sum.inl x) =
      F.conj (Equiv.swap (Sum.inl (Sum.inl (Sum.inr ()), 2)) (Sum.inl (Sum.inr (), 2))) := by
    rw [graft, ← hF, ← conj_swap_pair, hX, hW]
  have h2 : (D.graft x).graft (Sum.inr ()) =
      F.conj (Equiv.swap (Sum.inl (Sum.inl (Sum.inr ()), 1)) (Sum.inl (Sum.inr (), 2))) := by
    rw [graft, ← hF, ← conj_swap_pair, hN, hW]
  rw [h1, h2, ← conj_mul, ← conj_mul]
  congr 1
  rw [Equiv.mul_swap_eq_swap_mul]
  congr 1
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.swap_comm]

end double

variable {R : Type*} [CommRing R] [Fintype V]

/-- Grafting twice at the same leg: the difference of the two orders of the new legs is a fork
at the first new leg. -/
theorem cls_graft_graft (D : Diagram V L) (x : L) :
    ((D.graft x).graft (Sum.inl x)).cls R -
        (((D.graft x).graft (Sum.inl x)).relabelLegs
          (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))).cls R =
      - ((D.graft x).graft (Sum.inr ())).cls R := by
  have hihx := cls_ihx_slots (R := R) ((D.graft x).graft (Sum.inl x))
    (v := Sum.inl (Sum.inr ())) (w := Sum.inr ()) (by simp) (i := 2) (j := 0)
    (graft_graft_pair_two D x)
  have e1 : ((2 : Fin 3) + 2) = 1 := by decide
  have e2 : ((0 : Fin 3) + 1) = 1 := by decide
  have e3 : ((0 : Fin 3) + 2) = 2 := by decide
  rw [e1, e2, e3] at hihx
  have hfirst : ((D.graft x).graft (Sum.inl x)).relabelLegs
      (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ())) =
      ((D.graft x).graft (Sum.inl x)).conj
        (Equiv.swap (Sum.inl (Sum.inl (Sum.inr ()), 1)) (Sum.inl (Sum.inr (), 1))) := by
    rw [relabelLegs_swap, ← conj_swap_pair, graft_graft_pair_old, graft_pair_new]
  rw [hfirst, graft_graft_conj, cls_swap_slots _ _ (by decide)] at *
  rw [hihx]
  abel

end Diagram

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L]

/-- Grafting a fork at the leg `x`, as a linear map on the spaces of diagrams: the class of a
graph goes to the class of the graph with a new trivalent vertex on the edge that ends at `x`
and a new leg joined to it. The legs of the result are the old legs and the new one. -/
def Space.graft (x : L) : Space R L →ₗ[R] Space R (L ⊕ Unit) :=
  Space.lift (fun _ D => (D.graft x).cls R)
    (fun n D f => by rw [Diagram.graft_relabel, Diagram.cls_relabel])
    (fun n D v i j hij => by
      rw [Diagram.graft_conj_swap]
      exact Diagram.cls_swap_slots _ _ hij)
    (fun n D v w hvw h => by
      rw [Diagram.graft_conj_swap, Diagram.graft_conj_swap]
      refine Diagram.cls_ihx _ (fun h' => hvw (Sum.inl_injective h')) ?_
      have := Diagram.graft_pair_of_ne D x (y := Sum.inl (v, 0)) (by simp) (by rw [h]; simp)
      rw [h] at this
      exact this)

theorem Space.graft_of (x : L) (n : ℕ) (D : Diagram (Fin n) L) :
    Space.graft R x (Space.of R n D) = (D.graft x).cls R :=
  Space.lift_of _ _ _ _ n D

/-- Grafting a fork at a leg of the class of a graph on any finite set of vertices. -/
theorem Space.graft_cls {V : Type*} [Fintype V] [DecidableEq V] (x : L) (D : Diagram V L) :
    Space.graft R x (D.cls R) = (D.graft x).cls R := by
  rw [Diagram.cls, Space.graft_of, Diagram.graft_relabel, Diagram.cls_relabel]

variable {M : Type*} [DecidableEq M]

/-- Grafting commutes with renaming the legs. -/
theorem Space.graft_relabelLegs (x : L) (e : L ≃ M) (T : Space R L) :
    Space.graft R (e x) (Space.relabelLegs R e T) =
      Space.relabelLegs R (Equiv.sumCongr e (Equiv.refl Unit)) (Space.graft R x T) := by
  have h : (Space.graft R (e x)).comp (Space.relabelLegs R e) =
      (Space.relabelLegs R (Equiv.sumCongr e (Equiv.refl Unit))).comp (Space.graft R x) :=
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.relabelLegs_of, Space.graft_of,
        Space.graft_of, Space.relabelLegs_cls, Diagram.graft_relabelLegs]
  exact LinearMap.congr_fun h T

/-- Exchanging the two prongs of a grafted fork changes the sign. -/
theorem Space.relabelLegs_swap_graft (x : L) (T : Space R L) :
    Space.relabelLegs R (Equiv.swap (Sum.inl x) (Sum.inr ())) (Space.graft R x T) =
      - Space.graft R x T := by
  have h : (Space.relabelLegs R (Equiv.swap (Sum.inl x) (Sum.inr ()))).comp (Space.graft R x) =
      - Space.graft R x :=
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.neg_apply, Space.graft_of, Space.relabelLegs_cls,
        Diagram.cls_graft_swap]
  exact LinearMap.congr_fun h T

/-- Grafting at two different legs can be done in either order: the two new legs are
exchanged. -/
theorem Space.graft_graft_comm {x y : L} (hxy : x ≠ y) (T : Space R L) :
    Space.graft R (Sum.inl y) (Space.graft R x T) =
      Space.relabelLegs R (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))
        (Space.graft R (Sum.inl x) (Space.graft R y T)) := by
  have h : (Space.graft R (Sum.inl y)).comp (Space.graft R x) =
      (Space.relabelLegs R (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))).comp
        ((Space.graft R (Sum.inl x)).comp (Space.graft R y)) :=
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Space.graft_of,
        Space.graft_of, Space.graft_cls, Space.graft_cls, Space.relabelLegs_cls,
        Diagram.graft_graft_comm D hxy, Diagram.twoEquiv, ← Diagram.map_map]
      exact Diagram.cls_relabel _ _
  exact LinearMap.congr_fun h T

/-- Grafting twice at one leg: the difference between the result and the same with the two new
legs exchanged is minus a fork grafted at the first new leg. -/
theorem Space.graft_graft_sub (x : L) (T : Space R L) :
    Space.graft R (Sum.inl x) (Space.graft R x T) -
        Space.relabelLegs R (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))
          (Space.graft R (Sum.inl x) (Space.graft R x T)) =
      - Space.graft R (Sum.inr ()) (Space.graft R x T) := by
  have h : (Space.graft R (Sum.inl x)).comp (Space.graft R x) -
      (Space.relabelLegs R (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))).comp
        ((Space.graft R (Sum.inl x)).comp (Space.graft R x)) =
      - (Space.graft R (Sum.inr ())).comp (Space.graft R x) :=
    Space.hom_ext fun n D => by
      rw [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, Space.graft_of, Space.graft_cls,
        Space.graft_cls, Space.relabelLegs_cls, Diagram.cls_graft_graft]
  exact LinearMap.congr_fun h T

end Jacobi

namespace LMO

/-- The names of the legs of a graph with a grafted leg, when the old legs are the points
`0, …, n - 1`: the new leg is the point `p` of `0, …, n`, and the old legs keep their order. -/
def graftEquiv {n : ℕ} (p : Fin (n + 1)) : Fin n ⊕ Unit ≃ Fin (n + 1) :=
  (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv' p).symm

@[simp]
theorem graftEquiv_inl {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    graftEquiv p (Sum.inl i) = p.succAbove i := by
  simp [graftEquiv]

@[simp]
theorem graftEquiv_inr {n : ℕ} (p : Fin (n + 1)) (u : Unit) :
    graftEquiv p (Sum.inr u) = p := by
  simp [graftEquiv]

end LMO
