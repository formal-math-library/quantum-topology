import Canon.Jacobi.VogelElements
import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.Jacobi.TriangleSquare
import Canon.Lemmas.Jacobi.VogelRing

/-!
# The triangle and the ladders of Vogel

Permuting the half-edges at every trivalent vertex of a diagram multiplies its class by the
product of the signs of the permutations. With this, the first ladders are compared with the
triangle: the ladder with one rung is twice the triangle, by one IHX relation, and the ladder
with two rungs is the triangle with a triangle in place of a vertex. Every ladder changes sign
when its first two legs are exchanged, by the reflection of the plane in the vertical axis, and
the weight system of the alternating tensor takes the value `-4` on the ladder with three rungs.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

section slots

variable {V L : Type*}

/-- The permutation of the half-edges that permutes the three slots of every vertex `v` by
`σ v`. -/
def slotsPerm (L : Type*) (σ : V → Perm (Fin 3)) : Perm (HalfEdge V L) :=
  Equiv.sumCongr (Equiv.prodShear (Equiv.refl V) σ) (Equiv.refl L)

/-- The permutation `slotsPerm L σ` sends the slot `i` of a vertex `v` to its slot `σ v i`. -/
@[simp]
theorem slotsPerm_inl (σ : V → Perm (Fin 3)) (v : V) (i : Fin 3) :
    slotsPerm L σ (Sum.inl (v, i)) = Sum.inl (v, σ v i) := rfl

/-- The permutation `slotsPerm L σ` fixes the half-edge of every leg. -/
@[simp]
theorem slotsPerm_inr (σ : V → Perm (Fin 3)) (l : L) :
    slotsPerm L σ (Sum.inr l) = Sum.inr l := rfl

variable [DecidableEq V] [DecidableEq L] [Fintype V] {R : Type*} [CommRing R]

/-- Permuting the slots of the vertices of a set `S` multiplies the class by the product of the
signs of the permutations. -/
theorem cls_conj_slotsPerm_finset (σ : V → Perm (Fin 3)) (S : Finset V) (D : Diagram V L) :
    (D.conj (slotsPerm L fun v => if v ∈ S then σ v else 1)).cls R =
      ((∏ v ∈ S, Perm.sign (σ v) : ℤˣ) : ℤ) • D.cls R := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have h : slotsPerm L (fun v : V => if v ∈ (∅ : Finset V) then σ v else 1) = 1 := by
      ext x
      rcases x with ⟨w, i⟩ | l <;> simp
    rw [h, conj_one, Finset.prod_empty, Units.val_one, one_smul]
  | insert a S ha ih =>
    have h : slotsPerm L (fun v : V => if v ∈ insert a S then σ v else 1) =
        slotPerm L a (σ a) * slotsPerm L (fun v : V => if v ∈ S then σ v else 1) := by
      ext x
      rcases x with ⟨w, i⟩ | l
      · by_cases hw : w = a
        · subst hw
          simp [ha]
        · simp [hw, slotPerm_inl_of_ne hw]
      · simp
    rw [h, conj_mul, cls_conj_slotPerm, ih, Finset.prod_insert ha, smul_smul, Units.val_mul]

/-- Permuting the slots of every vertex multiplies the class by the product of the signs of the
permutations. -/
theorem cls_conj_slotsPerm (σ : V → Perm (Fin 3)) (D : Diagram V L) :
    (D.conj (slotsPerm L σ)).cls R = ((∏ v, Perm.sign (σ v) : ℤˣ) : ℤ) • D.cls R := by
  have h := cls_conj_slotsPerm_finset (R := R) σ Finset.univ D
  simpa using h

/-- Permuting the slots of every vertex, with signs of product `1`, does not change the
class. -/
theorem cls_conj_slotsPerm_of_sign {σ : V → Perm (Fin 3)} (h : ∏ v, Perm.sign (σ v) = 1)
    (D : Diagram V L) : (D.conj (slotsPerm L σ)).cls R = D.cls R := by
  rw [cls_conj_slotsPerm, h, Units.val_one, one_smul]

/-- Permuting the slots of every vertex, with signs of product `-1`, changes the sign of the
class. -/
theorem cls_conj_slotsPerm_of_sign_neg {σ : V → Perm (Fin 3)} (h : ∏ v, Perm.sign (σ v) = -1)
    (D : Diagram V L) : (D.conj (slotsPerm L σ)).cls R = -D.cls R := by
  rw [cls_conj_slotsPerm, h, Units.val_neg, Units.val_one, neg_smul, one_smul]

end slots

/-- The triangle of Vogel's element `t` is the triangle `Jacobi.Diagram.triangle`. -/
theorem vogelTriangle_eq_triangle : vogelTriangle = triangle := rfl

/-- The vertices of the ladder with one rung, numbered: the upper vertex, the lower vertex and
the top vertex. -/
def ladderOneEquiv : LadderVertex 1 ≃ Fin 3 where
  toFun
    | .apex => 2
    | .upper _ => 0
    | .lower _ => 1
  invFun := ![.upper 0, .lower 0, .apex]
  left_inv := by decide
  right_inv := by decide

/-- The vertices of the ladder with one rung, numbered: the lower vertex, the upper vertex and
the top vertex. -/
def ladderOneEquiv' : LadderVertex 1 ≃ Fin 3 where
  toFun
    | .apex => 2
    | .upper _ => 1
    | .lower _ => 0
  invFun := ![.lower 0, .upper 0, .apex]
  left_inv := by decide
  right_inv := by decide

/-- The class of the ladder with one rung is twice the class of the triangle: the IHX relation at
the rung gives two graphs, each of them the triangle with the half-edges permuted at its
vertices by permutations whose signs have product `1`. -/
theorem cls_vogelLadder_one : (vogelLadder 1).cls ℚ = 2 • vogelTriangle.cls ℚ := by
  have h1 : ((vogelLadder 1).conj (swap (Sum.inl (.upper 0, 2)) (Sum.inl (.lower 0, 1)))).relabel
      ladderOneEquiv = vogelTriangle.conj (slotsPerm (Fin 3)
        ![swap 1 2 * swap 0 1, swap 0 2, swap 1 2]) := by
    have key : ∀ x : HalfEdge (Fin 3) (Fin 3),
        (((vogelLadder 1).conj (swap (Sum.inl (.upper 0, 2)) (Sum.inl (.lower 0, 1)))).relabel
          ladderOneEquiv).pair x = (vogelTriangle.conj (slotsPerm (Fin 3)
            ![swap 1 2 * swap 0 1, swap 0 2, swap 1 2])).pair x := by
      decide
    exact Diagram.ext key
  have h2 : ((vogelLadder 1).conj (swap (Sum.inl (.upper 0, 2)) (Sum.inl (.lower 0, 2)))).relabel
      ladderOneEquiv' = vogelTriangle.conj (slotsPerm (Fin 3) ![swap 0 1, swap 0 2, 1]) := by
    have key : ∀ x : HalfEdge (Fin 3) (Fin 3),
        (((vogelLadder 1).conj (swap (Sum.inl (.upper 0, 2)) (Sum.inl (.lower 0, 2)))).relabel
          ladderOneEquiv').pair x = (vogelTriangle.conj (slotsPerm (Fin 3)
            ![swap 0 1, swap 0 2, 1])).pair x := by
      decide
    exact Diagram.ext key
  rw [cls_ihx (vogelLadder 1) (v := .upper 0) (w := .lower 0) (by decide) (by decide),
    ← cls_relabel _ ladderOneEquiv, h1, cls_conj_slotsPerm_of_sign (by decide),
    ← cls_relabel _ ladderOneEquiv', h2, cls_conj_slotsPerm_of_sign (by decide), two_smul]

/-- The square of the triangle in the ring `Λ` is the class of the triangle with a triangle in
place of its first vertex. -/
theorem val_triangle_mul_triangle :
    Lambda.val ((⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) *
      ⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩) = triangleSquare.cls ℚ := by
  have h : Lambda.val (⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) = triangle.cls ℚ :=
    rfl
  rw [Lambda.val_mul, h, Lambda.act_cls _ triangle triangle_connected 0, h, insertAt_cls,
    insertCls_of_legsOnVertices _ _ triangle_legsOnVertices, ← triangle_replaceVertex_triangle,
    cls_relabel]

/-- The class of the triangle with a triangle in place of a vertex is an element of `Λ`. -/
theorem cls_triangleSquare_mem_lambda : triangleSquare.cls ℚ ∈ Lambda := by
  rw [← val_triangle_mul_triangle]
  exact ((⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ : Lambda) *
    ⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩).2

/-- The vertices of the ladder with two rungs, numbered: the top vertex, the two upper vertices
and the two lower vertices. -/
def ladderTwoEquiv : LadderVertex 2 ≃ Fin 5 where
  toFun
    | .apex => 0
    | .upper i => ![1, 2] i
    | .lower i => ![3, 4] i
  invFun := ![.apex, .upper 0, .upper 1, .lower 0, .lower 1]
  left_inv := by decide
  right_inv := by decide

/-- The class of the ladder with two rungs is the class of the triangle with a triangle in place
of a vertex, the square of the triangle in `Λ`: the two graphs differ by a cyclic permutation of
the legs and by cyclic permutations of the half-edges at two vertices. -/
theorem cls_vogelLadder_two : (vogelLadder 2).cls ℚ = triangleSquare.cls ℚ := by
  have h : (vogelLadder 2).relabel ladderTwoEquiv =
      (triangleSquare.relabelLegs (swap 0 1 * swap 0 2)).conj (slotsPerm (Fin 3)
        ![1, 1, 1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]) := by
    have key : ∀ x : HalfEdge (Fin 5) (Fin 3),
        ((vogelLadder 2).relabel ladderTwoEquiv).pair x =
          ((triangleSquare.relabelLegs (swap 0 1 * swap 0 2)).conj (slotsPerm (Fin 3)
            ![1, 1, 1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1])).pair x := by
      decide
    exact Diagram.ext key
  have hs : Perm.sign (swap (0 : Fin 3) 1 * swap 0 2) = 1 := by decide
  rw [← cls_relabel _ ladderTwoEquiv, h, cls_conj_slotsPerm_of_sign (by decide), cls_relabelLegs,
    cls_triangleSquare_mem_lambda.2, hs, one_smul]

/-- A ladder with `k` rungs has `2 * k + 1` trivalent vertices. -/
theorem card_ladderVertex (k : ℕ) : Fintype.card (LadderVertex k) = 2 * k + 1 := by
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The reflection of the ladder in the vertical axis, on its vertices: the top vertex stays and
the upper and the lower vertices are read from right to left. -/
def ladderReflect (k : ℕ) : LadderVertex k ≃ LadderVertex k where
  toFun
    | .apex => .apex
    | .upper i => .upper i.rev
    | .lower i => .lower i.rev
  invFun
    | .apex => .apex
    | .upper i => .upper i.rev
    | .lower i => .lower i.rev
  left_inv := by rintro (_ | i | i) <;> simp
  right_inv := by rintro (_ | i | i) <;> simp

/-- The reflection of the ladder in the vertical axis, on its half-edges: the vertices are
reflected, the second and the third half-edge of every vertex are exchanged, and so are the legs
`0` and `1`. -/
def ladderReflectFun (k : ℕ) :
    HalfEdge (LadderVertex k) (Fin 3) → HalfEdge (LadderVertex k) (Fin 3)
  | Sum.inl (.apex, 0) => Sum.inl (.apex, 0)
  | Sum.inl (.apex, 1) => Sum.inl (.apex, 2)
  | Sum.inl (.apex, 2) => Sum.inl (.apex, 1)
  | Sum.inl (.upper i, 0) => Sum.inl (.upper i.rev, 0)
  | Sum.inl (.upper i, 1) => Sum.inl (.upper i.rev, 2)
  | Sum.inl (.upper i, 2) => Sum.inl (.upper i.rev, 1)
  | Sum.inl (.lower i, 0) => Sum.inl (.lower i.rev, 0)
  | Sum.inl (.lower i, 1) => Sum.inl (.lower i.rev, 2)
  | Sum.inl (.lower i, 2) => Sum.inl (.lower i.rev, 1)
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inr 2

/-- The reflection in the vertical axis carries the pairing of the ladder to itself. -/
theorem vogelLadderFun_reflect (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    vogelLadderFun k (ladderReflectFun k x) = ladderReflectFun k (vogelLadderFun k x) := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> grind [vogelLadderFun, ladderReflectFun]
  · fin_cases s <;> grind [vogelLadderFun, ladderReflectFun]
  · fin_cases s <;> grind [vogelLadderFun, ladderReflectFun]
  · fin_cases l <;> grind [vogelLadderFun, ladderReflectFun]

/-- The ladder with its first two legs exchanged is, after the reflection of its vertices, the
ladder with the second and the third half-edge exchanged at every vertex. -/
theorem vogelLadder_relabelLegs_swap (k : ℕ) :
    ((vogelLadder k).relabelLegs (swap 0 1)).relabel (ladderReflect k) =
      (vogelLadder k).conj (slotsPerm (Fin 3) fun _ => swap 1 2) := by
  have ha : ∀ y : HalfEdge (LadderVertex k) (Fin 3),
      (legEquiv (LadderVertex k) (swap (0 : Fin 3) 1)).symm
        ((vertexEquiv (Fin 3) (ladderReflect k)).symm
          (slotsPerm (Fin 3) (fun _ => swap 1 2) y)) = ladderReflectFun k y := by
    rintro (⟨v, s⟩ | l)
    · rcases v with _ | i | i <;> fin_cases s <;> rfl
    · fin_cases l <;> rfl
  have hb : ∀ z : HalfEdge (LadderVertex k) (Fin 3),
      vertexEquiv (Fin 3) (ladderReflect k)
        (legEquiv (LadderVertex k) (swap (0 : Fin 3) 1) (ladderReflectFun k z)) =
          slotsPerm (Fin 3) (fun _ => swap 1 2) z := by
    intro z
    rw [← ha z, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Diagram.ext fun x => ?_
  obtain ⟨y, rfl⟩ :=
    (slotsPerm (Fin 3) fun _ : LadderVertex k => swap (1 : Fin 3) 2).surjective x
  rw [relabel, relabelLegs, map_pair, map_pair, map_pair, Equiv.symm_apply_apply, ha]
  change vertexEquiv _ _ (legEquiv _ _ (vogelLadderFun k (ladderReflectFun k y))) =
    slotsPerm _ _ (vogelLadderFun k y)
  rw [vogelLadderFun_reflect, hb]

/-- Exchanging the first two legs changes the sign of the class of every ladder: the reflection
in the vertical axis reverses the cyclic order at each of the `2 * k + 1` vertices. -/
theorem relabelLegs_swap_cls_vogelLadder (k : ℕ) :
    Space.relabelLegs ℚ (swap 0 1) ((vogelLadder k).cls ℚ) = -(vogelLadder k).cls ℚ := by
  have hs : ∏ _v : LadderVertex k, Perm.sign (swap (1 : Fin 3) 2) = -1 := by
    rw [Finset.prod_const, Finset.card_univ, card_ladderVertex, Perm.sign_swap (by decide),
      pow_succ, pow_mul]
    simp
  rw [← cls_relabelLegs, ← cls_relabel _ (ladderReflect k), vogelLadder_relabelLegs_swap,
    cls_conj_slotsPerm_of_sign_neg hs]

/-- The edges of the ladder with three rungs, as a colouring of its half-edges: the three rungs,
the four edges of the cycle and the two edges of the path are numbered, and every leg is its own
edge. -/
def ladderThreeEdge : HalfEdge (LadderVertex 3) (Fin 3) → (Fin 3 ⊕ Fin 4 ⊕ Fin 2) ⊕ Fin 3
  | Sum.inl (.apex, i) =>
    ![Sum.inr 2, Sum.inl (Sum.inr (Sum.inl 0)), Sum.inl (Sum.inr (Sum.inl 3))] i
  | Sum.inl (.upper j, i) =>
    ![![Sum.inl (Sum.inl 0), Sum.inl (Sum.inr (Sum.inl 1)), Sum.inl (Sum.inr (Sum.inl 0))],
      ![Sum.inl (Sum.inl 1), Sum.inl (Sum.inr (Sum.inl 2)), Sum.inl (Sum.inr (Sum.inl 1))],
      ![Sum.inl (Sum.inl 2), Sum.inl (Sum.inr (Sum.inl 3)), Sum.inl (Sum.inr (Sum.inl 2))]] j i
  | Sum.inl (.lower j, i) =>
    ![![Sum.inl (Sum.inl 0), Sum.inr 0, Sum.inl (Sum.inr (Sum.inr 0))],
      ![Sum.inl (Sum.inl 1), Sum.inl (Sum.inr (Sum.inr 0)), Sum.inl (Sum.inr (Sum.inr 1))],
      ![Sum.inl (Sum.inl 2), Sum.inl (Sum.inr (Sum.inr 1)), Sum.inr 1]] j i
  | Sum.inr l => Sum.inr l

/-- The contribution of the cycle of the ladder with three rungs to its state sum, for the
colours `r` of the rungs: the sum over the colours of the four edges of the cycle of the product
of the alternating tensor at the top vertex and at the three upper vertices. -/
def ladderThreeCycleSum (r : Fin 3 → Fin 3) : ℤ :=
  ∑ c : Fin 4 → Fin 3, epsilonInt 2 (c 0) (c 3) * (epsilonInt (r 0) (c 1) (c 0) *
    (epsilonInt (r 1) (c 2) (c 1) * epsilonInt (r 2) (c 3) (c 2)))

/-- The contribution of the path of the ladder with three rungs to its state sum, for the colours
`r` of the rungs: the sum over the colours of the two edges of the path of the product of the
alternating tensor at the three lower vertices. -/
def ladderThreePathSum (r : Fin 3 → Fin 3) : ℤ :=
  ∑ p : Fin 2 → Fin 3, epsilonInt (r 0) 0 (p 0) * (epsilonInt (r 1) (p 0) (p 1) *
    epsilonInt (r 2) (p 1) 1)

/-- The state sum of the alternating tensor on the ladder with three rungs, as a sum over the
colours of the rungs of the product of the contributions of the cycle and of the path. -/
theorem stateSum_epsilonInt_vogelLadder_three_eq :
    (vogelLadder 3).stateSum epsilonInt (fun l : Fin 3 => l) =
      ∑ r : Fin 3 → Fin 3, ladderThreeCycleSum r * ladderThreePathSum r := by
  rw [stateSum_eq_sum_internal epsilonInt (vogelLadder 3) _ ladderThreeEdge (by decide)
    (by decide) (by decide),
    ← (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 4 ⊕ Fin 2) (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 2) (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type, ladderThreeCycleSum, ladderThreePathSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => ?_
  simp [vertexProd, Fintype.prod_option, Fintype.prod_sum_type, Fin.prod_univ_three,
    ladderThreeEdge, mul_assoc]

/-- The state sum of the alternating tensor on the ladder with three rungs whose legs carry the
colours `0`, `1`, `2` in their order. -/
theorem stateSum_epsilonInt_vogelLadder_three :
    (vogelLadder 3).stateSum epsilonInt (fun l : Fin 3 => l) = -4 := by
  rw [stateSum_epsilonInt_vogelLadder_three_eq]
  simp only [ladderThreeCycleSum, ladderThreePathSum, sum_fin_succ_fun, sum_fin_zero_fun]
  change ∑ r, ∑ s, ∑ t, (∑ a, ∑ b, ∑ c, ∑ d, epsilonInt 2 a d * (epsilonInt r b a *
    (epsilonInt s c b * epsilonInt t d c))) * (∑ p, ∑ q, epsilonInt r 0 p * (epsilonInt s p q *
      epsilonInt t q 1)) = -4
  decide

end Diagram

end Jacobi
