/-
The reflection at a vertex with two collapsed edges.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Directions
import Canon.Lemmas.Jacobi.Strands.Collision.Swap

/-!
# The reflection at a vertex with two collapsed edges

At a trivalent vertex `a` whose edges at the slots `j`, `k` are collapsed and whose third edge is
not, the point of `a` is reflected in the midpoint of the other ends of the two edges.  This gives
an exchange for every family of feet moved apart at a constant rate, and it reverses the sign of
the determinant.

## Main definitions

* `Jacobi.Strands.feetRate`: the rate of the equations when the feet move apart.
* `Jacobi.Strands.reflectionExchange`: the exchange.

## Main results

* `Jacobi.Strands.system_add_smul`
* `Jacobi.Strands.det_reflectMap`
* `Jacobi.Strands.reflectionExchange_perm_perm`
* `Jacobi.Strands.reflectionExchange_prod`

This file contains lemmas and auxiliary definitions only.
-/

open Module

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} (p r v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

/-- The rate of the point of a vertex when the feet move apart at the rate `r`. -/
def pointRate (w : Fin t ⊕ Fin s) (i : Fin 3) : ℝ :=
  pointMap r 0 col root w i 0

/-- The difference of the rates of the two ends of an edge. -/
def edgeRate (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) : ℝ :=
  pointRate r col root (Diagram.vertexOf (D.pair h)) i -
    pointRate r col root (Diagram.vertexOf h) i

/-- The rates of the numerators when the feet move apart at the rate `r`. -/
def feetRate (h : HalfEdge (Fin t) (Fin s)) : ℝ :=
  edgeRate r col root D (tailOf D h) (if h ∈ D.edgeTails then 0 else 1)

/-- A trivalent vertex does not move with the feet. -/
theorem pointRate_inl (a : Fin t) (i : Fin 3) : pointRate r col root (Sum.inl a) i = 0 := by
  simp [pointRate, pointMap, coordinate]

/-- The height of a leg does not move with the feet. -/
theorem pointRate_two (w : Fin t ⊕ Fin s) : pointRate r col root w 2 = 0 := by
  rcases w with a | l
  · exact pointRate_inl r col root a 2
  · by_cases hl : l = root <;> simp [pointRate, pointMap, height, coordinate, hl]

/-- The points of moved feet. -/
theorem pointMap_add_smul (c : ℝ) (w : Fin t ⊕ Fin s) (i : Fin 3) (x : Coord t s) :
    pointMap (p + c • r) v col root w i x =
      pointMap p v col root w i x + c * pointRate r col root w i := by
  rcases w with a | l
  · simp [pointMap, pointRate_inl, coordinate]
  · by_cases hl : l = root <;>
      fin_cases i <;> simp [pointMap, pointRate, height, coordinate, hl, add_right_comm]

/-- The differences along edges for moved feet. -/
theorem edgeMap_add_smul (c : ℝ) (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) (x : Coord t s) :
    edgeMap (p + c • r) v col root D h i x =
      edgeMap p v col root D h i x + c * edgeRate r col root D h i := by
  simp only [edgeMap, edgeRate, AffineMap.coe_sub, Pi.sub_apply, pointMap_add_smul]
  ring

/-- The system of moved feet is the moved system. -/
theorem system_add_smul (c : ℝ) :
    system (p + c • r) v col root D = (system p v col root D).shift (feetRate r col root D) 0 c := by
  unfold SlopeSystem.shift system
  congr 1
  · funext h
    ext x
    simp [edgeMap_add_smul, feetRate]
  · funext h
    ext x
    simp [edgeMap_add_smul, edgeRate, pointRate_two]

/-- The difference along an edge read from the other end. -/
theorem edgeMap_pair_eq_neg (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p v col root D (D.pair h) i = -edgeMap p v col root D h i := by
  simp [edgeMap]

/-- The rate along an edge read from the other end. -/
theorem edgeRate_pair (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeRate r col root D (D.pair h) i = -edgeRate r col root D h i := by
  simp [edgeRate]

/-- The sign of a half-edge: one at a tail. -/
def tailSign (h : HalfEdge (Fin t) (Fin s)) : ℝ := if h ∈ D.edgeTails then 1 else -1

/-- The sign of a half-edge squares to one. -/
theorem tailSign_mul_self (h : HalfEdge (Fin t) (Fin s)) : tailSign D h * tailSign D h = 1 := by
  unfold tailSign
  split_ifs <;> norm_num

/-- The difference at the tail is the sign times that at the half-edge. -/
theorem edgeMap_tailOf (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) (x : Coord t s) :
    edgeMap p v col root D (tailOf D h) i x = tailSign D h * edgeMap p v col root D h i x := by
  unfold tailOf tailSign
  split_ifs
  · rw [one_mul]
  · simp [edgeMap_pair_eq_neg]

/-- The rate at the tail is the sign times that at the half-edge. -/
theorem edgeRate_tailOf (h : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeRate r col root D (tailOf D h) i = tailSign D h * edgeRate r col root D h i := by
  unfold tailOf tailSign
  split_ifs
  · rw [one_mul]
  · simp [edgeRate_pair]

/-- The chosen tail is a tail. -/
theorem tailOf_mem_edgeTails (h : HalfEdge (Fin t) (Fin s)) : tailOf D h ∈ D.edgeTails := by
  unfold tailOf
  split_ifs with hh
  · exact hh
  · exact (Invariance.isEdgeDirection_edgeTails D (D.pair h)).2 (by rwa [D.pair_pair])

/-- Both halves of an edge have the same tail. -/
theorem tailOf_pair (h : HalfEdge (Fin t) (Fin s)) : tailOf D (D.pair h) = tailOf D h := by
  obtain ⟨e1, e2⟩ := tailOf_tail D (tailOf_mem_edgeTails D h)
  by_cases hh : h ∈ D.edgeTails
  · rw [(tailOf_tail D hh).2, (tailOf_tail D hh).1]
  · rw [show tailOf D h = D.pair h by simp [tailOf, hh]] at e1 ⊢
    exact e1

variable (a : Fin t) (j k : Fin 3)

/-- The vertex at the other end of the edge at a slot of `a`. -/
def otherEnd (j : Fin 3) : Fin t ⊕ Fin s := Diagram.vertexOf (D.pair (Sum.inl (a, j)))

/-- The point of `a` reflected in the midpoint of the other ends of the edges at `j` and `k`. -/
def reflectMap : Coord t s →ᵃ[ℝ] Coord t s :=
  AffineMap.pi fun h : HalfEdge (Fin t) (Fin s) =>
    Sum.elim (fun q : Fin t × Fin 3 => if q.1 = a then
        pointMap p v col root (otherEnd D a j) q.2 + pointMap p v col root (otherEnd D a k) q.2 -
          coordinate (Sum.inl q)
      else coordinate (Sum.inl q))
      (fun l => coordinate (Sum.inr l)) h

/-- The rate of the reflected point when the feet move apart. -/
def reflectRate : Coord t s :=
  Sum.elim (fun q : Fin t × Fin 3 => if q.1 = a then
      pointRate r col root (otherEnd D a j) q.2 + pointRate r col root (otherEnd D a k) q.2
    else 0) 0

/-- The reflection moves no other vertex. -/
theorem pointMap_reflectMap {w : Fin t ⊕ Fin s} (hw : w ≠ Sum.inl a) (i : Fin 3) (x : Coord t s) :
    pointMap p v col root w i (reflectMap p v col root D a j k x) =
      pointMap p v col root w i x := by
  rcases w with b | l
  · have hb : b ≠ a := fun e => hw (by rw [e])
    simp [pointMap, reflectMap, coordinate, AffineMap.pi_apply, hb]
  · by_cases hl : l = root <;>
      fin_cases i <;> simp [pointMap, height, reflectMap, coordinate, AffineMap.pi_apply, hl]

/-- The rate moves no other vertex. -/
theorem pointVelocity_reflectRate {w : Fin t ⊕ Fin s} (hw : w ≠ Sum.inl a) (i : Fin 3) :
    pointVelocity v col root w i (reflectRate r col root D a j k) = 0 := by
  rcases w with b | l
  · have hb : b ≠ a := fun e => hw (by rw [e])
    simp [pointVelocity, pointMap, reflectRate, coordinate, hb]
  · by_cases hl : l = root <;>
      fin_cases i <;> simp [pointVelocity, pointMap, height, reflectRate, coordinate, hl]

variable {a j k} (hD : D.IsLoopFree)
include hD

/-- The other end of an edge at `a` is not `a`. -/
theorem otherEnd_ne (j : Fin 3) : otherEnd D a j ≠ Sum.inl a := hD (Sum.inl (a, j))

/-- After the reflection the edge at `j` is minus the edge at `k`. -/
theorem edgeMap_reflectMap_left (i : Fin 3) (x : Coord t s) :
    edgeMap p v col root D (Sum.inl (a, j)) i (reflectMap p v col root D a j k x) =
      -edgeMap p v col root D (Sum.inl (a, k)) i x := by
  have e := pointMap_reflectMap p v col root D a j k (otherEnd_ne D hD j) i x
  have h1 : pointMap p v col root (Sum.inl a) i (reflectMap p v col root D a j k x) =
      pointMap p v col root (otherEnd D a j) i x + pointMap p v col root (otherEnd D a k) i x -
        pointMap p v col root (Sum.inl a) i x := by
    simp [pointMap, reflectMap, coordinate, AffineMap.pi_apply]
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply]
  change pointMap p v col root (otherEnd D a j) i _ - pointMap p v col root (Sum.inl a) i _ =
    -(pointMap p v col root (otherEnd D a k) i x - pointMap p v col root (Sum.inl a) i x)
  rw [e, h1]
  ring

/-- After the reflection the edge at `k` is minus the edge at `j`. -/
theorem edgeMap_reflectMap_right (i : Fin 3) (x : Coord t s) :
    edgeMap p v col root D (Sum.inl (a, k)) i (reflectMap p v col root D a j k x) =
      -edgeMap p v col root D (Sum.inl (a, j)) i x := by
  have e : reflectMap p v col root D a j k = reflectMap p v col root D a k j := by
    unfold reflectMap
    congr 1
    funext h
    rcases h with q | l
    · dsimp only [Sum.elim_inl]
      rw [add_comm]
    · rfl
  rw [e, edgeMap_reflectMap_left p v col root D hD]

/-- The rate of the edge at `j` after the reflection. -/
theorem edgeRate_reflect_left (i : Fin 3) :
    (edgeMap p v col root D (Sum.inl (a, j)) i).linear (reflectRate r col root D a j k) +
      edgeRate r col root D (Sum.inl (a, j)) i = -edgeRate r col root D (Sum.inl (a, k)) i := by
  rw [linear_edgeMap,
    pointVelocity_reflectRate r v col root D a j k (w := Diagram.vertexOf (D.pair (Sum.inl (a, j))))
      (otherEnd_ne D hD j)]
  simp only [edgeRate, Diagram.vertexOf, pointRate_inl, sub_zero]
  simp [pointVelocity, pointMap, reflectRate, coordinate, otherEnd, Diagram.vertexOf]

/-- The rate of the edge at `k` after the reflection. -/
theorem edgeRate_reflect_right (i : Fin 3) :
    (edgeMap p v col root D (Sum.inl (a, k)) i).linear (reflectRate r col root D a j k) +
      edgeRate r col root D (Sum.inl (a, k)) i = -edgeRate r col root D (Sum.inl (a, j)) i := by
  have e : reflectRate r col root D a j k = reflectRate r col root D a k j := by
    funext h
    rcases h with q | l
    · simp only [reflectRate, Sum.elim_inl, add_comm]
    · rfl
  rw [e, edgeRate_reflect_left p r v col root D hD]

omit hD
/-- The reflection reverses the orientation. -/
theorem det_reflectMap (hD : D.IsLoopFree) :
    LinearMap.det (reflectMap p v col root D a j k).linear = -1 := by
  classical
  set A : Finset (HalfEdge (Fin t) (Fin s)) := Finset.univ.image fun i : Fin 3 => Sum.inl (a, i)
    with hAdef
  set M := LinearMap.toMatrix' (reflectMap p v col root D a j k).linear with hM
  have hMa : ∀ h g, M h g = (reflectMap p v col root D a j k).linear (Pi.single g 1) h := fun h g =>
    LinearMap.toMatrix'_apply _ _ _
  have hout : ∀ h ∉ A, ∀ x, (reflectMap p v col root D a j k).linear x h = x h := by
    intro h hh x
    rcases h with ⟨b, i⟩ | l
    · have hb : b ≠ a := fun e => hh (e ▸ by simp [hAdef])
      simp [reflectMap, coordinate, hb]
    · simp [reflectMap, coordinate]
  have hinA : ∀ i i', (reflectMap p v col root D a j k).linear
      (Pi.single (Sum.inl (a, i')) 1) (Sum.inl (a, i)) =
        if i = i' then (-1 : ℝ) else 0 := by
    intro i i'
    have hz : ∀ w, w ≠ (Sum.inl a : Fin t ⊕ Fin s) →
        (pointMap p v col root w i).linear (Pi.single (Sum.inl (a, i')) (1 : ℝ)) = 0 := by
      intro w hw
      rw [linear_pointMap]
      simp [velocityVector, hw]
    simp [reflectMap, hz _ (otherEnd_ne D hD j), hz _ (otherEnd_ne D hD k), coordinate,
      Pi.single_apply]
    split_ifs <;> simp
  rw [← LinearMap.det_toMatrix', ← hM, Matrix.twoBlockTriangular_det M (· ∈ A)]
  · have e1 : M.toSquareBlockProp (· ∈ A) = -1 := by
      ext ⟨h, hh⟩ ⟨g, hg⟩
      simp only [hAdef, Finset.mem_image, Finset.mem_univ, true_and] at hh hg
      obtain ⟨i, rfl⟩ := hh
      obtain ⟨i', rfl⟩ := hg
      simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, hMa, hinA, Matrix.neg_apply,
        Matrix.one_apply]
      simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      split_ifs <;> simp
    have e2 : M.toSquareBlockProp (fun h => h ∉ A) = 1 := by
      ext ⟨h, hh⟩ ⟨g, hg⟩
      simp [Matrix.toSquareBlockProp_def, hMa, hout h hh, Matrix.one_apply, Pi.single_apply]
    have hcard : A.card = 3 := by
      rw [hAdef, Finset.card_image_of_injective _
        (fun i i' e => (Prod.mk.inj (Sum.inl_injective e)).2), Finset.card_univ, Fintype.card_fin]
    have key : ∀ F : Fintype {h // h ∈ A},
        @Matrix.det {h // h ∈ A} _ F ℝ _ (-1) = -1 := by
      intro _
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_of_subtype A fun _ => Iff.rfl, hcard]
      norm_num
    rw [e1, e2, Matrix.det_one, mul_one]
    exact key _
  · intro h hh g hg
    rw [hMa, hout h hh, Pi.single_eq_of_ne]
    rintro rfl
    exact hh hg

variable {Z : Finset (HalfEdge (Fin t) (Fin s))}

/-- The data of a vertex with exactly two collapsed edges. -/
structure TwoCollapsed (D : Diagram (Fin t) (Fin s)) (Z : Finset (HalfEdge (Fin t) (Fin s)))
    (a : Fin t) (j k : Fin 3) : Prop where
  loopFree : D.IsLoopFree
  closed : ∀ h ∈ Z, D.pair h ∈ Z
  ne : j ≠ k
  mem_left : Sum.inl (a, j) ∈ Z
  mem_right : Sum.inl (a, k) ∈ Z
  not_mem : ∀ i, i ≠ j → i ≠ k → Sum.inl (a, i) ∉ Z

/-- The exchange of the two edges at `j` and `k`, tail with tail and head with head. -/
def reflectPerm (D : Diagram (Fin t) (Fin s)) (a : Fin t) (j k : Fin 3) :
    Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
  Equiv.swap (tailOf D (Sum.inl (a, j))) (tailOf D (Sum.inl (a, k))) *
    Equiv.swap (D.pair (tailOf D (Sum.inl (a, j)))) (D.pair (tailOf D (Sum.inl (a, k))))

variable {p r v col root D}

/-- Half-edges with one tail are the tail and its partner. -/
theorem eq_or_eq_pair_tailOf (h : HalfEdge (Fin t) (Fin s)) :
    h = tailOf D h ∨ h = D.pair (tailOf D h) := by
  unfold tailOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (D.pair_pair h).symm

/-- The tail of a half-edge of `Z` is the tail of another only if they are one edge. -/
theorem tailOf_eq_iff (h g : HalfEdge (Fin t) (Fin s)) :
    tailOf D h = tailOf D g ↔ h = g ∨ h = D.pair g := by
  constructor
  · intro e
    rcases eq_or_eq_pair_tailOf (D := D) h with h1 | h1 <;>
      rcases eq_or_eq_pair_tailOf (D := D) g with h2 | h2 <;> rw [← e] at h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (by rw [h2, D.pair_pair, ← h1])
    · exact Or.inr (by rw [h2, ← h1])
    · exact Or.inl (h1.trans h2.symm)
  · rintro (rfl | rfl)
    · rfl
    · rw [tailOf_pair]

section Two

variable (T : TwoCollapsed D Z a j k)
include T

/-- The two edges are different. -/
theorem TwoCollapsed.tailOf_ne :
    tailOf D (Sum.inl (a, j)) ≠ tailOf D (Sum.inl (a, k)) := fun e => by
  rcases (tailOf_eq_iff _ _).1 e with h | h
  · simp [T.ne] at h
  · exact T.loopFree (Sum.inl (a, k)) (by rw [← h]; rfl)

/-- The edge of a half-edge of `Z` that is not one of the two does not touch `a`. -/
theorem TwoCollapsed.vertexOf_ne {h : HalfEdge (Fin t) (Fin s)} (hh : h ∈ Z)
    (hj : tailOf D h ≠ tailOf D (Sum.inl (a, j))) (hk : tailOf D h ≠ tailOf D (Sum.inl (a, k))) :
    Diagram.vertexOf (tailOf D h) ≠ Sum.inl a ∧
      Diagram.vertexOf (D.pair (tailOf D h)) ≠ Sum.inl a := by
  have key : ∀ g, g ∈ Z → tailOf D g = tailOf D h → Diagram.vertexOf g ≠ Sum.inl a := by
    intro g hg hgh e
    rcases g with ⟨b, i⟩ | l
    · simp only [Diagram.vertexOf, Sum.inl.injEq] at e
      subst e
      exact T.not_mem i (fun e => hj (by rw [← hgh, e])) (fun e => hk (by rw [← hgh, e])) hg
    · simp [Diagram.vertexOf] at e
  have h1 := tailOf_mem T.closed hh
  have h2 : tailOf D (tailOf D h) = tailOf D h := (tailOf_tail D (tailOf_mem_edgeTails D h)).1
  exact ⟨key _ h1 h2, key _ (T.closed _ h1) (by rw [tailOf_pair, h2])⟩

omit T in
/-- A tail is not the partner of a tail. -/
theorem tail_ne_pair_tail (g g' : HalfEdge (Fin t) (Fin s)) :
    tailOf D g ≠ D.pair (tailOf D g') := fun e =>
  (Invariance.isEdgeDirection_edgeTails D _).1 (tailOf_mem_edgeTails D g')
    (e ▸ tailOf_mem_edgeTails D g)

omit T in
/-- The exchange on the tails. -/
theorem reflectPerm_tail :
    reflectPerm D a j k (tailOf D (Sum.inl (a, j))) = tailOf D (Sum.inl (a, k)) ∧
      reflectPerm D a j k (tailOf D (Sum.inl (a, k))) = tailOf D (Sum.inl (a, j)) := by
  constructor
  · simp [reflectPerm, Equiv.swap_apply_def, tail_ne_pair_tail]
  · simp [reflectPerm, Equiv.swap_apply_def, tail_ne_pair_tail]

omit T in
/-- The exchange on the heads. -/
theorem reflectPerm_head :
    reflectPerm D a j k (D.pair (tailOf D (Sum.inl (a, j)))) =
        D.pair (tailOf D (Sum.inl (a, k))) ∧
      reflectPerm D a j k (D.pair (tailOf D (Sum.inl (a, k)))) =
        D.pair (tailOf D (Sum.inl (a, j))) := by
  constructor
  · simp [reflectPerm, Equiv.swap_apply_def,
      fun g g' => (tail_ne_pair_tail (D := D) g g').symm]
  · simp [reflectPerm, Equiv.swap_apply_def,
      fun g g' => (tail_ne_pair_tail (D := D) g g').symm]

omit T in
/-- The exchange fixes the half-edges of the other edges. -/
theorem reflectPerm_of_ne {h : HalfEdge (Fin t) (Fin s)}
    (hj : tailOf D h ≠ tailOf D (Sum.inl (a, j))) (hk : tailOf D h ≠ tailOf D (Sum.inl (a, k))) :
    reflectPerm D a j k h = h := by
  have hne : ∀ g, tailOf D h ≠ tailOf D g → h ≠ tailOf D g ∧ h ≠ D.pair (tailOf D g) := by
    intro g hg
    have e := (tailOf_tail D (tailOf_mem_edgeTails D g))
    exact ⟨fun e' => hg (e' ▸ e.1), fun e' => hg (e' ▸ e.2)⟩
  obtain ⟨h1, h2⟩ := hne _ hj
  obtain ⟨h3, h4⟩ := hne _ hk
  simp [reflectPerm, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]

omit T in
/-- The exchange is an involution. -/
theorem reflectPerm_reflectPerm (h : HalfEdge (Fin t) (Fin s)) :
    reflectPerm D a j k (reflectPerm D a j k h) = h := by
  by_cases hj : tailOf D h = tailOf D (Sum.inl (a, j))
  · rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hj]
    · rw [reflectPerm_tail.1, reflectPerm_tail.2]
    · rw [reflectPerm_head.1, reflectPerm_head.2]
  · by_cases hk : tailOf D h = tailOf D (Sum.inl (a, k))
    · rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hk]
      · rw [reflectPerm_tail.2, reflectPerm_tail.1]
      · rw [reflectPerm_head.2, reflectPerm_head.1]
    · rw [reflectPerm_of_ne hj hk, reflectPerm_of_ne hj hk]

end Two

/-- The sign of the equations in the exchange. -/
def reflectSign (D : Diagram (Fin t) (Fin s)) (a : Fin t) (j k : Fin 3)
    (h : HalfEdge (Fin t) (Fin s)) : ℝ :=
  if tailOf D h = tailOf D (Sum.inl (a, j)) ∨ tailOf D h = tailOf D (Sum.inl (a, k)) then
    -(tailSign D (Sum.inl (a, j)) * tailSign D (Sum.inl (a, k)))
  else 1

/-- A sign of the exchange is one or minus one. -/
theorem reflectSign_mul_self (h : HalfEdge (Fin t) (Fin s)) :
    reflectSign D a j k h * reflectSign D a j k h = 1 := by
  unfold reflectSign
  split_ifs
  · rw [neg_mul_neg, mul_mul_mul_comm, tailSign_mul_self, tailSign_mul_self, one_mul]
  · rw [one_mul]

variable (T : TwoCollapsed D Z a j k)
include T

/-- The exchange relation of the differences and of their rates along the edges of `Z`. -/
theorem TwoCollapsed.edge_relations {h : HalfEdge (Fin t) (Fin s)} (hh : h ∈ Z) (i : Fin 3) :
    (∀ x, edgeMap p v col root D (tailOf D h) i (reflectMap p v col root D a j k x) =
        reflectSign D a j k h * edgeMap p v col root D (tailOf D (reflectPerm D a j k h)) i x) ∧
      (edgeMap p v col root D (tailOf D h) i).linear (reflectRate r col root D a j k) +
          edgeRate r col root D (tailOf D h) i =
        reflectSign D a j k h * edgeRate r col root D (tailOf D (reflectPerm D a j k h)) i := by
  have tt := fun g => tailOf_tail D (tailOf_mem_edgeTails D g)
  have hlin : ∀ g c, (edgeMap p v col root D (tailOf D g) c).linear (reflectRate r col root D a j k)
      = tailSign D g *
        (edgeMap p v col root D g c).linear (reflectRate r col root D a j k) := by
    intro g c
    unfold tailOf tailSign
    split_ifs
    · rw [one_mul]
    · simp [edgeMap_pair_eq_neg]
  have two : ∀ j' k' : Fin 3,
      (∀ x, edgeMap p v col root D (Sum.inl (a, j')) i (reflectMap p v col root D a j k x) =
        -edgeMap p v col root D (Sum.inl (a, k')) i x) →
      ((edgeMap p v col root D (Sum.inl (a, j')) i).linear (reflectRate r col root D a j k) +
        edgeRate r col root D (Sum.inl (a, j')) i = -edgeRate r col root D (Sum.inl (a, k')) i) →
      tailOf D h = tailOf D (Sum.inl (a, j')) →
      tailOf D (reflectPerm D a j k h) = tailOf D (Sum.inl (a, k')) →
      reflectSign D a j k h =
        -(tailSign D (Sum.inl (a, j')) * tailSign D (Sum.inl (a, k'))) →
      (∀ x, edgeMap p v col root D (tailOf D h) i (reflectMap p v col root D a j k x) =
          reflectSign D a j k h * edgeMap p v col root D (tailOf D (reflectPerm D a j k h)) i x) ∧
        (edgeMap p v col root D (tailOf D h) i).linear (reflectRate r col root D a j k) +
            edgeRate r col root D (tailOf D h) i =
          reflectSign D a j k h * edgeRate r col root D (tailOf D (reflectPerm D a j k h)) i := by
    intro j' k' e₁ e₂ hh' hp hs
    rw [hh', hp, hs]
    refine ⟨fun x => ?_, ?_⟩
    · rw [edgeMap_tailOf, edgeMap_tailOf, e₁]
      linear_combination
        (tailSign D (Sum.inl (a, j')) * edgeMap p v col root D (Sum.inl (a, k')) i x) *
          tailSign_mul_self D (Sum.inl (a, k'))
    · rw [hlin, edgeRate_tailOf, edgeRate_tailOf, ← mul_add, e₂]
      linear_combination
        (tailSign D (Sum.inl (a, j')) * edgeRate r col root D (Sum.inl (a, k')) i) *
          tailSign_mul_self D (Sum.inl (a, k'))
  by_cases hj : tailOf D h = tailOf D (Sum.inl (a, j))
  · refine two j k (edgeMap_reflectMap_left p v col root D T.loopFree i)
      (edgeRate_reflect_left p r v col root D T.loopFree i) hj ?_ (if_pos (Or.inl hj))
    rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hj]
    · rw [reflectPerm_tail.1, (tt _).1]
    · rw [reflectPerm_head.1, (tt _).2]
  by_cases hk : tailOf D h = tailOf D (Sum.inl (a, k))
  · refine two k j (edgeMap_reflectMap_right p v col root D T.loopFree i)
      (edgeRate_reflect_right p r v col root D T.loopFree i) hk ?_
      ((if_pos (Or.inr hk)).trans (by rw [mul_comm]))
    rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hk]
    · rw [reflectPerm_tail.2, (tt _).1]
    · rw [reflectPerm_head.2, (tt _).2]
  obtain ⟨h1, h2⟩ := T.vertexOf_ne hh hj hk
  rw [reflectPerm_of_ne hj hk, reflectSign, if_neg (not_or.2 ⟨hj, hk⟩)]
  refine ⟨fun x => ?_, ?_⟩
  · simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply,
      pointMap_reflectMap p v col root D a j k h1, pointMap_reflectMap p v col root D a j k h2,
      one_mul]
  · rw [linear_edgeMap, pointVelocity_reflectRate r v col root D a j k h1,
      pointVelocity_reflectRate r v col root D a j k h2, sub_zero, zero_add, one_mul]

omit T in
/-- The coordinate index of an equation is kept by the exchange. -/
theorem reflectPerm_mem_edgeTails (h : HalfEdge (Fin t) (Fin s)) :
    reflectPerm D a j k h ∈ D.edgeTails ↔ h ∈ D.edgeTails := by
  have hn : ∀ g, D.pair (tailOf D g) ∉ D.edgeTails := fun g =>
    (Invariance.isEdgeDirection_edgeTails D _).1 (tailOf_mem_edgeTails D g)
  by_cases hj : tailOf D h = tailOf D (Sum.inl (a, j))
  · rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hj]
    · rw [reflectPerm_tail.1]; simp only [tailOf_mem_edgeTails]
    · rw [reflectPerm_head.1]; simp only [hn]
  · by_cases hk : tailOf D h = tailOf D (Sum.inl (a, k))
    · rcases eq_or_eq_pair_tailOf (D := D) h with e | e <;> rw [e, hk]
      · rw [reflectPerm_tail.2]; simp only [tailOf_mem_edgeTails]
      · rw [reflectPerm_head.2]; simp only [hn]
    · rw [reflectPerm_of_ne hj hk]

/-- The reflection fixes the collapsed directions. -/
theorem TwoCollapsed.linear_reflectMap {x : Coord t s} (hx : x ∈ collapsed v col root D Z) :
    (reflectMap p v col root D a j k).linear x = x := by
  funext h
  rcases h with ⟨b, i⟩ | l
  · by_cases hb : b = a
    · subst hb
      have ej : pointVelocity v col root (otherEnd D b j) i x = x (Sum.inl (b, i)) :=
        (hx _ T.mem_left i).trans (by simp [Diagram.vertexOf, pointVelocity, pointMap, coordinate])
      have ek : pointVelocity v col root (otherEnd D b k) i x = x (Sum.inl (b, i)) :=
        (hx _ T.mem_right i).trans (by simp [Diagram.vertexOf, pointVelocity, pointMap, coordinate])
      simp [reflectMap, linear_pointMap_eq, ej, ek, coordinate]
    · simp [reflectMap, coordinate, hb]
  · simp [reflectMap, coordinate]

/-- The exchange at a vertex with two collapsed edges. -/
def reflectionExchange (p r v : Feet n) (col : Fin s → Fin n) (root : Fin s) :
    (system p v col root D).Exchange (feetRate r col root D) 0 Z (collapsed v col root D Z) where
  map := reflectMap p v col root D a j k
  perm := reflectPerm D a j k
  sign := reflectSign D a j k
  move := reflectRate r col root D a j k
  sign_ne h := left_ne_zero_of_mul_eq_one (reflectSign_mul_self h)
  perm_of_not_mem h hh := by
    have key : ∀ g, g ∈ Z → tailOf D h ≠ tailOf D g := fun g hg e => by
      rcases (tailOf_eq_iff _ _).1 e with e | e
      · exact hh (e ▸ hg)
      · exact hh (e ▸ T.closed g hg)
    exact reflectPerm_of_ne (key _ T.mem_left) (key _ T.mem_right)
  num_map h hh x := by
    simp only [system, reflectPerm_mem_edgeTails]
    exact (T.edge_relations (p := p) (r := r) hh _).1 x
  den_map h hh x := (T.edge_relations (p := p) (r := r) hh 2).1 x
  shift_num_map h hh := by
    simp only [system, feetRate, reflectPerm_mem_edgeTails]
    exact (T.edge_relations (p := p) (r := r) hh _).2
  shift_den_map h hh := by
    have := (T.edge_relations (p := p) (r := r) (v := v) (col := col) (root := root) hh 2).2
    simp only [edgeRate, pointRate_two, sub_zero, mul_zero, add_zero] at this
    simp [system, this]
  linear_map x hx := T.linear_reflectMap hx

/-- The signs and the permutation together keep the orientation. -/
theorem reflectionExchange_prod :
    (∏ h ∈ Z, reflectSign D a j k h) *
      ((Equiv.Perm.sign (reflectPerm D a j k) : ℤ) : ℝ) = 1 := by
  set c := -(tailSign D (Sum.inl (a, j)) * tailSign D (Sum.inl (a, k))) with hc
  set tj := tailOf D (Sum.inl (a, j)) with htj
  set tk := tailOf D (Sum.inl (a, k)) with htk
  have hfilter : Z.filter (fun h => tailOf D h = tj ∨ tailOf D h = tk) =
      ({tj, D.pair tj, tk, D.pair tk} : Finset _) := by
    have tt := fun g => tailOf_tail D (tailOf_mem_edgeTails D g)
    ext h
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, e | e⟩ <;>
        rcases eq_or_eq_pair_tailOf (D := D) h with e' | e' <;> rw [e] at e' <;> simp [e']
    · have hmj := tailOf_mem T.closed T.mem_left
      have hmk := tailOf_mem T.closed T.mem_right
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hmj, Or.inl (tt _).1⟩
      · exact ⟨T.closed _ hmj, Or.inl (tt _).2⟩
      · exact ⟨hmk, Or.inr (tt _).1⟩
      · exact ⟨T.closed _ hmk, Or.inr (tt _).2⟩
  have hprod : ∏ h ∈ Z, reflectSign D a j k h = 1 := by
    unfold reflectSign
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilter]
    have hcc : c * c = 1 := by
      rw [hc, neg_mul_neg, mul_mul_mul_comm, tailSign_mul_self, tailSign_mul_self, one_mul]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · rw [← hc, show (1 + 1 + 1 + 1 : ℕ) = 2 * 2 from rfl, pow_mul, sq c, hcc, one_pow]
    · simpa using (D.pair_ne tk).symm
    · simp [htj, htk, (tail_ne_pair_tail _ _).symm, D.pair_injective.eq_iff, T.tailOf_ne]
    · simp [htj, htk, tail_ne_pair_tail, T.tailOf_ne]
  rw [hprod, reflectPerm, map_mul, Equiv.Perm.sign_swap T.tailOf_ne,
    Equiv.Perm.sign_swap fun e => T.tailOf_ne (D.pair_injective e)]
  norm_num

omit T in
/-- Exchanging twice gives the slopes back. -/
theorem reflectionExchange_perm_perm (u : Coord t s) :
    (u ∘ reflectPerm D a j k) ∘ reflectPerm D a j k = u := by
  funext h
  exact congrArg u (reflectPerm_reflectPerm h)

end Jacobi.Strands

end
