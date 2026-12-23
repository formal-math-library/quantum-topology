/-
A matching of the cells of the capped pants times a polygon.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Capping
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The matching of the cells

A tree of edges of the pants joins every node to the node `0` of the first circle: the node
`(i, j)` leaves it along the arc `j` for `j ≠ 0` and along the seam `i` for `j = 0`.  On the
polygon the node `k + 1` is matched with the edge `k`.  The product of the two, together with the
second disc and the first ball of each solid torus, leaves the cells of the coarse complex.

* `Gauge.SeifertTorsion.pantsEdgeEquiv`: the edges of the pants.
* `Gauge.SeifertTorsion.nodePairEquiv`, `Gauge.SeifertTorsion.edgePairEquiv`,
  `Gauge.SeifertTorsion.facePairEquiv`, `Gauge.SeifertTorsion.ballPairEquiv`: the matching in the
  four degrees.
-/

open Matrix

namespace Gauge.SeifertTorsion

variable {n m : ℕ}

/-- The nodes of the pants other than the root `(0, 0)`. -/
abbrev TreeNode (n : ℕ) : Type := {x : PantsNode n // x ≠ (0, 0)}

/-- The edge along which a node leaves towards the root. -/
def treeEdge (x : PantsNode n) : PantsEdge n :=
  if x.2 = 0 then Sum.inr x.1 else Sum.inl x

/-- The two edges matched with the faces: the arc `0` of the third circle and the seam `0`. -/
def closingEdge (b : Bool) : PantsEdge n :=
  bif b then Sum.inr 0 else Sum.inl (2, 0)

/-- The part of an edge of the pants in the matching. -/
def pantsEdgeClass : PantsEdge n → Fin 2 ⊕ (Bool ⊕ TreeNode n)
  | .inl (i, j) =>
    if h : j = 0 then ![Sum.inl 0, Sum.inl 1, Sum.inr (Sum.inl false)] i
    else Sum.inr (Sum.inr ⟨(i, j), fun e => h (congrArg Prod.snd e)⟩)
  | .inr i =>
    if h : i = 0 then Sum.inr (Sum.inl true)
    else Sum.inr (Sum.inr ⟨(i, 0), fun e => h (congrArg Prod.fst e)⟩)

/-- The edges of the pants: two loops, two closing edges and the tree. -/
def pantsEdgeEquiv : Fin 2 ⊕ (Bool ⊕ TreeNode n) ≃ PantsEdge n where
  toFun := Sum.elim (fun j => Sum.inl (j.castSucc, 0))
    (Sum.elim closingEdge fun x => treeEdge x.1)
  invFun := pantsEdgeClass
  left_inv := by
    rintro (j | b | ⟨⟨i, j⟩, hx⟩)
    · fin_cases j <;> rfl
    · cases b <;> rfl
    · by_cases h : j = 0
      · subst h
        have hi : i ≠ 0 := fun e => hx (by rw [e])
        simp [treeEdge, pantsEdgeClass, hi]
      · simp [treeEdge, pantsEdgeClass, h]
  right_inv := by
    rintro (⟨i, j⟩ | i)
    · by_cases h : j = 0
      · subst h
        fin_cases i <;> rfl
      · simp [treeEdge, pantsEdgeClass, h]
    · by_cases h : i = 0
      · subst h
        rfl
      · simp [treeEdge, pantsEdgeClass, h]

/-- The pairs of a node and an edge. -/
abbrev NodePair (n m : ℕ) : Type := (PantsNode n × Fin m) ⊕ TreeNode n

/-- The pairs of an edge and a face. -/
abbrev EdgePair (n m : ℕ) : Type := (PantsEdge n × Fin m) ⊕ (Bool ⊕ TreeNode n)

/-- The pairs of a face and a cell of dimension `3`. -/
abbrev FacePair (m : ℕ) : Type := (Bool × Fin m) ⊕ (Bool ⊕ Fin 3)

/-- The part of a node of the product in the matching. -/
def productNodeClass (x : PantsNode n × Fin (m + 1)) :
    (Unit × Unit) ⊕ (NodePair n m ⊕ Empty) :=
  Fin.cases (if h : x.1 = (0, 0) then Sum.inl ((), ())
    else Sum.inr (Sum.inl (Sum.inr ⟨x.1, h⟩))) (fun k => Sum.inr (Sum.inl (Sum.inl (x.1, k)))) x.2

/-- The matching in degree `0`. -/
def nodePairEquiv : (Unit × Unit) ⊕ (NodePair n m ⊕ Empty) ≃ PantsNode n × Fin (m + 1) where
  toFun := Sum.elim (fun _ => ((0, 0), 0))
    (Sum.elim (Sum.elim (fun x => (x.1, x.2.succ)) fun x => (x.1, 0)) Empty.elim)
  invFun := productNodeClass
  left_inv := by
    rintro (u | ((⟨x, k⟩ | ⟨x, hx⟩) | e))
    · rfl
    · simp [productNodeClass]
    · simp [productNodeClass, hx]
    · exact e.elim
  right_inv := by
    rintro ⟨x, k⟩
    refine Fin.cases ?_ (fun k => ?_) k
    · by_cases h : x = (0, 0) <;> simp [productNodeClass, h]
    · simp [productNodeClass]

/-- The part of an edge of the product in the matching. -/
def productEdgeClass :
    ProductEdge n m → ((Fin 2 × Unit) ⊕ (Unit × Unit)) ⊕ (EdgePair n m ⊕ NodePair n m)
  | .inl (e, k) => Fin.cases
      (Sum.elim (fun j => Sum.inl (Sum.inl (j, ())))
        (Sum.elim (fun b => Sum.inr (Sum.inl (Sum.inr (Sum.inl b))))
          fun x => Sum.inr (Sum.inr (Sum.inr x))) (pantsEdgeEquiv.symm e))
      (fun k => Sum.inr (Sum.inl (Sum.inl (e, k)))) k
  | .inr (x, k) => Fin.lastCases
      (if h : x = (0, 0) then Sum.inl (Sum.inr ((), ()))
        else Sum.inr (Sum.inl (Sum.inr (Sum.inr ⟨x, h⟩))))
      (fun k => Sum.inr (Sum.inr (Sum.inl (x, k)))) k

/-- The matching in degree `1`. -/
def edgePairEquiv :
    ((Fin 2 × Unit) ⊕ (Unit × Unit)) ⊕ (EdgePair n m ⊕ NodePair n m) ≃ ProductEdge n m where
  toFun := Sum.elim
    (Sum.elim (fun j => Sum.inl (pantsEdgeEquiv (Sum.inl j.1), 0))
      fun _ => Sum.inr ((0, 0), Fin.last m))
    (Sum.elim
      (Sum.elim (fun x => Sum.inl (x.1, x.2.succ))
        (Sum.elim (fun b => Sum.inl (pantsEdgeEquiv (Sum.inr (Sum.inl b)), 0))
          fun x => Sum.inr (x.1, Fin.last m)))
      (Sum.elim (fun x => Sum.inr (x.1, x.2.castSucc))
        fun x => Sum.inl (pantsEdgeEquiv (Sum.inr (Sum.inr x)), 0)))
  invFun := productEdgeClass
  left_inv := by
    rintro ((⟨j, ⟨⟩⟩ | u) | (⟨e, k⟩ | b | ⟨x, hx⟩) | ⟨x, k⟩ | x)
    · simp [productEdgeClass]
    · simp [productEdgeClass]
    · simp [productEdgeClass]
    · simp [productEdgeClass]
    · simp [productEdgeClass, hx]
    · simp [productEdgeClass]
    · simp [productEdgeClass]
  right_inv := by
    rintro (⟨e, k⟩ | ⟨x, k⟩)
    · refine Fin.cases ?_ (fun k => ?_) k
      · obtain ⟨y, rfl⟩ := pantsEdgeEquiv.surjective e
        rcases y with j | b | x <;> simp [productEdgeClass]
      · simp [productEdgeClass]
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · by_cases h : x = (0, 0) <;> simp [productEdgeClass, h]
      · simp [productEdgeClass]

/-- The part of a face of the capped product in the matching. -/
def productFaceClass :
    ProductFace n m ⊕ Cap → ((Fin 2 × Unit) ⊕ Fin 3) ⊕ (FacePair m ⊕ EdgePair n m)
  | .inl (.inl (f, k)) => Fin.cases (Sum.inr (Sum.inr (Sum.inr (Sum.inl f))))
      (fun k => Sum.inr (Sum.inl (Sum.inl (f, k)))) k
  | .inl (.inr (e, k)) => Fin.lastCases
      (Sum.elim (fun j => Sum.inl (Sum.inl (j, ())))
        (Sum.elim (fun b => Sum.inr (Sum.inl (Sum.inr (Sum.inl b))))
          fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (pantsEdgeEquiv.symm e))
      (fun k => Sum.inr (Sum.inr (Sum.inl (e, k)))) k
  | .inr (i, b) => bif b then Sum.inr (Sum.inl (Sum.inr (Sum.inr i))) else Sum.inl (Sum.inr i)

/-- The matching in degree `2`. -/
def facePairEquiv :
    ((Fin 2 × Unit) ⊕ Fin 3) ⊕ (FacePair m ⊕ EdgePair n m) ≃ ProductFace n m ⊕ Cap where
  toFun := Sum.elim
    (Sum.elim (fun j => Sum.inl (Sum.inr (pantsEdgeEquiv (Sum.inl j.1), Fin.last m)))
      fun i => Sum.inr (i, false))
    (Sum.elim
      (Sum.elim (fun x => Sum.inl (Sum.inl (x.1, x.2.succ)))
        (Sum.elim (fun b => Sum.inl (Sum.inr (pantsEdgeEquiv (Sum.inr (Sum.inl b)), Fin.last m)))
          fun i => Sum.inr (i, true)))
      (Sum.elim (fun x => Sum.inl (Sum.inr (x.1, x.2.castSucc)))
        (Sum.elim (fun f => Sum.inl (Sum.inl (f, 0)))
          fun x => Sum.inl (Sum.inr (pantsEdgeEquiv (Sum.inr (Sum.inr x)), Fin.last m)))))
  invFun := productFaceClass
  left_inv := by
    rintro ((⟨j, ⟨⟩⟩ | i) | (⟨f, k⟩ | b | i) | ⟨e, k⟩ | f | x) <;> simp [productFaceClass]
  right_inv := by
    rintro ((⟨f, k⟩ | ⟨e, k⟩) | ⟨i, b⟩)
    · refine Fin.cases ?_ (fun k => ?_) k <;> simp [productFaceClass]
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · obtain ⟨y, rfl⟩ := pantsEdgeEquiv.surjective e
        rcases y with j | b | x <;> simp [productFaceClass]
      · simp [productFaceClass]
    · cases b <;> simp [productFaceClass]

/-- The part of a cell of dimension `3` in the matching. -/
def productBallClass :
    (PantsFace × Fin (m + 1)) ⊕ Cap → Fin 3 ⊕ (Empty ⊕ FacePair m)
  | .inl (f, k) => Fin.lastCases (Sum.inr (Sum.inr (Sum.inr (Sum.inl f))))
      (fun k => Sum.inr (Sum.inr (Sum.inl (f, k)))) k
  | .inr (i, b) => bif b then Sum.inl i else Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))

/-- The matching in degree `3`. -/
def ballPairEquiv : Fin 3 ⊕ (Empty ⊕ FacePair m) ≃ (PantsFace × Fin (m + 1)) ⊕ Cap where
  toFun := Sum.elim (fun i => Sum.inr (i, true))
    (Sum.elim Empty.elim
      (Sum.elim (fun x => Sum.inl (x.1, x.2.castSucc))
        (Sum.elim (fun f => Sum.inl (f, Fin.last m)) fun i => Sum.inr (i, false))))
  invFun := productBallClass
  left_inv := by
    rintro (i | e | ⟨f, k⟩ | f | i)
    · simp [productBallClass]
    · exact e.elim
    all_goals simp [productBallClass]
  right_inv := by
    rintro (⟨f, k⟩ | ⟨i, b⟩)
    · refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [productBallClass]
    · cases b <;> simp [productBallClass]

end Gauge.SeifertTorsion
