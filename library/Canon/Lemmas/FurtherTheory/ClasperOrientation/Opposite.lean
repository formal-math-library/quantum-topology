/-
The other sense of the cores of the annuli of a thickened Jacobi diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Lemmas.Clasper.TurnOver

/-!
# The sense of the cores

If the cores of the annuli of a thickened Jacobi diagram run counterclockwise, then seen from the
other side they run clockwise, and the half-edges at every vertex are in the opposite order. In the
space of Jacobi diagrams this changes the sign once for each vertex.

## Main definitions and results

* `FurtherTheory.oppositeOrder`: the diagram with the opposite order at every vertex.
* `FurtherTheory.of_oppositeOrder`: its class.
* `FurtherTheory.isThickening_oppositeOrder_iff`: the two senses of the cores.
-/

open Set Topology Clasper FiniteTypeFoundations
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The half-edges at every vertex in the opposite order. -/
def slotNeg (V L : Type*) : Equiv.Perm (Jacobi.HalfEdge V L) :=
  Equiv.sumCongr ((Equiv.refl V).prodCongr (Equiv.neg (Fin 3))) (Equiv.refl L)

theorem slotNeg_slotNeg {V L : Type*} (x : Jacobi.HalfEdge V L) :
    slotNeg V L (slotNeg V L x) = x := by
  rcases x with ⟨v, i⟩ | l <;> simp [slotNeg]

/-- The diagram with the half-edges at every vertex in the opposite order. -/
def oppositeOrder {V L : Type*} (D : Jacobi.Diagram V L) : Jacobi.Diagram V L :=
  D.conj (slotNeg V L)

theorem oppositeOrder_oppositeOrder {V L : Type*} (D : Jacobi.Diagram V L) :
    oppositeOrder (oppositeOrder D) = D := by
  rw [oppositeOrder, oppositeOrder, Jacobi.Diagram.conj, Jacobi.Diagram.conj,
    Jacobi.Diagram.map_map, show (slotNeg V L).trans (slotNeg V L) = Equiv.refl _ from
      Equiv.ext slotNeg_slotNeg, Jacobi.Diagram.map_refl]

/-- The legs stay on the vertices. -/
theorem legsOnVertices_oppositeOrder {V L : Type*} {D : Jacobi.Diagram V L}
    (h : D.LegsOnVertices) : (oppositeOrder D).LegsOnVertices := fun l => by
  obtain ⟨a, ha⟩ := h l
  exact ⟨(a.1, -a.2), congrArg (slotNeg _ _) ha⟩

/-- **Each vertex contributes a sign.** -/
theorem of_oppositeOrder {k : Type*} [CommRing k] {C V L : Type} [Fintype V] [Fintype L]
    (D : Jacobi.Diagram V L) (col : L → C) :
    DiagramSpace.of k (oppositeOrder D) col = (-1) ^ Fintype.card V • DiagramSpace.of k D col := by
  classical
  let σ (s : Finset V) : Equiv.Perm (Jacobi.HalfEdge V L) :=
    Equiv.sumCongr (Equiv.prodCongrRight fun v => if v ∈ s then Equiv.neg (Fin 3) else 1) 1
  have key : ∀ s : Finset V,
      DiagramSpace.of k (D.conj (σ s)) col = (-1) ^ s.card • DiagramSpace.of k D col := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : σ ∅ = Equiv.refl _ := Equiv.ext fun x => by rcases x with ⟨v, i⟩ | l <;> rfl
      rw [e, Finset.card_empty, pow_zero, one_smul, Jacobi.Diagram.conj, Jacobi.Diagram.map_refl]
    | insert v s hv ih =>
      have h3 : ∀ i : Fin 3, (Sum.inl (v, -i) : Jacobi.HalfEdge V L) =
          Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (Sum.inl (v, i)) := fun i => by
        fin_cases i
        · exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
        · exact (Equiv.swap_apply_left _ _).symm
        · exact (Equiv.swap_apply_right _ _).symm
      have e : σ (insert v s) =
          (σ s).trans (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) := Equiv.ext fun x => by
        rcases x with ⟨w, i⟩ | l
        · by_cases hw : w = v
          · subst hw
            simpa [σ, hv] using h3 i
          · simp [σ, hw, Equiv.swap_apply_of_ne_of_ne]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne]
      rw [e, Jacobi.Diagram.conj, ← Jacobi.Diagram.map_map, Finset.card_insert_of_notMem hv,
        pow_succ, mul_smul, neg_one_smul, smul_neg, ← ih]
      exact DiagramSpace.of_swap_slots _ _ _ (by decide)
  have e : σ Finset.univ = slotNeg V L :=
    Equiv.ext fun x => by rcases x with ⟨v, i⟩ | l <;> simp [σ, slotNeg]
  rw [oppositeOrder, ← e, key, Finset.card_univ]

variable {g f n m : ℕ} {M : Cobordism g f}

/-- The graph clasper `C` thickens the diagram `D`, and the core of the annulus of a leg `l`, run
clockwise, is a push-off of the curve `γ l`. -/
def IsThickening (D : Jacobi.Diagram (Fin n) (Fin m)) (γ : Fin m → ℝ → modelSurface g f)
    (P : M.InteriorPiece) (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)) : Prop :=
  D.LegsOnVertices ∧ C.numDiskLeaves = 0 ∧
  ∃ (node : Fin n ≃ Fin C.numNodes) (leaf : Fin m ≃ Fin C.numLeaves)
    (ends : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes × Fin 3 ≃ Fin C.numEdges × Bool)
    (χ : Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes → ℝ × ℂ → P.space.carrier)
    (c : modelSurface g f × ℝ → M.carrier) (d : Fin m → ℝ),
    IsAtlas P.space.orientation ∅ C.leaf C.diskLeaf C.node C.edge ends (fun _ => false) χ ∧
    (∀ x, (ends (halfEdgePlace node leaf x)).1 = (ends (halfEdgePlace node leaf (D.pair x))).1) ∧
    IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ (∀ x, c (x, 0) = M.param x) ∧
    Function.Injective d ∧ (∀ l, d l ∈ Ioo (0 : ℝ) 1) ∧
    ∀ l, IsPushOff P c (d l) (γ l) (χ (Sum.inl (leaf l)))

variable {D : Jacobi.Diagram (Fin n) (Fin m)} {γ : Fin m → ℝ → modelSurface g f}
  {P : M.InteriorPiece} {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- Seen from the other side the cores run the other way. -/
theorem IsThickening.opposite (h : IsThickening D γ P C) :
    IsThickening (oppositeOrder D) (fun l t => γ l (-t)) P C := by
  obtain ⟨hD, h0, node, leaf, ends, χ, c, d, hat, he, hc, hc0, hdi, hd, hpush⟩ := h
  have hA := hat.turn fun _ => true
  have ht : turnTwist ends (fun _ => false) (fun _ => true) = fun _ => false :=
    funext fun e => by simp [turnTwist]
  rw [ht] at hA
  refine ⟨legsOnVertices_oppositeOrder hD, h0, node, leaf, _, _, c, d, hA, fun x => ?_, hc, hc0,
    hdi, hd, fun l t => ?_⟩
  · -- the places of the half-edges
    have hp : ∀ y, turnPlace (fun _ => true) (halfEdgePlace node leaf y) =
        halfEdgePlace (nd := C.numDiskLeaves) node leaf (slotNeg _ _ y) := by
      rintro (⟨v, i⟩ | l) <;> rfl
    have hx : (slotNeg _ _).symm x = slotNeg _ _ x := by
      rw [Equiv.symm_apply_eq, slotNeg_slotNeg]
    rw [Equiv.trans_apply, Equiv.trans_apply, hp, hp, he, oppositeOrder, Jacobi.Diagram.map_pair,
      slotNeg_slotNeg, hx]
  · have hR : ∀ r : ℝ, (χ (.inl (leaf l)) ∘ turn true)
        (0, (r : ℂ) * Complex.exp (-(t * Complex.I))) =
          χ (.inl (leaf l)) (0, (r : ℂ) * Complex.exp (-((-t : ℝ) * Complex.I))) := fun r => by
      simp [turn, turnOver, ← Complex.exp_conj]
    obtain ⟨h1, h2⟩ := hpush l (-t)
    refine ⟨?_, fun r hr => (congrArg (P.map · ∈ _) (hR r)).mpr (h2 r hr)⟩
    have := hR 1
    rw [Complex.ofReal_one, one_mul, one_mul] at this
    exact (congrArg P.map this).trans h1

/-- **Cores that run counterclockwise** belong to the diagram with the opposite order at every
vertex. -/
theorem isThickening_oppositeOrder_iff :
    IsThickening (oppositeOrder D) γ P C ↔ IsThickening D (fun l t => γ l (-t)) P C := by
  refine ⟨fun h => oppositeOrder_oppositeOrder D ▸ h.opposite, fun h => ?_⟩
  simpa using h.opposite

end FurtherTheory

end
