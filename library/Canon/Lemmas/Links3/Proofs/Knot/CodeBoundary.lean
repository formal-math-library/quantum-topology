import Canon.CombinatorialMap.Homology
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard

/-!
# The boundary of chains of edges on the surface of a diagram code

The code of an unoriented link diagram is a cell decomposition of an oriented surface whose
vertices are the crossings. `Published3.Links.codeMap` writes it as a combinatorial map. The
boundary modulo two of chains of edges, computed slot by slot on the code, is the boundary map of
this combinatorial map.

## Main results

* `Published3.Links.edgeBoundary_eq_boundary`: the two boundary maps agree, under the equivalence
  `Published3.Links.edgeChainsEquiv` of the two spaces of chains.
-/

namespace Published3.Links

variable (D : Canon.UnorientedDiagram)

/-- The partition of the slots of a code into the pairs joined by an edge. -/
def edgeSetoid : Setoid (Fin D.numCrossings × Fin 4) where
  r x y := y = x ∨ y = D.edge x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x _ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (D.edge_edge x).symm
      trans := by
        rintro x _ _ (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (D.edge_edge x) }

/-- One step anticlockwise round a crossing, as a permutation of the slots. -/
def turnPerm : Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  (Equiv.refl _).prodCongr (Equiv.addRight 1)

/-- Steps round a crossing stay at it, and reach each of its slots. -/
theorem sameCycle_turnPerm_iff (x y : Fin D.numCrossings × Fin 4) :
    (turnPerm D).SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact ih
  · have step : ∀ c (s : Fin 4), (turnPerm D).SameCycle (c, s) (c, s + 1) := fun _ _ => ⟨1, rfl⟩
    have key : ∀ c (s : Fin 4), (turnPerm D).SameCycle (c, 0) (c, s) := fun c s => by
      fin_cases s
      · exact .refl _ _
      · exact step c 0
      · exact (step c 0).trans (step c 1)
      · exact ((step c 0).trans (step c 1)).trans (step c 2)
    intro h
    obtain ⟨c, s⟩ := x
    obtain ⟨_, t⟩ := y
    obtain rfl : c = _ := h
    exact (key c s).symm.trans (key c t)

/-- Two slots lie on one cycle of the step "follow the edge, then turn anticlockwise" exactly when
they lie on one face of the code. -/
theorem faceSetoid_iff_sameCycle (x y : Fin D.numCrossings × Fin 4) :
    D.faceSetoid x y ↔ (turnPerm D * D.edge).SameCycle x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with h | h
      · exact ⟨1, h⟩
      · exact h ▸ .refl _ _
    | refl a => exact .refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro h
    obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [pow_succ']
      exact .trans _ _ _ ih (.rel _ _ (Or.inl rfl))

/-- The combinatorial map of the surface that a code fills: the vertices are the crossings, the
darts are the slots, turned anticlockwise, and the face of a dart is the one on its left. -/
def codeMap : CombinatorialMapB (Fin D.numCrossings × Fin 4) (Fin D.numCrossings)
    (Quotient (edgeSetoid D)) (Quotient D.faceSetoid) where
  rot := turnPerm D
  flip := D.edge
  vert := Prod.fst
  edge := Quotient.mk _
  face x := Quotient.mk _ (D.edge x)
  flip_flip := D.edge_edge
  flip_ne := D.edge_ne
  vert_surjective c := ⟨(c, 0), rfl⟩
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective.comp D.edge.surjective
  vert_eq_iff x y := (sameCycle_turnPerm_iff D x y).symm
  edge_eq_iff x y := Quotient.eq
  face_eq_iff x y := by
    have hinv : D.edge⁻¹ = D.edge := by
      ext1 z
      exact Equiv.Perm.inv_eq_iff_eq.2 (D.edge_edge z).symm
    have hconj : D.edge * (turnPerm D * D.edge) * D.edge⁻¹ = ((turnPerm D)⁻¹ * D.edge)⁻¹ := by
      rw [mul_inv_rev, inv_inv, hinv]
      ext1 z
      simp [D.edge_edge]
    rw [Quotient.eq, faceSetoid_iff_sameCycle,
      ← Equiv.Perm.sameCycle_inv (f := (turnPerm D)⁻¹ * D.edge), ← hconj,
      Equiv.Perm.sameCycle_conj, hinv]

/-- Chains of edges modulo two as functions of the slots that agree on the two ends of each edge,
and as functions of the edges. -/
def edgeChainsEquiv : D.edgeChains ≃ₗ[ZMod 2] (Quotient (edgeSetoid D) → ZMod 2) where
  toFun g := Quotient.lift g.1 (by
    rintro x _ (rfl | rfl)
    · rfl
    · exact (g.2 x).symm)
  invFun z := ⟨fun x => z (Quotient.mk _ x), fun x =>
    congrArg z (Quotient.sound (Or.inr (D.edge_edge x).symm))⟩
  map_add' g g' := by
    ext e
    induction e using Quotient.inductionOn with | _ x => rfl
  map_smul' a g := by
    ext e
    induction e using Quotient.inductionOn with | _ x => rfl
  left_inv g := rfl
  right_inv z := by
    ext e
    induction e using Quotient.inductionOn with | _ x => rfl

/-- The chain of the edges of a function of the slots has its value at the slots. -/
@[simp] theorem edgeChainsEquiv_mk (g : D.edgeChains) (x : Fin D.numCrossings × Fin 4) :
    edgeChainsEquiv D g (Quotient.mk _ x) = g.1 x := rfl

/-- The boundary of a chain of edges, taken slot by slot on a code, is the boundary of the chain in
the combinatorial map of the code. -/
theorem edgeBoundary_eq_boundary [Fintype (Quotient (edgeSetoid D))]
    [DecidableEq (Quotient (edgeSetoid D))] (g : D.edgeChains) :
    D.edgeBoundary g = (codeMap D).boundary (edgeChainsEquiv D g) := by
  ext c
  have hstar : ∀ e, (codeMap D).star c e =
      ∑ s : Fin 4, if (Quotient.mk _ (c, s) : Quotient (edgeSetoid D)) = e then 1 else 0 := by
    intro e
    rw [CombinatorialMapB.star, Finset.natCast_card_filter, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single c (fun c' _ h => ?_) (by simp)).trans ?_
    · exact Finset.sum_eq_zero fun s _ => if_neg fun h' => h h'.1
    · exact Finset.sum_congr rfl fun s _ => if_congr (by simp [codeMap]) rfl rfl
  simp only [CombinatorialMapB.boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, hstar, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Canon.UnorientedDiagram.edgeBoundary]

end Published3.Links
