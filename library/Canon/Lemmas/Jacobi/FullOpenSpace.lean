import Canon.Jacobi.FullOpenLift

/-!
# Classes of graphs in the space of all open Jacobi diagrams

The class `Jacobi.FullOpenSpace.cls R D` of a graph does not depend on the names of its trivalent
vertices and of its legs; it changes sign under AS and satisfies IHX. The map
`Jacobi.FullOpenSpace.ofSpace` that forgets the names of the legs sends the class of a graph to
its class, and the maps `Jacobi.FullOpenSpace.liftSpace` are computed on these classes.
-/

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- Renaming the trivalent vertices and then the legs is the transport along the bijection of
half-edges given by the two renamings. -/
theorem relabelLegs_relabel_eq_map (f : V ≃ W) (g : L ≃ M) (D : Diagram V L) :
    (D.relabel f).relabelLegs g =
      D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) := by
  rw [relabelLegs, relabel, map_map]
  congr 1
  ext x; rcases x with ⟨v, i⟩ | l <;> rfl

theorem relabelLegs_refl (D : Diagram V L) : D.relabelLegs (Equiv.refl L) = D := by
  rw [relabelLegs, legEquiv, Equiv.sumCongr_refl, map_refl]

end Diagram

namespace FullOpenSpace

variable {R : Type*} [CommRing R] {V W L M : Type*} [Fintype V] [Fintype W] [Fintype L] [Fintype M]

/-- The class of a graph, computed with any numbering of its vertices and of its legs. -/
theorem cls_eq_of (D : Diagram V L) {n m : ℕ} (e : V ≃ Fin n) (g : L ≃ Fin m) :
    cls R D = of R n m ((D.relabel e).relabelLegs g) := by
  have hn : Fintype.card V = n := by simpa using Fintype.card_congr e
  have hm : Fintype.card L = m := by simpa using Fintype.card_congr g
  subst hn hm
  rw [cls, ← of_rename _ _ _ ((Fintype.equivFin V).symm.trans e)
    ((Fintype.equivFin L).symm.trans g)]
  congr 1
  rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs_relabel_eq_map,
    Diagram.relabelLegs_relabel_eq_map, Diagram.map_map]
  congr 1
  ext x; rcases x with ⟨v, i⟩ | l <;> simp

@[simp]
theorem cls_fin (n m : ℕ) (D : Diagram (Fin n) (Fin m)) : cls R D = of R n m D := by
  rw [cls_eq_of D (Equiv.refl _) (Equiv.refl _), Diagram.relabel_refl, Diagram.relabelLegs_refl]

/-- Renaming the trivalent vertices and the legs does not change the class of a graph. -/
theorem cls_rename (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    cls R ((D.relabel f).relabelLegs g) = cls R D := by
  rw [cls_eq_of ((D.relabel f).relabelLegs g) (f.symm.trans (Fintype.equivFin V))
    (g.symm.trans (Fintype.equivFin L)), cls]
  congr 1
  rw [Diagram.relabelLegs_relabel_eq_map, Diagram.relabelLegs_relabel_eq_map,
    Diagram.relabelLegs_relabel_eq_map, Diagram.map_map]
  congr 1
  ext x; rcases x with ⟨v, i⟩ | l <;> simp

/-- The class of a graph does not change under a bijection of the half-edges that comes from
bijections of the trivalent vertices and of the legs. -/
theorem cls_map (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    cls R (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) = cls R D := by
  rw [← Diagram.relabelLegs_relabel_eq_map, cls_rename]

variable [DecidableEq V] [DecidableEq L]

/-- AS: exchanging two half-edges at a trivalent vertex changes the sign of the class. -/
theorem cls_swap_slots (D : Diagram V L) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    cls R (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - cls R D := by
  rw [cls, cls, Diagram.relabel_conj_swap]
  simp only [Diagram.vertexEquiv_inl]
  rw [Diagram.relabelLegs_conj_swap]
  exact of_swap_slots _ _ _ _ hij

/-- IHX for an edge joining slot `0` of `v` to slot `0` of another trivalent vertex `w`. -/
theorem cls_ihx (D : Diagram V L) {v w : V} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    cls R D = cls R (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
      + cls R (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  have h' : ((D.relabel (Fintype.equivFin V)).relabelLegs (Fintype.equivFin L)).pair
      (Sum.inl (Fintype.equivFin V v, 0)) = Sum.inl (Fintype.equivFin V w, 0) := by
    rw [Diagram.relabelLegs_pair_inl, Diagram.relabel_pair_inl, h]; rfl
  rw [cls, cls, cls, Diagram.relabel_conj_swap, Diagram.relabel_conj_swap]
  simp only [Diagram.vertexEquiv_inl]
  rw [Diagram.relabelLegs_conj_swap, Diagram.relabelLegs_conj_swap]
  exact of_ihx _ _ _ (fun e => hvw ((Fintype.equivFin V).injective e)) h'

omit [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] in
@[simp]
theorem ofNamed_of (n m : ℕ) (D : Diagram (Fin n) (Fin m)) :
    ofNamed R m (Space.of R n D) = of R n m D :=
  Space.lift_of _ _ _ _ n D

omit [DecidableEq V] in
/-- Forgetting the names of the legs sends the class of a graph to its class. -/
theorem ofSpace_cls (D : Diagram V L) : ofSpace R L (D.cls R) = cls R D := by
  rw [ofSpace, LinearMap.comp_apply, Diagram.cls, Space.relabelLegs_of, ofNamed_of]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- Forgetting the names of the legs after renaming them is forgetting the names. -/
theorem ofSpace_relabelLegs [DecidableEq M] (e : L ≃ M) (x : Space R L) :
    ofSpace R M (Space.relabelLegs R e x) = ofSpace R L x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n D =>
    rw [Space.relabelLegs_of, ← Diagram.cls_fin, ← Diagram.cls_fin (R := R) n D, ofSpace_cls,
      ofSpace_cls]
    have h := cls_rename (R := R) D (Equiv.refl (Fin n)) e
    rwa [Diagram.relabel_refl] at h

omit [Fintype V] [DecidableEq V] in
/-- Forgetting the names of the legs, computed with any numbering of the legs. -/
theorem ofSpace_eq_ofNamed {m : ℕ} (e : L ≃ Fin m) (x : Space R L) :
    ofSpace R L x = ofNamed R m (Space.relabelLegs R e x) := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n D =>
    rw [Space.relabelLegs_of, ofNamed_of, ← Diagram.cls_fin, ofSpace_cls, ← cls_fin]
    have h := cls_rename (R := R) D (Equiv.refl (Fin n)) e
    rw [Diagram.relabel_refl] at h
    exact h.symm

section liftSpace

variable {N : Type*} [AddCommGroup N] [Module R N]

omit [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] in
@[simp]
theorem liftSpace_of (f : ∀ m, Space R (Fin m) →ₗ[R] N) (hf) (n m : ℕ)
    (D : Diagram (Fin n) (Fin m)) : liftSpace f hf (of R n m D) = f m (Space.of R n D) :=
  lift_of _ _ _ _ n m D

omit [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] in
/-- The lifted map on a combination of diagrams with `m` named legs, the names forgotten. -/
@[simp]
theorem liftSpace_ofNamed (f : ∀ m, Space R (Fin m) →ₗ[R] N) (hf) (m : ℕ)
    (x : Space R (Fin m)) : liftSpace f hf (ofNamed R m x) = f m x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof n D => rw [ofNamed_of, liftSpace_of]

end liftSpace

end FullOpenSpace

end Jacobi
