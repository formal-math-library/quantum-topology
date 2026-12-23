/-
Linear maps on the spaces of uni-trivalent graphs that are given by functions of graphs.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Published2.UniTrivalent.FamilyClass

/-!
# Functions of uni-trivalent graphs that respect AS and IHX

A function of uni-trivalent graphs that respects the relations AS and IHX gives a linear map on the
space of these graphs.  The proofs and the library state this for two forms of the graphs and with
two forms of the relations.  For a finite set of legs the relations asked of the function are
equivalent, and the linear maps agree.

## Main results

* `Published2.Links.UniTrivalent.respects_iff`: the relations are equivalent.
* `Published2.Links.UniTrivalent.liftSpace_legged`: the linear maps agree.
-/

namespace Published2.Links.UniTrivalent

open Canon.FiniteType Canon.FiniteType.LeggedGraph Jacobi Published2.UniTrivalent

variable {R : Type*} [CommRing R] {L : Type} [DecidableEq L] [Fintype L] {M : Type*}
  [AddCommGroup M] [Module R M]

/-- The linear map that the proofs obtain from a function `f` of graphs with finitely many legs is,
under the isomorphism of the two spaces that keeps every graph, the linear map of the library given
by the same function. -/
theorem liftSpace_legged (f : ∀ n, LeggedGraph (Fin n) L → M) (h₁ h₂ h₃ k₁ k₂ k₃)
    (x : Space R L) :
    liftSpace R f h₁ h₂ h₃ (Space.legged R L x) =
      extend (fun n D => f n D.toLegged) k₁ k₂ k₃ x := by
  refine LinearMap.congr_fun (f := liftSpace R f h₁ h₂ h₃ ∘ₗ (Space.legged R L).toLinearMap)
    (Space.hom_ext fun n D => ?_) x
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin, Space.legged_cls,
    liftSpace_cls _ _ _ _ _ (Equiv.refl _), Diagram.cls_fin, extend, Space.lift_of, h₁]

variable (R) in
/-- For a function `f` of graphs with finitely many legs the proofs ask that it does not change
when the vertices are renamed, that a permutation of the half-edges at a vertex multiplies it by the
sign, and that the three graphs of an IHX relation have the sum zero.  This is equivalent to the
relations that the library asks: invariance under permutations of the vertices, a change of sign if
two half-edges at a vertex are exchanged, and the relation IHX as an expression of one graph by the
two others. -/
theorem respects_iff (f : ∀ n, LeggedGraph (Fin n) L → M) :
    ((∀ n m (D : LeggedGraph (Fin n) L) (σ : Fin n ≃ Fin m), f m (D.mapVertices σ) = f n D) ∧
      (∀ n (D : LeggedGraph (Fin n) L) v (π : Equiv.Perm (Fin 3)),
        f n (rewire (atVertex v π) D) = ((Equiv.Perm.sign π : ℤ) : R) • f n D) ∧
      ∀ n (D : LeggedGraph (Fin n) L) v w, v ≠ w → D.mate (.inl (v, 2)) = .inl (w, 0) →
        f n D + f n (D.rewire (ihxPerm v w)) +
          f n ((D.rewire (ihxPerm v w)).rewire (ihxPerm v w)) = 0) ↔
    (∀ n (D : Diagram (Fin n) L) (e : Equiv.Perm (Fin n)),
        f n (D.relabel e).toLegged = f n D.toLegged) ∧
      (∀ n (D : Diagram (Fin n) L) (v : Fin n) (i j : Fin 3), i ≠ j →
        f n (D.conj (Equiv.swap (.inl (v, i)) (.inl (v, j)))).toLegged = -f n D.toLegged) ∧
      ∀ n (D : Diagram (Fin n) L) (v w : Fin n), v ≠ w → D.pair (.inl (v, 0)) = .inl (w, 0) →
        f n D.toLegged = f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 1)))).toLegged +
          f n (D.conj (Equiv.swap (.inl (v, 2)) (.inl (w, 2)))).toLegged := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have key : ∀ n (D : Diagram (Fin n) L), f n D.toLegged =
        liftSpace R f h₁ h₂ h₃ (Space.legged R L (Space.of R n D)) := fun n D => by
      rw [← Diagram.cls_fin, Space.legged_cls, liftSpace_cls _ _ _ _ _ (Equiv.refl _), h₁]
    refine ⟨fun n D e => ?_, fun n D v i j hij => ?_, fun n D v w hvw h => ?_⟩
    · rw [key, key, Space.of_relabel]
    · rw [key, key, Space.of_swap_slots _ _ _ hij, map_neg, map_neg]
    · rw [key, key, key, Space.of_ihx _ _ hvw h, map_add, map_add]
  · rintro ⟨k₁, k₂, k₃⟩
    have key : ∀ n (G : LeggedGraph (Fin n) L), f n G =
        extend (R := R) (fun n D => f n D.toLegged) k₁ k₂ k₃
          ((Space.legged R L).symm (LeggedGraph.cls R G)) := fun n G => by
      rw [Space.legged_symm_cls, Diagram.cls_fin, extend, Space.lift_of, Diagram.toLegged_ofLegged]
    refine ⟨fun n m D σ => ?_, fun n D v π => ?_, fun n D v w hvw h => ?_⟩
    · rw [key, key, LeggedGraph.cls_mapVertices]
    · rw [key, key, LeggedGraph.cls_atVertex, map_smul, map_smul]
    · rw [key, key, key, ← map_add, ← map_add, ← map_add, ← map_add,
        LeggedGraph.cls_ihx _ _ _ hvw h, map_zero, map_zero]

end Published2.Links.UniTrivalent
