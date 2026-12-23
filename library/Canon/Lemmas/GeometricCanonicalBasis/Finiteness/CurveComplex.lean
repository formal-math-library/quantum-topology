/-
Torsion cohomology of a smooth curve modulo sections.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveBase

/-!
# Smooth curves modulo sections

Let `V` be an integrally closed domain with algebraically closed field of fractions `K`, let `C` be
a smooth curve over `V` and `C'` an étale `V`-algebra. We consider the mapping cones of the
cohomology of roots of unity of `B ⊗ C → B ⊗ C'` for weakly étale `V`-algebras `B`. They do not
change from `B` to `B ⊗ K`.
-/

universe u v w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory TensorProduct Algebra.TensorProduct
  StatementNotions.EtaleCohomology FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Mapping cones preserve equivalences. -/
theorem isEquivAt_cone {C : Type u₁} [Category.{v₁} C] {G : FunctorComplex.{w} C} {D : Type u₂}
    [Category.{v₂} D] {S T : D ⥤ C} (α : S ⟶ T) {E E' : D} {f : E ⟶ E'} {n : ℤ}
    (h : G.IsEquivAt (n + 1) (S.map f)) (h' : G.IsEquivAt n (T.map f)) :
    (G.cone α).IsEquivAt n f := by
  have key (x : G.obj (n + 1 + 1 + 1) (S.obj E) × G.obj (n + 1 + 1) (T.obj E))
      (y : G.obj (n + 1 + 1) (S.obj E') × G.obj (n + 1) (T.obj E'))
      (hx : G.coneD (n + 1 + 1) α E x = 0)
      (hy : (G.map _ (S.map f) x.1, G.map _ (T.map f) x.2) = G.coneD (n + 1) α E' y) :
      ∃ w v, G.coneD (n + 1) α E w = x ∧
        (G.map _ (S.map f) w.1, G.map _ (T.map f) w.2) - G.coneD n α E' v = y := by
    have hx₂ : G.map _ (α.app E) x.1 - G.d _ _ x.2 = 0 := congrArg Prod.snd hx
    have hy₂ : G.map _ (T.map f) x.2 = G.map _ (α.app E') y.1 - G.d _ _ y.2 := congrArg Prod.snd hy
    obtain ⟨w, v, hw, hv⟩ := h x.1 y.1 (congrArg Prod.fst hx) (congrArg Prod.fst hy)
    obtain ⟨w', v', hw', hv'⟩ := h' (G.map _ (α.app E) w - x.2) (G.map _ (α.app E') v + y.2)
      (by rw [map_sub, G.d_map, hw, hx₂]) (by
        rw [map_sub, hy₂, ← G.map_comp, ← α.naturality, G.map_comp, map_add, G.d_map, ← hv, map_sub]
        abel)
    refine ⟨(w, w'), (v, -v'), Prod.ext hw ?_, Prod.ext hv ?_⟩
    · change G.map _ (α.app E) w - G.d _ _ w' = x.2
      rw [hw', sub_sub_cancel]
    · change G.map _ (T.map f) w' - (G.map _ (α.app E') v - G.d _ _ (-v')) = y.2
      rw [map_neg, sub_neg_eq_add, ← sub_sub, sub_right_comm, hv', add_sub_cancel_left]
  exact key

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {V : Type u}
  [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] [Algebra k V]
  {N : ℕ} (hN : (N : k) ≠ 0) {C C' : Type u} [CommRing C] [Algebra V C] [CommRing C'] [Algebra V C']
  (hC : IsLocallyEtaleOverLine V C) [Algebra.Etale V C']
  (α : tensorRight (CommAlgCat.of V C) ⟶ tensorRight (CommAlgCat.of V C'))

omit [IsAlgClosed k] [IsDomain V] [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] in
/-- The order of the factors does not matter. -/
theorem isTorsionEquiv_map_includeLeft (B K : Type u) [CommRing B] [Algebra V B] [CommRing K]
    [Algebra V K] (h : (J.restrictScalars V).IsTorsionEquiv N
      (includeLeft : C ⊗[V] B →ₐ[V] (C ⊗[V] B) ⊗[V] K)) :
    (J.restrictScalars V).IsTorsionEquiv N
      (Algebra.TensorProduct.map (includeLeft : B →ₐ[V] B ⊗[V] K) (.id V C)) := by
  let e : (C ⊗[V] B) ⊗[V] K ≃ₐ[V] (B ⊗[V] K) ⊗[V] C :=
    (Algebra.TensorProduct.assoc V V V C B K).trans (Algebra.TensorProduct.comm V C (B ⊗[V] K))
  exact h.of_algEquiv (Algebra.TensorProduct.comm V C B) e (by ext <;> simp [e])

include hN hC in
/-- The mapping cones do not change from `B` to `B ⊗ K`. -/
theorem isEquivAt_cone_tensorRight (B : Type u) [CommRing B] [Algebra V B]
    [Algebra.WeaklyEtale V B] (n : ℤ) :
    (((J.restrictScalars V).torsionComplex N).cone α).IsEquivAt n
      (CommAlgCat.ofHom (includeLeft : B →ₐ[V] B ⊗[V] FractionRing V)) := by
  have h₁ := isTorsionEquiv_map_includeLeft J B (FractionRing V)
    (isTorsionEquiv_of_isLocallyEtaleOverLine J hN B hC)
  have h₂ := isTorsionEquiv_map_includeLeft J B (FractionRing V)
    (isTorsionEquiv_of_etale J hN (C := C') B)
  exact isEquivAt_cone α (FlasqueComplex.isTorsionEquiv_iff.1 h₁ _)
    (FlasqueComplex.isTorsionEquiv_iff.1 h₂ _)

end ComparisonTheorems.GeometricCanonicalBasis
