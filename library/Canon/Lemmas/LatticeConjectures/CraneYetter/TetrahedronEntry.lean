/-
The factor of a tetrahedron in a network of families with simple shapes.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleTetrahedra
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronNets

/-!
# The factor of a tetrahedron

In a network on a dual cellulation the vertices of a tetrahedron carry two families, mirrored at
the lower one. If both are morphisms through unitary changes of the bundles, one for each face
and one for the inner edge, then the factor of the tetrahedron is one quantum trace over the
dimension of the new inner label, conjugated at a negative tetrahedron.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.tetEntry_eq_qtrace`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u v w

namespace LatticeConjectures.DualCellulation.Gluing

open Modular Skein.Splittings

noncomputable section

/-- The faces of the incoming pair of a coupon, `3, 1`, or of the outgoing one, `2, 0`. -/
abbrev sidePair (b : Bool) : Fin 4 × Fin 4 := bif b then (3, 1) else (2, 0)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet] {X : Tet ⊕ Tri → T.Obj}

/-- **The factor of a tetrahedron as a quantum trace.** The families `A s` at its two vertices,
the lower one mirrored, are the morphisms `N` of the two pairs of faces. -/
theorem tetEntry_eq_qtrace (K : BundleKernels G.dualMap G.dualBranching X)
    (p p' : Σ l, G.Coupons T l) (σ : Tet)
    (A : ∀ s, SplitFamily (X (.inl σ)) (X (.inr (G.face σ (statePair (G.pos σ) s).1)))
      (X (.inr (G.face σ (statePair (G.pos σ) s).2))))
    (hK : ∀ s, G.vertexKernel K σ s = bif s then (A s).kernel else (A s).mirror.kernel)
    {Z : T.Obj} {P : Fin 4 → T.Obj} {e₀ : X (.inl σ) ≅ Z} (he₀ : IsUnitaryIso e₀)
    {e : ∀ i, X (.inr (G.face σ i)) ≅ P i} (he : ∀ i, IsUnitaryIso (e i))
    (N : ∀ b, Z ⊗ (simpleObj T (p.1 (G.face σ (sidePair b).1)) ⊗
          simpleObj T (p.1 (G.face σ (sidePair b).2))) ⟶
        (P (sidePair b).1 ⊗ simpleObj T (p.1 (G.face σ (sidePair b).1))) ⊗
          (P (sidePair b).2 ⊗ simpleObj T (p.1 (G.face σ (sidePair b).2))))
    (hN : ∀ s, (A s).app (simpleObj T (p.1 (G.face σ (statePair (G.pos σ) s).1)))
          (simpleObj T (p.1 (G.face σ (statePair (G.pos σ) s).2))) ≫
        (((e (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((e (statePair (G.pos σ) s).2).hom ▷ _)) =
      e₀.hom ▷ _ ≫ N (G.pos σ ^^ s))
    (J : ∀ t, Junction T (X (.inr t)))
    (x : ∀ i, (X (.inr (G.face σ i)) ⊗ simpleObj T (p.1 (G.face σ i))).carrier
      (p'.1 (G.face σ i)))
    (hJ : ∀ i, J (G.face σ i) = ⟨p'.1 (G.face σ i), p.1 (G.face σ i), x i⟩) :
    G.tetEntry K p p' σ J =
      (T.qdim (p'.2 σ).1 : ℂ)⁻¹ *
        (let z := qtrace
          (((component (x 3) ≫ (e 3).hom ▷ _) ⊗ₘ (component (x 1) ≫ (e 1).hom ▷ _)) ≫
            adjointHom (N true) ≫ Z ◁ theoryCoupon (p.2 σ) ≫ N false ≫
            (((e 2).inv ▷ _ ≫ coordinate (x 2)) ⊗ₘ ((e 0).inv ▷ _ ≫ coordinate (x 0))) ≫
            theoryCouponDual (p'.2 σ))
        if G.pos σ then z else star z) := by
  simp only [tetEntry, tetState]
  generalize G.vertexKernel K σ = W at hK ⊢
  revert A W hN
  generalize G.pos σ = pos
  intro A hN W hK
  obtain rfl : W = fun s => bif s then (A s).kernel else (A s).mirror.kernel := funext hK
  cases pos
  · have h := (A true).sum_kernelEntry_mirror_eq_star_qtrace (A false) (p.2 σ).2.1 (p.2 σ).2.2
      (p'.2 σ).2.1 (p'.2 σ).2.2 (x 3) (x 1) (x 2) (x 0) he₀ (he 3) (he 1)
      (f₁ := e 2) (f₂ := e 0) (F := adjointHom (N true)) (G := N false)
      ((hN true).trans (by rw [adjointHom_adjointHom]; rfl)) (hN false)
    rw [dif_pos rfl] at h
    simp only [statePair, Bool.bne_false, cond_true, cond_false, hJ, Bool.false_bne,
      Bool.false_eq_true, if_false]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  · have h := (A false).sum_mirror_kernelEntry_eq_qtrace (A true) (p.2 σ).2.1 (p.2 σ).2.2
      (p'.2 σ).2.1 (p'.2 σ).2.2 (x 3) (x 1) (x 2) (x 0) he₀ (he 3) (he 1)
      (f₁ := e 2) (f₂ := e 0) (F := adjointHom (N true)) (G := N false)
      ((hN false).trans (by rw [adjointHom_adjointHom]; rfl)) (hN true)
    rw [dif_pos rfl] at h
    simp only [statePair, Bool.true_bne, Bool.not_false, Bool.not_true, cond_true, cond_false,
      hJ, if_true]
    exact h

end

end LatticeConjectures.DualCellulation.Gluing
