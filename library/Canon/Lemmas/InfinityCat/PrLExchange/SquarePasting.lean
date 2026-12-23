/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.MixedSections.Squares
import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableSquare

/-!
# Pasting right adjointable squares

Let `q` be a coCartesian and Cartesian fibration and let a prism `Δ² × Δ¹` in its base have three
squares, one for each edge of the triangle.  If the squares of the two short edges are right
adjointable, so is that of the long edge.  If those of the first and the long edge are, so is that
of the second edge, as soon as the first edges of enough prisms detect Cartesian edges.

## Main results

* `InfinityCat.isRightAdjointableSquare_of_forall`: one good square for each Cartesian edge.
* `InfinityCat.IsRightAdjointableSquare.paste`
* `InfinityCat.IsRightAdjointableSquare.of_paste`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- Cartesian edges exist when the opposite is a coCartesian fibration. -/
theorem exists_isCartesianEdge_of_op (hq : IsCoCartesianFibration (opFunctor.map q)) (y : X _⦋0⦌)
    (f : S _⦋1⦌) (hf : S.δ 0 f = q.app _ y) :
    ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = f ∧ SSet.IsCartesianEdge q e := by
  obtain ⟨e, h₁, h₂, h₃⟩ := hq.2 (opObjEquiv.symm y) (opObjEquiv.symm f)
    ((op_δ S 1 _).trans (congrArg opObjEquiv.symm hf))
  refine ⟨opObjEquiv e, ?_, congrArg opObjEquiv h₂,
    (isCartesianEdge_iff_isCoCartesianEdge_op _).2 h₃⟩
  exact (congrArg opObjEquiv (op_δ X 1 e)).symm.trans (congrArg opObjEquiv h₁)

/-- The edges of a square in the first direction. -/
theorem yonedaEquiv_ι_comp (σ : Δ[1] ⊗ Δ[1] ⟶ X) (i : Fin 2) :
    SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ) =
      σ.app _ (unitSquareEdge 0 i 1 i (by decide) le_rfl).edge := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (σ.app _) (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl

/-- The edges of a square in the second direction. -/
theorem yonedaEquiv_const_comp (σ : Δ[1] ⊗ Δ[1] ⟶ X) (i : Fin 2) :
    SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ σ) =
      σ.app _ (unitSquareEdge i 0 i 1 le_rfl (by decide)).edge := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (σ.app _) (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  · exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl

/-- **One good square for each Cartesian edge** makes a square right adjointable. -/
theorem isRightAdjointableSquare_of_forall (hq : IsCoCartesianFibration q)
    {τ : Δ[1] ⊗ Δ[1] ⟶ S}
    (h : ∀ g : Δ[1] ⟶ X, g ≫ q = ι₀ ≫ τ → SSet.IsCartesianEdge q (SSet.yonedaEquiv g) →
      ∃ s : Δ[1] ⊗ Δ[1] ⟶ X, s ≫ q = τ ∧ ι₀ ≫ s = g ∧
        (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ s))) ∧
          SSet.IsCartesianEdge q (SSet.yonedaEquiv (ι₁ ≫ s))) :
    IsRightAdjointableSquare q τ := by
  intro σ hσ hc h₁
  obtain ⟨s, hs, hg, hcc, hs₁⟩ := h (ι₀ ≫ σ) (by rw [Category.assoc, hσ]) (hc 0)
  have hx : s.app _ (unitSquareVertex 1 0) = σ.app _ (unitSquareVertex 1 0) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1)
  have h₀ := hc 0
  have h₀' := hc 1
  have hg' : SSet.IsCartesianEdge q (SSet.yonedaEquiv (ι₀ ≫ s)) := by
    rw [hg]
    exact hc 0
  change SSet.IsCartesianEdge q (SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)) at hg'
  change SSet.IsCartesianEdge q (SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s)) at hs₁
  have c₀ := hcc (stdSimplex.obj₀Equiv.symm 0)
  have c₁ := hcc (stdSimplex.obj₀Equiv.symm 1)
  rw [yonedaEquiv_ι_comp] at h₀ h₀' hg' hs₁
  rw [yonedaEquiv_const_comp] at h₁ c₀ c₁ ⊢
  exact hq.isCoCartesianEdge_of_exchange (hs.trans hσ.symm) hx h₀ h₀' h₁ hg' hs₁ c₀ c₁

namespace IsRightAdjointableSquare

variable [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hq' : IsCoCartesianFibration (opFunctor.map q)) {π : Δ[2] ⊗ Δ[1] ⟶ S}
include hq hq'

/-- The edges of a triangle that is pushed forward along a prism stay Cartesian along right
adjointable squares. -/
theorem isCartesianEdge_face (i : Fin 3)
    (h : IsRightAdjointableSquare q (stdSimplex.δ i ▷ Δ[1] ≫ π)) {u : Δ[2] ⊗ Δ[1] ⟶ X}
    (hu : u ≫ q = π)
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u)))
    (h₀ : SSet.IsCartesianEdge q (SSet.yonedaEquiv (stdSimplex.δ i ≫ ι₀ ≫ u))) :
    SSet.IsCartesianEdge q (SSet.yonedaEquiv (stdSimplex.δ i ≫ ι₁ ≫ u)) := by
  rw [← ι₁_comp_assoc]
  refine isCartesianEdge_end hq hq' (s := stdSimplex.δ i ▷ Δ[1] ≫ u) (by rwa [Category.assoc, hu])
    (fun j => ?_) ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [← ι₀_comp_assoc] at h₀
    exact h₀

/-- **Pasting**: the square of the long edge of a prism is right adjointable when those of the
short edges are. -/
theorem paste (h₂ : IsRightAdjointableSquare q (stdSimplex.δ 2 ▷ Δ[1] ≫ π))
    (h₀ : IsRightAdjointableSquare q (stdSimplex.δ 0 ▷ Δ[1] ≫ π)) :
    IsRightAdjointableSquare q (stdSimplex.δ 1 ▷ Δ[1] ≫ π) := by
  refine isRightAdjointableSquare_of_forall hq fun g hg hgc => ?_
  rw [ι₀_comp_assoc] at hg
  have hg' : q.app _ (SSet.yonedaEquiv g) = S.δ 1 (SSet.yonedaEquiv (ι₀ ≫ π)) := by
    rw [← SSet.yonedaEquiv_comp, hg, yonedaEquiv_δ_comp]
  obtain ⟨e, he, heq, hec⟩ := exists_isCartesianEdge_of_op hq' (X.δ 0 (SSet.yonedaEquiv g))
    (S.δ 0 (SSet.yonedaEquiv (ι₀ ≫ π))) (by
      rw [δ_naturality_apply, hg']
      exact (δ_comp_δ_apply (S := S) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl _).symm)
  obtain ⟨t, ht₀, ht₁, ht⟩ := IsCartesianEdge.exists_two_simplex hec (SSet.yonedaEquiv g) he.symm
    (SSet.yonedaEquiv (ι₀ ≫ π)) heq.symm hg'.symm
  obtain ⟨u, hu, hu₀, hc⟩ := hq.exists_coCartesian_homotopy (SSet.yonedaEquiv.symm t) π (by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm t) q, Equiv.apply_symm_apply, ht])
  have face (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ ι₀ ≫ u) = X.δ i t := by
    rw [hu₀, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have k₀ := isCartesianEdge_face hq hq' 0 h₀ hu hc (by rwa [face, ht₀])
  have k₂ := isCartesianEdge_face hq hq' 2 h₂ hu hc (by
    rw [face]
    exact IsCartesianEdge.first_of_triangle hq.1 t (ht₀ ▸ hec) (ht₁ ▸ hgc))
  refine ⟨stdSimplex.δ 1 ▷ Δ[1] ≫ u, by rw [Category.assoc, hu], ?_, fun k => ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective ?_
    rw [ι₀_comp_assoc, face, ht₁]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [yonedaEquiv_δ_comp] at k₀ k₂
    rw [ι₁_comp_assoc, yonedaEquiv_δ_comp]
    exact IsCartesianEdge.long_of_triangle hq.1 _ k₀ k₂

omit π in
/-- **Cancellation**: the square of the second edge of prisms is right adjointable when those of the
other two edges are, if the first edges of the prisms detect Cartesian edges. -/
theorem of_paste {ι : Type*} {τ : Δ[1] ⊗ Δ[1] ⟶ S} (π : ι → (Δ[2] ⊗ Δ[1] ⟶ S))
    (hπ : ∀ i, stdSimplex.δ 0 ▷ Δ[1] ≫ π i = τ)
    (h₂ : ∀ i, IsRightAdjointableSquare q (stdSimplex.δ 2 ▷ Δ[1] ≫ π i))
    (h₁ : ∀ i, IsRightAdjointableSquare q (stdSimplex.δ 1 ▷ Δ[1] ≫ π i))
    (hd : ∀ g : Δ[1] ⟶ X, g ≫ q = ι₁ ≫ τ → (∀ i, ∃ t : X _⦋2⦌,
      q.app _ t = SSet.yonedaEquiv (ι₁ ≫ π i) ∧ X.δ 0 t = SSet.yonedaEquiv g ∧
        SSet.IsCartesianEdge q (X.δ 2 t) ∧ SSet.IsCartesianEdge q (X.δ 1 t)) →
          SSet.IsCartesianEdge q (SSet.yonedaEquiv g)) : IsRightAdjointableSquare q τ := by
  refine isRightAdjointableSquare_of_forall hq fun g hg hgc => ?_
  obtain ⟨s, hs, hs₀, hsc⟩ := hq.exists_coCartesian_homotopy g τ hg.symm
  refine ⟨s, hs, hs₀, hsc, hd _ (by rw [Category.assoc, hs]) fun i => ?_⟩
  have hgi : q.app _ (SSet.yonedaEquiv g) = S.δ 0 (SSet.yonedaEquiv (ι₀ ≫ π i)) := by
    rw [← SSet.yonedaEquiv_comp, hg, ← hπ i, ι₀_comp_assoc, yonedaEquiv_δ_comp]
  obtain ⟨e, he, heq, hec⟩ := exists_isCartesianEdge_of_op hq' (X.δ 1 (SSet.yonedaEquiv g))
    (S.δ 2 (SSet.yonedaEquiv (ι₀ ≫ π i))) (by
      rw [δ_naturality_apply, hgi]
      exact δ_comp_δ_apply (S := S) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) _)
  obtain ⟨t, ht₂, ht₀, ht⟩ : ∃ t : X _⦋2⦌, X.δ 2 t = e ∧ X.δ 0 t = SSet.yonedaEquiv g ∧
      q.app _ t = SSet.yonedaEquiv (ι₀ ≫ π i) :=
    exists_two_simplex_of_innerFibration hq.1 _ _ he _ heq.symm hgi.symm
  have hti : ι₀ ≫ π i = SSet.yonedaEquiv.symm t ≫ q := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm t) q, Equiv.apply_symm_apply, ht]
  have : Mono (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := inferInstance
  obtain ⟨u, hu, hus, hu₀, hc⟩ := hq.exists_coCartesian_homotopy_of_mono
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (SSet.yonedaEquiv.symm t) (π i) s hti
      (by rw [hs, hπ]) (by
        refine SSet.yonedaEquiv.injective ?_
        rw [hs₀, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ht₀]) hsc
  have face (j : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ j ≫ ι₀ ≫ u) = X.δ j t := by
    rw [hu₀, yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have k₂ := isCartesianEdge_face hq hq' 2 (h₂ i) hu hc (by rwa [face, ht₂])
  have k₁ := isCartesianEdge_face hq hq' 1 (h₁ i) hu hc (by
    rw [face]
    exact IsCartesianEdge.long_of_triangle hq.1 t (ht₀ ▸ hgc) (ht₂ ▸ hec))
  rw [yonedaEquiv_δ_comp] at k₁ k₂
  refine ⟨SSet.yonedaEquiv (ι₁ ≫ u), ?_, ?_, k₂, k₁⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hu]
  · rw [← yonedaEquiv_δ_comp, ← ι₁_comp_assoc, hus]

end IsRightAdjointableSquare

end InfinityCat
