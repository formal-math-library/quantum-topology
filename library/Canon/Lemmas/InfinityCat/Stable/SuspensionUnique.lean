import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.InfinityCat.Stable.TruncationArrow

/-!
# Suspensions are unique

Two suspensions of one object of a quasicategory are isomorphic in the homotopy category: the
upper edges of their squares differ by an invertible homotopy, both ending at zero objects.

## Main results

* `InfinityCat.nonempty_iso_corner_of_squareTop_eq`: null pushout squares with one upper edge.
* `InfinityCat.nonempty_iso_of_isSuspension`: uniqueness of suspensions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- Null pushout squares with the same upper edge have isomorphic last corners. -/
theorem nonempty_iso_corner_of_squareTop_eq {z z' : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C}
    (h : squareTop z 0 = squareTop z' 0)
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hz' : IsZeroVertex C (z'.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hpo' : IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) :
    Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅
      hoObj (z'.app _ (unitSquareVertex 1 1))) := by
  refine nonempty_iso_corner_of_isPushoutSquare hz hz' ?_ hpo hpo'
  have e : (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
      (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app _ (SSet.yonedaEquiv (𝟙 _)) =
        (unitSquareEdge 0 0 1 0).edge :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [← e]
  exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app _ (SSet.yonedaEquiv (𝟙 _))) h.symm

/-- Two arrows from one object into zero objects differ by an invertible homotopy. -/
theorem exists_invertible_homotopy_of_zero_ends (η η' : (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : η'.app _ (stdSimplex.obj₀Equiv.symm 0) = η.app _ (stdSimplex.obj₀Equiv.symm 0))
    (h₁ : IsZeroVertex C (η.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (h₁' : IsZeroVertex C (η'.app _ (stdSimplex.obj₀Equiv.symm 1))) :
    ∃ c : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C, ι₀ ≫ c = η ∧ ι₁ ≫ c = η' ∧
      IsInvertibleTransformation c := by
  let S : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {0}
  let x := η.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hS : ∀ φ : (Δ[1] : SSet.{u}) ⟶ C,
      S.ι ≫ φ = SSet.const (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) := fun φ => by
    refine SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => ?_
    have e : t = (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) :=
      SSet.stdSimplex.ext _ _ fun l => Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ t).1 ht l)
    exact (congrArg (φ.app _) e).trans (NatTrans.naturality_apply φ _ _)
  obtain ⟨c, hc₀, hc₁, hcS⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 h₁'.2).exists_extension_ends
    (S := S) (SSet.const x) η η' (by rw [comp_const, hS])
    (by rw [comp_const, hS]; exact congrArg SSet.const h₀.symm) fun n t ht => by
      refine congrArg (η'.app _) (SSet.stdSimplex.ext _ _ fun l => ?_)
      by_contra hne
      have h0 : SSet.stdSimplex.asOrderHom t (Fin.last n) = 0 :=
        (by decide : ∀ a : Fin 2, ¬ a = 1 → a = 0) _ hne
      exact ht ((stdSimplex.mem_face_iff _ t).2 fun i => Finset.mem_singleton.2
        (le_antisymm (((SSet.stdSimplex.asOrderHom t).monotone (Fin.le_last i)).trans h0.le)
          (Fin.zero_le _)))
  refine ⟨c, hc₀, hc₁, fun k => ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ c = SSet.const x := by
      let v : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}) := SSet.const ⟨stdSimplex.obj₀Equiv.symm 0,
        (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl⟩
      have hv : v ≫ S.ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        refine (const_comp _ _).trans ?_
        rfl
      rw [← hv, ← lift_whiskerRight_assoc, hcS, comp_const]
    rw [e]
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id x)
    rw [Edge.id_edge, Edge.mk'_edge]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => C.map r.op x) (Subsingleton.elim _ _)
  · let w := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ c
    have hw : ∀ (j : Fin 2), w.app _ (stdSimplex.obj₀Equiv.symm j) =
        c.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm j) := fun j =>
      congrArg (c.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
    have hw₀ : IsHomTerminal C (w.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [hw]
      refine (congrArg (IsHomTerminal C) ?_).mpr h₁.2
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 1)) hc₀)
      exact congrArg (c.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
    have hw₁ : IsHomTerminal C (w.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [hw]
      refine (congrArg (IsHomTerminal C) ?_).mpr h₁'.2
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 1)) hc₁)
      exact congrArg (c.app (op ⦋0⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
    refine IsStronglyFinal.isInvertibleEdge ((isStronglyFinal_iff_isHomTerminal _).2 ?_)
      ((isStronglyFinal_iff_isHomTerminal _).2 ?_) _
    · rw [δ_yonedaEquiv_eq_app]
      exact hw₀
    · rw [δ_yonedaEquiv_eq_app]
      exact hw₁

/-- **Suspensions of one object are isomorphic.** -/
theorem nonempty_iso_of_isSuspension {x q q' : C _⦋0⦌} (h : IsSuspension C x q)
    (h' : IsSuspension C x q') : Nonempty (hoObj q ≅ hoObj q') := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨G', hG', hx, rfl⟩ := h'
  obtain ⟨⟨hz, hpo⟩, hr⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  obtain ⟨⟨hz', hpo'⟩, hr'⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG'
  have hval : ∀ (w : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2),
      (squareTop w 0).app _ (stdSimplex.obj₀Equiv.symm i) = w.app _ (unitSquareVertex i 0) :=
    fun w i => congrArg (w.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  obtain ⟨c, hc₀, hc₁, hc⟩ := exists_invertible_homotopy_of_zero_ends
    (squareTop (homOfVertex G) 0) (squareTop (homOfVertex G') 0)
    (by rw [hval, hval]; exact hx) (by rw [hval]; exact hr) (by rw [hval]; exact hr')
  obtain ⟨w, hw, hiso, hpo''⟩ := exists_square_top_eq (homOfVertex G) c hc₀ hc₁ hc
  obtain ⟨i⟩ := hiso (unitSquareVertex 1 1)
  obtain ⟨j⟩ := nonempty_iso_corner_of_squareTop_eq hw
    (isZeroVertex_of_iso (hiso _).some hz) hz' (hpo'' hpo) hpo'
  exact ⟨i ≪≫ j⟩

end InfinityCat
