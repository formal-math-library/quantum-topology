import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLDuality.TerminalArrow
import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# Families of functors as simplices of simplicial sets of maps

A family `F : C ⊗ Δ[n] ⟶ D` is a simplex of the simplicial set of maps.  It lies in the core
exactly when it inverts the edges of the simplex, and in a full subcomplex exactly when its
members at the vertices do.

## Main results

* `InfinityCat.map_funSimplex`, `InfinityCat.funSimplex_mem_core_iff`,
  `InfinityCat.funSimplex_mem_fullSubcomplex_iff`, `InfinityCat.funSimplex_mem_inf_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

open TwoCells (funSimplex)

variable {C D : SSet.{u}} {n m : ℕ}

/-- Operators act on the simplex of a family by restricting the parameter. -/
theorem map_funSimplex (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (F : C ⊗ Δ[n] ⟶ D) :
    (sHom C D).map φ.op (funSimplex F) = funSimplex ((C ◁ SSet.stdSimplex.map φ) ≫ F) := by
  apply Functor.functorHom_ext
  intro d f
  rfl

/-- The simplex of a family corresponds to the transposed map. -/
theorem funSimplex_eq_transpose (F : C ⊗ Δ[n] ⟶ D) :
    funSimplex F = SSet.yonedaEquiv (MonoidalClosed.curry F) :=
  (SSet.yonedaEquiv.apply_symm_apply _).symm.trans (congrArg SSet.yonedaEquiv
    ((MonoidalClosed.curry_uncurry _).symm.trans
      (congrArg MonoidalClosed.curry (uncurry_yonedaEquiv_symm_funSimplex F))))

/-- A map is the simplex of its constant family. -/
theorem homEquiv'_eq_funSimplex (f : C ⟶ D) :
    homEquiv' C D f = funSimplex (fst C Δ[0] ≫ f) := by
  apply Functor.functorHom_ext
  intro d g
  rfl

/-- The map of a vertex of the simplex of a family is the member at the vertex. -/
theorem symm_homEquiv'_map_funSimplex (v : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌) (F : C ⊗ Δ[n] ⟶ D) :
    (homEquiv' C D).symm ((sHom C D).map v.op (funSimplex F)) =
      memberAt F (SSet.stdSimplex.objEquiv.symm v) := by
  rw [Equiv.symm_apply_eq, map_funSimplex, homEquiv'_eq_funSimplex]
  refine congrArg funSimplex ?_
  rw [memberAt, ← Category.assoc]
  refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · ext ⟨⟨q⟩⟩ ⟨x, t⟩ i
    exact congrArg (fun j => (v.toOrderHom j).val) (Subsingleton.elim (α := Fin 1) _ _)

/-- The simplex of a family inverts its edges in the simplicial set of maps exactly when it inverts
the edges of the simplex pointwise. -/
theorem funSimplex_mem_core_iff [Quasicategory D] (F : C ⊗ Δ[n] ⟶ D) :
    funSimplex F ∈ (core (sHom C D)).obj (op ⦋n⦌) ↔ IsInvertibleFamily F := by
  have hval : ∀ (c : C _⦋0⦌) (e : (Δ[n] : SSet.{u}) _⦋1⦌),
      SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫
        (C ◁ SSet.stdSimplex.map (SSet.stdSimplex.objEquiv e)) ≫ F) =
        F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, e) := fun c e => by
    refine congrArg (fun y => F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, y)) ?_
    exact (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp
      (SSet.stdSimplex.objEquiv e))).trans
      (Equiv.symm_apply_apply _ _)
  refine ⟨fun h c e => ?_, fun h φ => ?_⟩
  · let ev : (ihom C).obj D ⟶ D :=
      lift (SSet.const c) (𝟙 _) ≫ (ihom.ev C).app D
    refine cast (congrArg D.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_app ev (e := (sHom C D).map
        (SSet.stdSimplex.objEquiv e).op (funSimplex F))
        ⟨((h (SSet.stdSimplex.objEquiv e)).nonempty_invStruct.some).ofEq rfl⟩)
    rw [map_funSimplex, funSimplex_eq_transpose]
    refine (SSet.yonedaEquiv_comp _ ev).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv ?_)
      (hval c e))
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      ← Category.id_comp (MonoidalClosed.curry _), ← lift_whiskerLeft, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  · refine isInvertibleEdge_of_edge_eq (X := (ihom C).obj D)
      (f := Edge.mk' (SSet.yonedaEquiv (MonoidalClosed.curry ((C ◁ SSet.stdSimplex.map φ) ≫ F))))
      ((funSimplex_eq_transpose _).symm.trans (map_funSimplex φ F).symm) ?_
    obtain ⟨I⟩ := isInvertibleEdge_curry_of_components (C := D)
      ((C ◁ SSet.stdSimplex.map φ) ≫ F) fun c => by
        have hv := hval c (SSet.stdSimplex.objEquiv.symm φ)
        rw [Equiv.apply_symm_apply] at hv
        exact hv ▸ h c (SSet.stdSimplex.objEquiv.symm φ)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The simplex of a family lies in the full subcomplex on some maps exactly when the members of
the family are among them. -/
theorem funSimplex_mem_fullSubcomplex_iff (P : (C ⟶ D) → Prop) (F : C ⊗ Δ[n] ⟶ D) :
    funSimplex F ∈ (fullSubcomplex (sHom C D) {v | P ((homEquiv' C D).symm v)}).obj (op ⦋n⦌) ↔
      ∀ k, P (memberAt F k) := by
  refine ⟨fun h k => ?_, fun h v => ?_⟩
  · have hk := h (SSet.stdSimplex.objEquiv k)
    rw [Set.mem_ofPred_eq, symm_homEquiv'_map_funSimplex, Equiv.symm_apply_apply] at hk
    exact hk
  · change P _
    rw [symm_homEquiv'_map_funSimplex]
    exact h _

/-- The simplices of a union of components of the core are the families with invertible edges
whose members lie in the components. -/
theorem funSimplex_mem_inf_iff [Quasicategory D] (P : (C ⟶ D) → Prop) (F : C ⊗ Δ[n] ⟶ D) :
    funSimplex F ∈ (core (sHom C D) ⊓
      fullSubcomplex (sHom C D) {v | P ((homEquiv' C D).symm v)}).obj (op ⦋n⦌) ↔
      IsInvertibleFamily F ∧ ∀ k, P (memberAt F k) :=
  (and_congr (funSimplex_mem_core_iff F) (funSimplex_mem_fullSubcomplex_iff P F))

end InfinityCat
