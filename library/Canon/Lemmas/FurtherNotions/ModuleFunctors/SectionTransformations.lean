import Canon.Lemmas.InfinityCat.LinearConservative

/-!
# Transformations of sections with a property

Let `π : E ⟶ B` be an inner fibration of quasicategories and `m : K ⟶ B` a map.  A transformation of
sections over `m` with a property is invertible if its components are, and families of such sections
are equivalent as soon as the maps of two variables are equivalent over `B`.

## Main results

* `FurtherNotions.isInvertibleEdge_sectionsWith`
* `FurtherNotions.areNaturallyEquivalent_of_uncurry`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat MonoidalClosed

namespace FurtherNotions

variable {K E B X : SSet.{u}} {π : E ⟶ B} {m : K ⟶ B} {P : (K ⟶ E) → Prop}
  [Quasicategory E] [InnerFibration π]

/-- A transformation of sections with a property is invertible if its components are. -/
theorem isInvertibleEdge_sectionsWith {x y : (sectionsWith π m P : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleTransformation
      (uncurry (yonedaEquiv.symm e.edge ≫ (sectionsWith π m P).ι))) : IsInvertibleEdge e := by
  have hcur := he.isInvertibleEdge_curry
  rw [curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hcur
  obtain ⟨I⟩ := hcur
  have hf : IsInvertibleEdge (Edge.mk' (X := (ihom K).obj E) e.edge.1) :=
    isInvertibleEdge_of_edge_eq rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge (q := (ihom K).map π) hf
    (s := homVertexEquiv K _ m) (by
      refine (congrArg (fun φ : (sections π m : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌)
        ⟨e.edge.1, e.edge.2.1⟩) (fibre_ι_comp ((ihom K).map π) (homVertexEquiv K _ m))).trans ?_
      exact const_app_one (A := (sections π m : SSet.{u})) _ _)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_inf_fullSubcomplex e.edge ?_)
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁

/-- **Families of sections with a property are equivalent** as soon as the maps of two variables are
equivalent over the base. -/
theorem areNaturallyEquivalent_of_uncurry {F : Fin 2 → (X ⟶ (sectionsWith π m P : SSet.{u}))}
    (h : AreNaturallyEquivalentOver π (uncurry (F 0 ≫ (sectionsWith π m P).ι))
      (uncurry (F 1 ≫ (sectionsWith π m P).ι))) : AreNaturallyEquivalent (F 0) (F 1) := by
  obtain ⟨Θ, h₀, h₁, hπ, hΘ⟩ := h.exists_invertibleTransformation
  have hend : ∀ j : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ =
      uncurry (F j ≫ (sectionsWith π m P).ι) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have hm : uncurry (F 0 ≫ (sectionsWith π m P).ι) ≫ π = fst K X ≫ m :=
    uncurry_sections_comp (F 0 ≫ Subcomplex.homOfLE inf_le_left)
  obtain ⟨Φ, hΦ⟩ := exists_hom_sectionsWith (π := π) (m := m) (P := P) ((α_ K X Δ[1]).inv ≫ Θ)
    (by rw [Category.assoc, hπ, hm]; simp) (fun v => by
      obtain ⟨x, t⟩ := v
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have e : lift (𝟙 K) (SSet.const (X := K)
          (show (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (x, stdSimplex.obj₀Equiv.symm j))) ≫
            (α_ K X Δ[1]).inv ≫ Θ =
          lift (𝟙 K) (SSet.const x) ≫ uncurry (F j ≫ (sectionsWith π m P).ι) := by
        rw [← hend]
        ext d k
        rfl
      rw [e, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (sectionsWith_vertex ((F j).app _ x)).2)
  have hΦj : ∀ j : Fin 2,
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Φ = F j := fun j => by
    refine (cancel_mono (sectionsWith π m P).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, uncurry_natural_left, hΦ, ← hend]
    ext d k
    rfl
  refine ⟨Φ, hΦj 0, hΦj 1, fun x => isInvertibleEdge_sectionsWith _ fun k => ?_⟩
  refine isInvertibleEdge_of_edge_eq (congrArg yonedaEquiv ?_)
    (hΘ (show (K ⊗ X : SSet.{u}) _⦋0⦌ from (k, x)))
  rw [Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc, uncurry_natural_left, hΦ]
  ext d t
  rfl

end FurtherNotions
