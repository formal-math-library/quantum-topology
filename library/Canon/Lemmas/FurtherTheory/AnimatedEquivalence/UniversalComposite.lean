import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows from relatively initial objects

An arrow `m ⟶ G d` that is universal for `G` stays universal after a functor `q` when `m` is
initial over `q`.

## Main results

* `InfinityCat.IsUniversalArrow.map_of_isInitialOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D M S : SSet.{u}} [Quasicategory D] [Quasicategory M] [Quasicategory S]

/-- **A universal arrow out of an object initial over `q` is universal after `q`.** -/
theorem IsUniversalArrow.map_of_isInitialOver {G : D ⟶ M} {q : M ⟶ S} {m : M _⦋0⦌}
    (hm : IsInitialOver q m) {d : D _⦋0⦌} {η : Edge m (G.app _ d)} (hη : IsUniversalArrow G η)
    (e : Edge (q.app _ m) ((G ≫ q).app _ d)) (he : e.edge = q.app _ η.edge) :
    IsUniversalArrow (G ≫ q) e := by
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  let v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  let A : (∂Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex v
  have hA : ∀ {X : SSet.{u}} (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
      A.ι ≫ f = SSet.const (f.app _ v) := by
    intro X f
    ext k ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    exact (NatTrans.naturality_apply f g.op v).trans
      (congrArg (fun φ : k.unop ⟶ ⦋0⦌ => X.map φ.op (f.app _ v))
        (SimplexCategory.isTerminalZero.hom_ext g (SimplexCategory.const _ _ 0)))
  have hAσ : A.ι ≫ σ = SSet.const (underObjects.ofEdge e) := (hA σ).trans (by rw [hσ])
  have hb : A.ι ≫ σ ≫ underObjects.base _ _ = SSet.const d := by
    rw [← Category.assoc, hAσ, const_comp, underObjects.base_ofEdge]
  obtain ⟨F, hFA, hF₀, hF₁, hFq⟩ := IsInitialOver.exists_cylinder_lift (π := q) A
    (snd _ Δ[1] ≫ SSet.yonedaEquiv.symm η.edge) (g₀ := SSet.const m)
    (g₁ := (σ ≫ underObjects.base _ _) ≫ G) ((ι₀_snd_edge η _).trans (comp_const _ _).symm)
    ((ι₁_snd_edge η _).trans (by rw [← Category.assoc, hb, const_comp]))
    (underObjects.homotopy σ)
    (by rw [← underObjects.homotopy_comp, hAσ, underObjects.homotopy_const_ofEdge, he,
      Category.assoc, SSet.yonedaEquiv_symm_comp])
    (by rw [(underObjects.homotopy_ends σ).1, const_comp])
    (by rw [(underObjects.homotopy_ends σ).2, Category.assoc])
    fun k c _ => by rwa [const_app_vertex]
  let τ : (∂Δ[n + 1] : SSet.{u}) ⟶ underObjects G m :=
    underObjects.mk (σ ≫ underObjects.base _ _) F hF₀ hF₁
  have hτ : A.ι ≫ τ = SSet.const (underObjects.ofEdge η) := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hb, const_comp, underObjects.base_ofEdge]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hFA,
        underObjects.homotopy_const_ofEdge]
  obtain ⟨ρ, hρ⟩ := underObjects.isStronglyInitial_of_isUniversalArrow hη n τ
    ((congrArg (fun φ => φ.app _ ⟨v, Subcomplex.mem_ofSimplex_obj v⟩) hτ).trans
      (const_app_vertex _ _))
  refine ⟨underObjects.mk (ρ ≫ underObjects.base _ _) (underObjects.homotopy ρ ≫ q)
    (by rw [← Category.assoc, (underObjects.homotopy_ends ρ).1, const_comp])
    (by rw [← Category.assoc, (underObjects.homotopy_ends ρ).2, Category.assoc]),
    underObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, underObjects.mk_base, ← Category.assoc, hρ, underObjects.mk_base]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, ← Category.assoc,
      ← underObjects.homotopy_comp, hρ, underObjects.homotopy_mk, hFq]

end InfinityCat
