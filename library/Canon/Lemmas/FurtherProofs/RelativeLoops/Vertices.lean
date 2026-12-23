import Canon.Lemmas.FurtherProofs.RelativeLoops.Basic

/-!
# The arrows between two families of objects lie over vertices

## Main results

* `FurtherProofs.RelativeLoops.exists_fibreHom_app_eq`: every vertex of a level of the space of
  arrows between two families of objects is an arrow between the two objects over one vertex of the
  source of the families.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {S : SSet.{u}}

/-- Every arrow from the family `σ` to the family `τ` is an arrow over a vertex. -/
theorem exists_fibreHom_app_eq (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1))))
    (K : (Fin n → SimplexCategory)ᵒᵖ) (v : ((arrowsOver σ τ).obj K) _⦋0⦌) :
    ∃ (s : S _⦋0⦌) (u : ((X.homSpace (σ.app (op ⦋0⦌) s) (τ.app (op ⦋0⦌) s)).obj K) _⦋0⦌),
      ((fibreHom σ τ s rfl rfl).app K).app (op ⦋0⦌) u = v := by
  let f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K
  let g := (lift (family σ) (family τ)).app K
  let v' : Δ[0] ⟶ hoPullback f g := SSet.const v
  let s : S _⦋0⦌ := (hoPullback.snd f g).app (op ⦋0⦌) v
  have hs : v' ≫ hoPullback.snd f g = SSet.const s := SSet.const_comp v _
  let g' := (lift (X.objPoint (σ.app (op ⦋0⦌) s)) (X.objPoint (τ.app (op ⦋0⦌) s))).app K
  have hg : SSet.const s ≫ g = g' := by
    have h := comp_lift ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).map (SSet.const s : Δ[0] ⟶ S))
      (family σ) (family τ)
    rw [← objPoint_eq_const_comp_family, ← objPoint_eq_const_comp_family] at h
    exact congrArg (fun t => t.app K) h
  let u : Δ[0] ⟶ hoPullback f g' := hoPullback.mk (v' ≫ hoPullback.fst f g) (𝟙 _)
    (v' ≫ hoPullback.path f g)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.id_comp, ← hg, ← hs, Category.assoc, Category.assoc, hoPullback.condition₁])
  refine ⟨s, SSet.yonedaEquiv u, ?_⟩
  have hu : u ≫ hoPullback.map (𝟙 _) (SSet.const s) (𝟙 _)
      ((Category.comp_id f).trans (Category.id_comp f).symm) ((Category.comp_id g').trans hg.symm) =
        v' := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, Category.comp_id, hoPullback.mk_fst]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, Category.id_comp, hs]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        CategoryTheory.Functor.map_id, Category.comp_id]
  exact (SSet.yonedaEquiv_comp u _).symm.trans
    ((congrArg SSet.yonedaEquiv hu).trans (SSet.yonedaEquiv_const v))

end FurtherProofs.RelativeLoops
