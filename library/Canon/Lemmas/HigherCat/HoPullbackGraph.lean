import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackTwoSteps

/-!
# Homotopy fibre products with a graph

Let `f : A ⟶ Z` and `g : B ⟶ Z` be maps of simplicial sets and `e : B ⟶ M` a further map.  A point
of the homotopy fibre product of `f × 𝟙 : A × M ⟶ Z × M` and `(g, e) : B ⟶ Z × M` is a point of that
of `f` and `g`, together with a point of `M` and a path from it to the value of `e`.  These data
shrink along the path, so forgetting them is a weak homotopy equivalence.  No fibrancy is needed.

## Main definitions and results

* `HigherCat.forgetGraph f g e`: forgetting the additional data.
* `HigherCat.isWeakEquivalence_forgetGraph`: it is a weak homotopy equivalence.
* `HigherCat.lift_forgetGraph`, `HigherCat.map_forgetGraph`: it commutes with comparison maps and
  with the maps of homotopy fibre products.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

variable {A B Z M : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z) (e : B ⟶ M)

/-- Forgetting the point of `M` and the path from it to the value of `e`. -/
def forgetGraph : hoPullback (f ⊗ₘ 𝟙 M) (lift g e) ⟶ hoPullback f g :=
  hoPullback.map (fst A M) (𝟙 B) (fst Z M) (tensorHom_fst _ _)
    ((lift_fst _ _).trans (Category.id_comp _).symm)

/-- A point with the additional data is a point of the homotopy fibre product of `f` and `g`, a
point of `M` and a path from it to the value of `e`. -/
def hoPullbackGraph : hoPullback (f ⊗ₘ 𝟙 M) (lift g e) ≅
    hoPullback (𝟙 M) (hoPullback.snd f g ≫ e) where
  hom := hoPullback.mk (hoPullback.fst _ _ ≫ snd A M) (forgetGraph f g e)
    (hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd Z M))
    (by
      rw [Category.assoc (hoPullback.path _ _), pathSpace.map_ev, ← hoPullback.condition₀_assoc]
      simp)
    (by
      rw [Category.assoc (hoPullback.path _ _), pathSpace.map_ev, ← hoPullback.condition₁_assoc]
      simp [forgetGraph])
  inv := hoPullback.mk (lift (hoPullback.snd _ _ ≫ hoPullback.fst f g) (hoPullback.fst _ _))
    (hoPullback.snd _ _ ≫ hoPullback.snd f g)
    (pathSpace.pair (hoPullback.snd _ _ ≫ hoPullback.path f g) (hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, lift_map, Category.assoc, Category.assoc, hoPullback.condition₀ f g,
        hoPullback.condition₀])
    (by
      rw [pathSpace.pair_ev, comp_lift, Category.assoc, Category.assoc, Category.assoc,
        ← hoPullback.condition₁ f g, ← hoPullback.condition₁])
  hom_inv_id := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · ext : 1 <;> simp [forgetGraph]
    · simp [forgetGraph]
    · rw [Category.assoc, hoPullback.mk_path, pathSpace.comp_pair]
      refine pathSpace.hom_ext_pair ?_ ?_
      · rw [pathSpace.pair_map_fst]
        simp [forgetGraph]
      · rw [pathSpace.pair_map_snd]
        simp
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ (hoPullback.hom_ext ?_ ?_ ?_) ?_
    · simp
    · simp [forgetGraph]
    · simp [forgetGraph]
    · simpa [forgetGraph] using pathSpace.pair_map_fst _ _
    · simpa using pathSpace.pair_map_snd _ _

/-- The point of the homotopy fibre product of `f` and `g`. -/
theorem hoPullbackGraph_hom_snd :
    (hoPullbackGraph f g e).hom ≫ hoPullback.snd _ _ = forgetGraph f g e := by
  simp only [hoPullbackGraph, hoPullback.mk_snd]

/-- Forgetting the point of `M` and the path from it to the value of `e` is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_forgetGraph : IsWeakEquivalence (forgetGraph f g e) :=
  hoPullbackGraph_hom_snd f g e ▸
    (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_hoPullback_snd_of_isIso _ _)

variable {f g e}

/-- The comparison map of a commuting square, without the point of `M` and the path. -/
theorem lift_forgetGraph {W : SSet.{u}} {a : W ⟶ A} {m : W ⟶ M} {b : W ⟶ B}
    (w : lift a m ≫ (f ⊗ₘ 𝟙 M) = b ≫ lift g e) (w' : a ≫ f = b ≫ g) :
    hoPullback.lift w ≫ forgetGraph f g e = hoPullback.lift w' :=
  hoPullback.lift_map _ _ _ _ _ _

/-- Forgetting the point of `M` and the path commutes with maps of homotopy fibre products. -/
theorem map_forgetGraph {A' B' Z' M' : SSet.{u}} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'} {e' : B' ⟶ M'}
    {α : A ⟶ A'} {β : B ⟶ B'} {ζ : Z ⟶ Z'} {μ : M ⟶ M'} (hf : f ≫ ζ = α ≫ f')
    (hg : g ≫ ζ = β ≫ g') (hf' : (f ⊗ₘ 𝟙 M) ≫ (ζ ⊗ₘ μ) = (α ⊗ₘ μ) ≫ (f' ⊗ₘ 𝟙 M'))
    (hg' : lift g e ≫ (ζ ⊗ₘ μ) = β ≫ lift g' e') :
    hoPullback.map (α ⊗ₘ μ) β (ζ ⊗ₘ μ) hf' hg' ≫ forgetGraph f' g' e' =
      forgetGraph f g e ≫ hoPullback.map α β ζ hf hg := by
  simp only [forgetGraph, hoPullback.map_comp, tensorHom_fst, Category.comp_id, Category.id_comp]

end HigherCat
