import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.PathHom

/-!
# Homotopy fibres in stages

The homotopy fibre of a pair of maps `s : A ⟶ Z` and `t : A ⟶ B` over a pair of points can be taken
in two stages: first the homotopy fibre of `s`, then that of the map which `t` induces on it.

* `Published2.SegalSpace.fiberInStages`: the isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Published2.SegalSpace

variable {P A B Z : SSet.{u}}

/-- The first component of a pair of paths. -/
theorem pair_fst (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (fst A B) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_fst]

/-- The second component of a pair of paths. -/
theorem pair_snd (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (snd A B) = q := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_snd]

/-- A path in a product is the pair of its components. -/
theorem pair_eta (p : P ⟶ pathSpace (A ⊗ B)) :
    pathSpace.pair (p ≫ (ihom Δ[1]).map (fst A B)) (p ≫ (ihom Δ[1]).map (snd A B)) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right, ← comp_lift, lift_fst_snd, Category.comp_id]

variable {s : A ⟶ Z} {t t' : A ⟶ B} (h : t = t') (x : Δ[0] ⟶ Z) (y : Δ[0] ⟶ B)

/-- The homotopy fibre of a pair of maps, taken in two stages: a point of `A` and its two paths. -/
noncomputable def fiberInStages :
    hoPullback (hoPullback.fst s x ≫ t) y ≅ hoPullback (lift s t') (lift x y) where
  hom := hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst _ _) (hoPullback.snd _ _)
    (pathSpace.pair (hoPullback.fst _ _ ≫ hoPullback.path _ _) (hoPullback.path _ _))
    (by rw [pathSpace.pair_ev, comp_lift, Category.assoc, Category.assoc, Category.assoc, ← h,
      hoPullback.condition₀, ← hoPullback.condition₀ _ y])
    (by
      rw [pathSpace.pair_ev, comp_lift, Category.assoc, ← hoPullback.condition₁,
        ← hoPullback.condition₁, ← Category.assoc,
        SSet.stdSimplex.ext₀ (f := _ ≫ hoPullback.snd s x)])
  inv := hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _))
      (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₀,
            Category.assoc, lift_fst])
      (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
            Category.assoc, lift_fst]))
    (hoPullback.snd _ _) (hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd _ _))
    (by rw [← Category.assoc, hoPullback.mk_fst, Category.assoc, pathSpace.map_ev,
          ← Category.assoc, ← hoPullback.condition₀, Category.assoc, lift_snd, h])
    (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
          Category.assoc, lift_snd])
  hom_inv_id := by
    refine hoPullback.hom_ext (hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_)
      SSet.stdSimplex.ext₀ ?_
    · simp
    · simp only [Category.assoc, hoPullback.mk_fst, hoPullback.mk_path, hoPullback.mk_path_assoc]
      exact (pair_fst _ _).trans (Category.id_comp _).symm
    · simpa using pair_snd _ _
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_
    · simp
    · rw [Category.assoc, hoPullback.mk_path, pathSpace.comp_pair, ← Category.assoc,
        hoPullback.mk_fst, hoPullback.mk_path, hoPullback.mk_path, pair_eta, Category.id_comp]

/-- The isomorphism keeps the point of `A`. -/
theorem fiberInStages_hom_fst : (fiberInStages h x y).hom ≫ hoPullback.fst _ _ =
    hoPullback.fst _ _ ≫ hoPullback.fst s x := by
  rw [fiberInStages, hoPullback.mk_fst]

/-- The isomorphism pairs the two paths. -/
theorem fiberInStages_hom_path : (fiberInStages h x y).hom ≫ hoPullback.path _ _ =
    pathSpace.pair (hoPullback.fst _ _ ≫ hoPullback.path s x) (hoPullback.path _ _) := by
  rw [fiberInStages, hoPullback.mk_path]

variable {x y} in
/-- The isomorphism sends constant paths to a constant path. -/
theorem lift_fiberInStages_hom {a : P ⟶ A} {b b' : P ⟶ Δ[0]} (h₀ : a ≫ s = b ≫ x)
    (h₁ : hoPullback.lift h₀ ≫ hoPullback.fst s x ≫ t = b' ≫ y)
    (h₂ : a ≫ lift s t' = b ≫ lift x y) :
    hoPullback.lift h₁ ≫ (fiberInStages h x y).hom = hoPullback.lift h₂ := by
  refine hoPullback.hom_ext ?_ SSet.stdSimplex.ext₀ ?_
  · rw [Category.assoc, fiberInStages_hom_fst, hoPullback.lift_fst_assoc, hoPullback.lift_fst,
      hoPullback.lift_fst]
  · rw [Category.assoc, fiberInStages_hom_path, pathSpace.comp_pair, hoPullback.lift_path,
      hoPullback.lift_path, hoPullback.lift_fst_assoc, hoPullback.lift_path, ← Category.assoc a,
      ← Category.assoc (hoPullback.lift h₀), pathSpace.pair_const, ← Category.assoc a, comp_lift,
      ← h, hoPullback.lift_fst_assoc]

end Published2.SegalSpace
