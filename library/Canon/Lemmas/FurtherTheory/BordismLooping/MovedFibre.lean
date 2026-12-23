import Canon.Lemmas.FurtherTheory.BordismLooping.ContractedBase

/-!
# Homotopies of homotopy fibres

Homotopies of the source and of the target of a map that commute with it, the second of which
keeps a vertex fixed, give a homotopy of the homotopy fibre over this vertex. It is natural, starts
at the identity if the two homotopies do, and ends at a point if they do.

## Main definitions

* `FurtherTheory.pushFibre`: the homotopy of the homotopy fibre.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

section Move

variable {A Z W V : SSet.{u}} (f : A ⟶ Z) (g : Δ[0] ⟶ Z) (H : Δ[1] ⊗ Z ⟶ Z)

/-- The paths of the points of a homotopy fibre, moved along `H`. -/
def movedPath : Δ[1] ⊗ (Δ[1] ⊗ hoPullback f g) ⟶ Z :=
  lift (snd _ _ ≫ fst _ _)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H

/-- The moved path at given times of a given point. -/
theorem comp_movedPath (t s : W ⟶ Δ[1]) (p : W ⟶ hoPullback f g) :
    lift t (lift s p) ≫ movedPath f g H =
      lift s (lift t p ≫ MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H := by
  simp [movedPath, comp_lift_assoc]

variable {f g H} {H' : Δ[1] ⊗ A ⟶ A} (hf : (Δ[1] ◁ f) ≫ H = H' ≫ f)
  (hg : (Δ[1] ◁ g) ≫ H = snd _ _ ≫ g)

omit f g H in
/-- A family of paths at a reparametrised point. -/
theorem lift_comp_uncurry (t : V ⟶ Δ[1]) {W' : SSet.{u}} (q : V ⟶ W') (x : W' ⟶ W)
    (γ : W ⟶ pathSpace Z) : lift t (q ≫ x) ≫ MonoidalClosed.uncurry γ =
      lift t q ≫ MonoidalClosed.uncurry (x ≫ γ) := by
  rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc]

omit f g H in
/-- A family of constant paths, uncurried. -/
theorem uncurry_comp_const (c : W ⟶ Z) :
    MonoidalClosed.uncurry (c ≫ pathSpace.const Z) = snd _ _ ≫ c := by
  rw [MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]

/-- The ends of the moved paths are the moved ends. -/
theorem curry_movedPath_ev (i : Fin 2) :
    MonoidalClosed.curry (movedPath f g H) ≫ pathSpace.ev Z i =
      (Δ[1] ◁ (hoPullback.path f g ≫ pathSpace.ev Z i)) ≫ H := by
  have e : pathSpace.incl (Δ[1] ⊗ hoPullback f g) i =
      lift (vertexMap _ i) (lift (fst _ _) (snd _ _)) := by
    rw [incl_eq_lift, lift_fst_snd]
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, e, comp_movedPath, lift_vertexMap_uncurry]
  congr 1

/-- The points of a homotopy fibre moved along homotopies of the source and the base. -/
def pushFibre : Δ[1] ⊗ hoPullback f g ⟶ hoPullback f g :=
  hoPullback.mk ((Δ[1] ◁ hoPullback.fst f g) ≫ H') (SSet.stdSimplex.isTerminalObj₀.from _)
    (MonoidalClosed.curry (movedPath f g H))
    (by
      rw [curry_movedPath_ev, ← hoPullback.condition₀, whiskerLeft_comp_assoc, hf,
        Category.assoc])
    (by
      rw [curry_movedPath_ev, ← hoPullback.condition₁, whiskerLeft_comp_assoc, hg,
        whiskerLeft_snd_assoc, ← Category.assoc]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The points of the source are moved along the homotopy of the source. -/
theorem pushFibre_fst : pushFibre hf hg ≫ hoPullback.fst f g = (Δ[1] ◁ hoPullback.fst f g) ≫ H' :=
  hoPullback.mk_fst _ _ _ _ _

/-- The paths are moved along the homotopy of the base. -/
theorem pushFibre_path :
    pushFibre hf hg ≫ hoPullback.path f g = MonoidalClosed.curry (movedPath f g H) :=
  hoPullback.mk_path _ _ _ _ _

/-- Moving starts at the identity when the two homotopies do. -/
theorem incl_zero_pushFibre (h₀ : pathSpace.incl A 0 ≫ H' = 𝟙 A)
    (h₀' : pathSpace.incl Z 0 ≫ H = 𝟙 Z) : pathSpace.incl _ 0 ≫ pushFibre hf hg = 𝟙 _ := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pushFibre_fst, reassoc_of% incl_comp_whiskerLeft, h₀, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, pushFibre_path, Category.id_comp]
    refine comp_curry_eq _ ?_
    rw [incl_eq_lift, comp_lift, comp_vertexMap, Category.comp_id, comp_movedPath,
      lift_zero_comp h₀', lift_fst_snd, Category.id_comp]

/-- Moving ends at a point with constant path when the two homotopies do. -/
theorem incl_one_pushFibre {a : Δ[0] ⟶ A}
    (h₁ : pathSpace.incl A 1 ≫ H' = SSet.stdSimplex.isTerminalObj₀.from A ≫ a)
    (h₁' : pathSpace.incl Z 1 ≫ H = SSet.stdSimplex.isTerminalObj₀.from Z ≫ g)
    (w : a ≫ f = 𝟙 _ ≫ g) :
    pathSpace.incl _ 1 ≫ pushFibre hf hg =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ hoPullback.lift w := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pushFibre_fst, reassoc_of% incl_comp_whiskerLeft, h₁, Category.assoc,
      hoPullback.lift_fst, ← Category.assoc]
    congr 1
  · rw [Category.assoc, pushFibre_path, Category.assoc, hoPullback.lift_path]
    refine comp_curry_eq _ ?_
    rw [incl_eq_lift, comp_lift, comp_vertexMap, Category.comp_id, comp_movedPath,
      lift_one_comp h₁' _ (SSet.stdSimplex.isTerminalObj₀.from _)]
    rw [← Category.assoc, ← Category.assoc, MonoidalClosed.uncurry_natural_left, pathSpace.const,
      MonoidalClosed.uncurry_curry, whiskerLeft_snd, Category.assoc, w, Category.id_comp,
      ← Category.assoc]
    congr 1

/-- A fixed point of the source with constant path is a fixed point of the homotopy fibre. -/
theorem whiskerLeft_lift_pushFibre {a : Δ[0] ⟶ A} (ha : (Δ[1] ◁ a) ≫ H' = snd _ _ ≫ a)
    (w : a ≫ f = 𝟙 _ ≫ g) :
    (Δ[1] ◁ hoPullback.lift w) ≫ pushFibre hf hg = snd _ _ ≫ hoPullback.lift w := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pushFibre_fst, ← whiskerLeft_comp_assoc, hoPullback.lift_fst, ha,
      Category.assoc, hoPullback.lift_fst]
  · rw [Category.assoc, pushFibre_path, Category.assoc, hoPullback.lift_path]
    refine comp_curry_eq _ ?_
    have e : lift (fst Δ[1] (Δ[1] ⊗ Δ[0])) (snd _ _ ≫ (Δ[1] ◁ hoPullback.lift w)) =
        lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ hoPullback.lift w)) := by
      ext : 1
      · simp
      · ext : 1 <;> simp
    have hw : hoPullback.lift w ≫ hoPullback.path f g = g ≫ pathSpace.const Z := by
      rw [hoPullback.lift_path, ← Category.assoc, w, Category.id_comp]
    rw [e, comp_movedPath, ← Category.assoc (snd _ _), lift_comp_uncurry, hw, uncurry_comp_const,
      lift_snd_assoc, lift_comp_of_base hg, ← Category.assoc a, w, Category.id_comp,
      ← Category.assoc (snd _ _) g, uncurry_comp_const, Category.assoc]

omit H' in
/-- Moving is natural in the square of the two homotopies. -/
theorem whiskerLeft_map_pushFibre {A' Z' : SSet.{u}} {f' : A' ⟶ Z'} {g' : Δ[0] ⟶ Z'}
    {H₁ : Δ[1] ⊗ A ⟶ A} {H₁' : Δ[1] ⊗ A' ⟶ A'} {H' : Δ[1] ⊗ Z' ⟶ Z'}
    (hf : (Δ[1] ◁ f) ≫ H = H₁ ≫ f) (hf' : (Δ[1] ◁ f') ≫ H' = H₁' ≫ f')
    (hg' : (Δ[1] ◁ g') ≫ H' = snd _ _ ≫ g') (α : A ⟶ A') (β : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (γ : Z ⟶ Z') (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (hα : (Δ[1] ◁ α) ≫ H₁' = H₁ ≫ α) (hγ : (Δ[1] ◁ γ) ≫ H' = H ≫ γ) :
    (Δ[1] ◁ hoPullback.map α β γ h₁ h₂) ≫ pushFibre hf' hg' =
      pushFibre hf hg ≫ hoPullback.map α β γ h₁ h₂ := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pushFibre_fst, ← whiskerLeft_comp_assoc, hoPullback.map_fst,
      whiskerLeft_comp_assoc, hα, Category.assoc, hoPullback.map_fst, ← Category.assoc,
      ← Category.assoc, pushFibre_fst]
  · rw [Category.assoc, pushFibre_path, Category.assoc, hoPullback.map_path, ← Category.assoc,
      pushFibre_path, ← MonoidalClosed.curry_natural_right]
    refine comp_curry_eq _ ?_
    rw [MonoidalClosed.uncurry_curry]
    have e : lift (fst Δ[1] (Δ[1] ⊗ hoPullback f g))
          (snd _ _ ≫ (Δ[1] ◁ hoPullback.map α β γ h₁ h₂)) =
        lift (fst _ _) (lift (snd _ _ ≫ fst _ _)
          ((snd _ _ ≫ snd _ _) ≫ hoPullback.map α β γ h₁ h₂)) := by
      ext : 1
      · simp
      · ext : 1 <;> simp
    rw [e, comp_movedPath, lift_comp_uncurry, hoPullback.map_path,
      MonoidalClosed.uncurry_natural_right, movedPath, Category.assoc, ← hγ, lift_whiskerLeft_assoc,
      Category.assoc]

end Move

end FurtherTheory
