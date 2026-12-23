import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.PathHom

/-!
# Homotopy fibre products over a product

A homotopy fibre product over a product `B × Z` can be taken in two steps: first over `Z`, and then
over `B`.

## Main definitions

* `HigherCat.hoPullbackTwoSteps`: the isomorphism, for simplicial sets.
* `HigherCat.hoPullbackFunctorTwoSteps`: the same for diagrams of simplicial sets.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

/-- The first components of a family of paths in a product. -/
theorem pathSpace.pair_map_fst {P A B : SSet.{u}} (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (fst A B) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_fst]

/-- The second components of a family of paths in a product. -/
theorem pathSpace.pair_map_snd {P A B : SSet.{u}} (p : P ⟶ pathSpace A) (q : P ⟶ pathSpace B) :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (snd A B) = q := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_snd]

/-- Families of paths in a product are determined by their components. -/
theorem pathSpace.hom_ext_pair {P A B : SSet.{u}} {p q : P ⟶ pathSpace (A ⊗ B)}
    (h₁ : p ≫ (ihom Δ[1]).map (fst A B) = q ≫ (ihom Δ[1]).map (fst A B))
    (h₂ : p ≫ (ihom Δ[1]).map (snd A B) = q ≫ (ihom Δ[1]).map (snd A B)) : p = q := by
  apply MonoidalClosed.uncurry_injective
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← MonoidalClosed.uncurry_natural_right, h₁, MonoidalClosed.uncurry_natural_right]
  · rw [← MonoidalClosed.uncurry_natural_right, h₂, MonoidalClosed.uncurry_natural_right]

section Sets

variable {A B Z U V : SSet.{u}} (t : A ⟶ B) (v : A ⟶ Z) (y : V ⟶ B) (x : U ⟶ Z)

/-- A homotopy fibre product over a product can be taken in two steps. -/
def hoPullbackTwoSteps :
    hoPullback (hoPullback.fst v x ≫ t) y ≅ hoPullback (lift t v) (y ⊗ₘ x) where
  hom := hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst _ _)
    (lift (hoPullback.snd _ _) (hoPullback.fst _ _ ≫ hoPullback.snd _ _))
    (pathSpace.pair (hoPullback.path _ _) (hoPullback.fst _ _ ≫ hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, comp_lift, ← hoPullback.condition₀ _ y, Category.assoc, Category.assoc,
        Category.assoc, ← hoPullback.condition₀ v x])
    (by
      rw [pathSpace.pair_ev, lift_map, Category.assoc, Category.assoc, hoPullback.condition₁,
        hoPullback.condition₁])
  inv := hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _ ≫ snd _ _)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd _ _))
      (by rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₀,
            Category.assoc, lift_snd])
      (by rw [Category.assoc, Category.assoc, pathSpace.map_ev,
            ← Category.assoc (hoPullback.path _ _), ← hoPullback.condition₁, Category.assoc,
            tensorHom_snd]))
    (hoPullback.snd _ _ ≫ fst _ _) (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst _ _))
    (by rw [← Category.assoc, hoPullback.mk_fst, Category.assoc, pathSpace.map_ev,
          ← Category.assoc, ← hoPullback.condition₀, Category.assoc, lift_fst])
    (by rw [Category.assoc, Category.assoc, pathSpace.map_ev,
          ← Category.assoc (hoPullback.path _ _), ← hoPullback.condition₁, Category.assoc,
          tensorHom_fst])
  hom_inv_id := by
    refine hoPullback.hom_ext (hoPullback.hom_ext ?_ ?_ ?_) ?_ ?_
    · simp
    · simp
    · simp only [Category.assoc, hoPullback.mk_fst, hoPullback.mk_path, hoPullback.mk_path_assoc]
      exact (pathSpace.pair_map_snd _ _).trans (by simp)
    · simp
    · simpa using pathSpace.pair_map_fst _ _
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp
    · ext : 1 <;> simp
    · rw [Category.assoc, hoPullback.mk_path, pathSpace.comp_pair, Category.id_comp]
      refine pathSpace.hom_ext_pair ?_ ?_
      · rw [pathSpace.pair_map_fst]
        simp
      · rw [pathSpace.pair_map_snd]
        simp

variable {t v y x} in
/-- The isomorphism is natural. -/
theorem map_hoPullbackTwoSteps {A' B' Z' U' V' : SSet.{u}} {t' : A' ⟶ B'} {v' : A' ⟶ Z'}
    {y' : V' ⟶ B'} {x' : U' ⟶ Z'} {α : A ⟶ A'} {β : B ⟶ B'} {ζ : Z ⟶ Z'} {μ : U ⟶ U'}
    {ν : V ⟶ V'} (ht : t ≫ β = α ≫ t') (hv : v ≫ ζ = α ≫ v') (hy : y ≫ β = ν ≫ y')
    (hx : x ≫ ζ = μ ≫ x') :
    hoPullback.map (hoPullback.map α μ ζ hv hx) ν β
        (by rw [Category.assoc, ht, hoPullback.map_fst_assoc]) hy ≫
          (hoPullbackTwoSteps t' v' y' x').hom =
      (hoPullbackTwoSteps t v y x).hom ≫ hoPullback.map α (ν ⊗ₘ μ) (β ⊗ₘ ζ)
        (by rw [lift_map, comp_lift, ht, hv]) (by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hy, hx]) := by
  refine hoPullback.hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    (pathSpace.hom_ext_pair ?_ ?_)
  · simp [hoPullbackTwoSteps]
  · simp [hoPullbackTwoSteps]
  · simp [hoPullbackTwoSteps]
  · simp only [hoPullbackTwoSteps, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc, pathSpace.pair_map_fst, ← Functor.map_comp, tensorHom_fst]
    rw [Functor.map_comp, ← Category.assoc, pathSpace.pair_map_fst]
  · simp only [hoPullbackTwoSteps, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc, pathSpace.pair_map_snd, ← Functor.map_comp, tensorHom_snd,
      hoPullback.map_fst_assoc]
    rw [Functor.map_comp, ← Category.assoc (pathSpace.pair _ _), pathSpace.pair_map_snd,
      Category.assoc]

end Sets

variable {J : Type*} [Category* J] {A B Z U V : J ⥤ SSet.{u}} (t : A ⟶ B) (v : A ⟶ Z) (y : V ⟶ B)
  (x : U ⟶ Z)

/-- A levelwise homotopy fibre product over a product can be taken in two steps. -/
def hoPullbackFunctorTwoSteps : hoPullbackFunctor (hoPullbackFunctor.fst v x ≫ t) y ≅
    hoPullbackFunctor (lift t v) (y ⊗ₘ x) :=
  NatIso.ofComponents (fun j ↦ hoPullbackTwoSteps (t.app j) (v.app j) (y.app j) (x.app j))
    fun f ↦ map_hoPullbackTwoSteps (t.naturality f).symm (v.naturality f).symm
      (y.naturality f).symm (x.naturality f).symm

end HigherCat
