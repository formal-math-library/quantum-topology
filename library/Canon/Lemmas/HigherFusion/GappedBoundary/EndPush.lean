/-
Comparisons of endomorphisms along monoidal equivalences.
-/
import Canon.HigherFusion.GappedBoundary.LoopCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Endomorphism comparisons along monoidal equivalences

If comparisons exhibit the monoidal category `B` as the category of endomorphisms of an object
and `H : B ⥤ B'` is a monoidal equivalence, they exhibit `B'` as that category as well, the
realization being followed by `H`.

* `HigherFusion.EndComparisons.push`: the comparisons.
-/

universe u v w v' w'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] (H : B ⥤ B') [H.Monoidal]

omit [MonoidalCategory B] [MonoidalCategory B'] [H.Monoidal] in
/-- A functor applied to a change of name of an edge. -/
theorem edgeCompIso_comp_hom (G : hoCat (Y.homSpace y y) ⥤ B) {a b : SimplexCategory} (φ : b ⟶ a)
    {f : ⦋1⦌ ⟶ b} {c : ⦋1⦌ ⟶ a} (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    (edgeCompIso Y y (G ⋙ H) φ h T).hom = H.map (edgeCompIso Y y G φ h T).hom := by
  simp only [edgeCompIso, eqToIso.hom, eqToHom_map]
  rfl

/-- The comparison of composition, carried along a monoidal functor. -/
def pushTensorIso (G : hoCat (Y.homSpace y y) ⥤ B)
    (τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3))) :
    (edgeFunctor Y y (G ⋙ H) (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y (G ⋙ H) (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B' ≅
      edgeFunctor Y y (G ⋙ H) (SimplexCategory.δ (1 : Fin 3)) :=
  NatIso.ofComponents
    (fun T => Functor.Monoidal.μIso H _ _ ≪≫ H.mapIso (τ.app T))
    fun {T T'} f => by
      have h := congrArg H.map (τ.hom.naturality f)
      simp only [Functor.map_comp] at h
      change (H.map ((edgeFunctor Y y G _).map f) ⊗ₘ H.map ((edgeFunctor Y y G _).map f)) ≫
          μ H _ _ ≫ H.map (τ.hom.app T') =
        (μ H _ _ ≫ H.map (τ.hom.app T)) ≫ H.map ((edgeFunctor Y y G _).map f)
      rw [μ_natural_assoc, Category.assoc]
      exact congrArg (μ H _ _ ≫ ·) h

/-- The carried comparison at a triangle. -/
theorem compositeIsoAt_pushTensorIso (G : hoCat (Y.homSpace y y) ⥤ B)
    (τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3)))
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (compositeIsoAt Y y (G ⋙ H) (pushTensorIso H G τ) φ hp hq hr T).hom =
      μ H ((edgeFunctor Y y G p).obj T) ((edgeFunctor Y y G q).obj T) ≫
        H.map (compositeIsoAt Y y G τ φ hp hq hr T).hom := by
  have e₁ := edgeCompIso_comp_hom H G φ hp T
  have e₂ := edgeCompIso_comp_hom H G φ hq T
  have e₃ : (edgeCompIso Y y (G ⋙ H) φ hr T).inv = H.map (edgeCompIso Y y G φ hr T).inv := by
    simp only [edgeCompIso, eqToIso.inv, eqToHom_map]
    rfl
  simp only [compositeIsoAt, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, e₁, e₂, e₃]
  change (H.map _ ⊗ₘ H.map _) ≫ (μ H _ _ ≫ H.map _) ≫ H.map _ = μ H _ _ ≫ H.map _
  rw [Category.assoc, μ_natural_assoc]
  exact congrArg (μ H _ _ ≫ ·)
    ((congrArg (H.map _ ≫ ·) (H.map_comp _ _).symm).trans (H.map_comp _ _).symm)

/-- The comparison of the unit, carried along a monoidal functor. -/
def pushUnitIso (G : hoCat (Y.homSpace y y) ⥤ B)
    (u : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B) ≅
      edgeFunctor Y y G (SimplexCategory.σ (0 : Fin 1))) :
    (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B') ≅
      edgeFunctor Y y (G ⋙ H) (SimplexCategory.σ (0 : Fin 1)) :=
  NatIso.ofComponents (fun T => Functor.Monoidal.εIso H ≪≫ H.mapIso (u.app T))
    fun {T T'} f => by
      have h := congrArg H.map (u.hom.naturality f)
      simp only [Functor.map_comp, Functor.const_obj_map] at h
      rw [show H.map (𝟙 (𝟙_ B)) = 𝟙 _ from H.map_id _] at h
      change 𝟙 _ ≫ ε H ≫ H.map (u.hom.app T') =
        (ε H ≫ H.map (u.hom.app T)) ≫ H.map ((edgeFunctor Y y G _).map f)
      rw [Category.id_comp, Category.assoc]
      exact congrArg (ε H ≫ ·) ((Category.id_comp _).symm.trans h)

/-- The carried comparison of the unit at a vertex. -/
theorem pushUnitIso_edgeCompIso (G : hoCat (Y.homSpace y y) ⥤ B)
    (u : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B) ≅
      edgeFunctor Y y G (SimplexCategory.σ (0 : Fin 1)))
    {a : SimplexCategory} (ψ : ⦋0⦌ ⟶ a) {c : ⦋1⦌ ⟶ a}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ ψ = c) (T : hoCat (endChainSpace Y y a)) :
    (pushUnitIso H G u).hom.app ((hoCat.map (endChainsMap y ψ)).obj T) ≫
        (edgeCompIso Y y (G ⋙ H) ψ hc T).inv =
      ε H ≫ H.map (u.hom.app ((hoCat.map (endChainsMap y ψ)).obj T) ≫
        (edgeCompIso Y y G ψ hc T).inv) := by
  have e : (edgeCompIso Y y (G ⋙ H) ψ hc T).inv = H.map (edgeCompIso Y y G ψ hc T).inv := by
    simp only [edgeCompIso, eqToIso.inv, eqToHom_map]
    rfl
  rw [e, H.map_comp]
  exact Category.assoc _ _ _

/-- A law of association is carried along a monoidal functor. -/
theorem map_associator_law {a b c d e f : B} (m : b ⊗ c ⟶ d) (n : a ⊗ d ⟶ e) (m' : a ⊗ b ⟶ f)
    (n' : f ⊗ c ⟶ e) (h : (α_ a b c).hom ≫ a ◁ m ≫ n = m' ▷ c ≫ n') :
    (α_ (H.obj a) (H.obj b) (H.obj c)).hom ≫ H.obj a ◁ (μ H b c ≫ H.map m) ≫ μ H a d ≫ H.map n =
      (μ H a b ≫ H.map m') ▷ H.obj c ≫ μ H f c ≫ H.map n' := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    μ_natural_right_assoc, μ_natural_left_assoc]
  rw [← Functor.LaxMonoidal.associativity_assoc, ← H.map_comp, ← H.map_comp, ← H.map_comp, h]

/-- A left unit law is carried along a monoidal functor. -/
theorem map_leftUnitor_law {a u e : B} (i : 𝟙_ B ⟶ u) (m : u ⊗ a ⟶ e) (q : 𝟙_ B ⊗ a ⟶ e)
    (h : q = i ▷ a ≫ m) :
    ε H ▷ H.obj a ≫ μ H (𝟙_ B) a ≫ H.map q = (ε H ≫ H.map i) ▷ H.obj a ≫ μ H u a ≫ H.map m := by
  simp [comp_whiskerRight, μ_natural_left_assoc, h]

/-- A right unit law is carried along a monoidal functor. -/
theorem map_rightUnitor_law {a u e : B} (i : 𝟙_ B ⟶ u) (m : a ⊗ u ⟶ e) (q : a ⊗ 𝟙_ B ⟶ e)
    (h : q = a ◁ i ≫ m) :
    H.obj a ◁ ε H ≫ μ H a (𝟙_ B) ≫ H.map q = H.obj a ◁ (ε H ≫ H.map i) ≫ μ H a u ≫ H.map m := by
  simp [MonoidalCategory.whiskerLeft_comp, μ_natural_right_assoc, h]

/-- Comparisons of endomorphisms with `B` followed by a monoidal equivalence to `B'` are
comparisons with `B'`. -/
def EndComparisons.push (c : EndComparisons Y y B) [H.IsEquivalence] : EndComparisons Y y B' where
  realize := c.realize ⋙ H
  isEquivalence := by
    have := c.isEquivalence
    infer_instance
  tensorIso := pushTensorIso H c.realize c.tensorIso
  unitIso := pushUnitIso H c.realize c.unitIso
  associator_eq T := by
    simp only [compositeIsoAt_pushTensorIso]
    exact map_associator_law H _ _ _ _ (c.associator_eq T)
  leftUnitor_eq T := by
    rw [compositeIsoAt_pushTensorIso, pushUnitIso_edgeCompIso]
    exact (Functor.LaxMonoidal.left_unitality H _).trans
      (map_leftUnitor_law H _ _ _ (c.leftUnitor_eq T))
  rightUnitor_eq T := by
    rw [compositeIsoAt_pushTensorIso, pushUnitIso_edgeCompIso]
    exact (Functor.LaxMonoidal.right_unitality H _).trans
      (map_rightUnitor_law H _ _ _ (c.rightUnitor_eq T))

end HigherFusion

end
