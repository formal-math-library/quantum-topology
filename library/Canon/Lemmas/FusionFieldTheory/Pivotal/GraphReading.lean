/-
A central generator from the readings of a bimodule category in the graph of a tensor functor.
-/
import Canon.Lemmas.FusionFieldTheory.Pivotal.CentralGenerator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Readings in a tensor category

Let `Z` be a bimodule category over `C` and `Ψ : Z ⥤ C` an equivalence that carries the right
action to multiplication and, for a tensor functor `F : D ⥤ C`, the left action of the objects
`F d` to multiplication by them, compatibly. The preimage of the unit under `Ψ` then generates
`Z` freely on the right and has a natural multiplicative exchange past the objects `F d`.

* `FusionFieldTheory.exists_exchange_of_readings`: the generator and the exchange.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k] {D C : FinTensorCat.{w, v, u} k} {F : D.carrier ⥤ C.carrier}
  [F.Monoidal] {Z : FinBimodCat k C C}

/-- The exchange of an object isomorphic to the unit with any object. -/
def unitExchange {u : C.carrier} (i : u ≅ 𝟙_ C.carrier) (x : C.carrier) : u ⊗ x ≅ x ⊗ u :=
  whiskerRightIso i x ≪≫ λ_ x ≪≫ (ρ_ x).symm ≪≫ whiskerLeftIso x i.symm

/-- The exchange of an object isomorphic to the unit is natural. -/
theorem unitExchange_naturality {u : C.carrier} (i : u ≅ 𝟙_ C.carrier) {x y : C.carrier}
    (g : x ⟶ y) : u ◁ g ≫ (unitExchange i y).hom = (unitExchange i x).hom ≫ g ▷ u := by
  simp only [unitExchange, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange]

/-- The exchange of an object isomorphic to the unit is multiplicative. -/
theorem unitExchange_tensor {u : C.carrier} (i : u ≅ 𝟙_ C.carrier) (x y : C.carrier) :
    (unitExchange i (x ⊗ y)).hom =
      (α_ u x y).inv ≫ (unitExchange i x).hom ▷ y ≫ (α_ x u y).hom ≫
        x ◁ (unitExchange i y).hom ≫ (α_ x y u).inv := by
  simp [unitExchange]

/-- From an equivalence that reads the two actions as multiplication: a free right generator
with an exchange past the image of the functor, natural and multiplicative. -/
theorem exists_exchange_of_readings (Ψ : Z.carrier ⥤ C.carrier) [Ψ.IsEquivalence]
    (R : ∀ (z : Z.carrier) (x : C.carrier), Ψ.obj (z ⊙ᵣ x) ≅ Ψ.obj z ⊗ x)
    (L : ∀ (d : D.carrier) (z : Z.carrier), Ψ.obj (F.obj d ⊙ₗ z) ≅ F.obj d ⊗ Ψ.obj z)
    (hR : ∀ (z : Z.carrier) {x y : C.carrier} (g : x ⟶ y),
      Ψ.map (z ⊴ᵣ g) ≫ (R z y).hom = (R z x).hom ≫ Ψ.obj z ◁ g)
    (hR' : ∀ {z z' : Z.carrier} (f : z ⟶ z') (x : C.carrier),
      Ψ.map (f ⊵ᵣ x) ≫ (R z' x).hom = (R z x).hom ≫ Ψ.map f ▷ x)
    (hRR : ∀ (z : Z.carrier) (x y : C.carrier),
      Ψ.map (αᵣ z x y).hom ≫ (R (z ⊙ᵣ x) y).hom ≫ (R z x).hom ▷ y =
        (R z (x ⊗ y)).hom ≫ (α_ _ x y).inv)
    (hL : ∀ {d d' : D.carrier} (g : d ⟶ d') (z : Z.carrier),
      Ψ.map (F.map g ⊵ₗ z) ≫ (L d' z).hom = (L d z).hom ≫ F.map g ▷ Ψ.obj z)
    (hL' : ∀ (d : D.carrier) {z z' : Z.carrier} (f : z ⟶ z'),
      Ψ.map (F.obj d ⊴ₗ f) ≫ (L d z').hom = (L d z).hom ≫ F.obj d ◁ Ψ.map f)
    (hLL : ∀ (d d' : D.carrier) (z : Z.carrier),
      Ψ.map ((αₗ (F.obj d) (F.obj d') z).inv ≫ μ F d d' ⊵ₗ z) ≫ (L (d ⊗ d') z).hom =
        (L d (F.obj d' ⊙ₗ z)).hom ≫ F.obj d ◁ (L d' z).hom ≫ (α_ _ _ _).inv ≫
          μ F d d' ▷ Ψ.obj z)
    (hM : ∀ (d : D.carrier) (z : Z.carrier) (x : C.carrier),
      Ψ.map (middleAssocIso (F.obj d) z x).hom ≫ (L d (z ⊙ᵣ x)).hom ≫ F.obj d ◁ (R z x).hom =
        (R (F.obj d ⊙ₗ z) x).hom ≫ (L d z).hom ▷ x ≫ (α_ _ _ _).hom) :
    ∃ (n : Z.carrier) (χ : ∀ d, n ⊙ᵣ F.obj d ≅ F.obj d ⊙ₗ n),
      ((MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n).IsEquivalence ∧
      (∀ {d d'} (g : d ⟶ d'),
        n ⊴ᵣ F.map g ≫ (χ d').hom = (χ d).hom ≫ F.map g ⊵ₗ n) ∧
      ∀ d d', n ⊴ᵣ μ F d d' ≫ (χ (d ⊗ d')).hom =
        (αᵣ n (F.obj d) (F.obj d')).hom ≫ (χ d).hom ⊵ᵣ F.obj d' ≫
          (middleAssocIso (F.obj d) n (F.obj d')).hom ≫ F.obj d ⊴ₗ (χ d').hom ≫
            (αₗ (F.obj d) (F.obj d') n).inv ≫ μ F d d' ⊵ₗ n := by
  obtain ⟨n, ⟨i⟩⟩ : ∃ n, Nonempty (Ψ.obj n ≅ 𝟙_ C.carrier) :=
    ⟨_, ⟨Ψ.objObjPreimageIso _⟩⟩
  let A := (MonoidalRightAction.curriedAction C.carrier Z.carrier).flip.obj n
  let φ : A ⋙ Ψ ≅ 𝟭 C.carrier :=
    NatIso.ofComponents (fun x => R n x ≪≫ whiskerRightIso i x ≪≫ λ_ x) fun {x y} g => by
      change Ψ.map (n ⊴ᵣ g) ≫ (R n y).hom ≫ i.hom ▷ y ≫ (λ_ y).hom =
        ((R n x).hom ≫ i.hom ▷ x ≫ (λ_ x).hom) ≫ g
      simp only [Category.assoc]
      rw [reassoc_of% (hR n g), whisker_exchange_assoc, leftUnitor_naturality]
  have : (A ⋙ Ψ).IsEquivalence := Functor.isEquivalence_of_iso φ.symm
  have hfree : A.IsEquivalence := Functor.isEquivalence_of_comp_right A Ψ
  let χ : ∀ d, n ⊙ᵣ F.obj d ≅ F.obj d ⊙ₗ n := fun d =>
    Ψ.preimageIso (R n (F.obj d) ≪≫ unitExchange i (F.obj d) ≪≫ (L d n).symm)
  have hχ : ∀ d, Ψ.map (χ d).hom ≫ (L d n).hom =
      (R n (F.obj d)).hom ≫ (unitExchange i (F.obj d)).hom := fun d => by
    simp [χ]
  refine ⟨n, χ, hfree, fun {d d'} g => ?_, fun d d' => ?_⟩
  · apply Ψ.map_injective
    rw [← cancel_mono (L d' n).hom, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, hχ, reassoc_of% (hR n (F.map g)), unitExchange_naturality, hL,
      reassoc_of% (hχ d)]
  · apply Ψ.map_injective
    rw [← cancel_mono (L (d ⊗ d') n).hom]
    have h1 : Ψ.map (n ⊴ᵣ μ F d d' ≫ (χ (d ⊗ d')).hom) ≫ (L (d ⊗ d') n).hom =
        (R n (F.obj d ⊗ F.obj d')).hom ≫ (unitExchange i (F.obj d ⊗ F.obj d')).hom ≫
          μ F d d' ▷ Ψ.obj n := by
      rw [Functor.map_comp, Category.assoc, hχ, reassoc_of% (hR n (μ F d d')),
        unitExchange_naturality]
    rw [h1, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, Category.assoc, Category.assoc, hLL,
      reassoc_of% (hL' d (χ d').hom), ← MonoidalCategory.whiskerLeft_comp_assoc, hχ,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% (hM d n (F.obj d')),
      reassoc_of% (hR' (χ d).hom (F.obj d')), ← comp_whiskerRight_assoc, hχ,
      comp_whiskerRight_assoc, reassoc_of% (hRR n (F.obj d) (F.obj d')), unitExchange_tensor]
    simp only [Category.assoc]

end FusionFieldTheory
