import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Sign
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Passes

/-!
# Squares that pass a 1-morphism as the braiding does

A square in the delooping of a braided category passes a 1-morphism as the braiding with an object
does, up to a scalar. These scalars multiply when squares are pasted or tensored, and those of the
squares of a transformation are multiplicative.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.SquarePasses`: the square is the braiding up to a
  scalar.
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory MonoidalCategory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

namespace StepDelooping

variable {K : Type w} [Monoid K] {R : StepRelation M K}

/-- A 2-morphism as a morphism of the category. -/
def mor {x y : StepDelooping R} {f g : x ⟶ y} (η : f ⟶ g) : Hom.obj f ⟶ Hom.obj g := η

instance {x y : StepDelooping R} {f g : x ⟶ y} (η : f ⟶ g) [h : IsIso η] : IsIso (mor η) :=
  ⟨mor (inv η), IsIso.hom_inv_id η, IsIso.inv_hom_id η⟩

/-- An invertible 2-morphism as an isomorphism of the category. -/
@[simps]
def morIso {x y : StepDelooping R} {f g : x ⟶ y} (e : f ≅ g) : Hom.obj f ≅ Hom.obj g :=
  ⟨mor e.hom, mor e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The square passes the 1-morphism as the braiding of `Z` does, up to the scalar `s`. -/
def SquarePasses (s : ℂ) {x y : StepDelooping R} {f : x ⟶ x} {g : y ⟶ y} {a : x ⟶ y} {Z : M}
    (u : Hom.obj f ⟶ Z) (v : Hom.obj g ⟶ Z) (n : f ≫ a ≅ a ≫ g) : Prop :=
  Passes s u v (mor n.hom)

namespace SquarePasses

variable {s s' t : ℂ} {Z Z' W : M}

section Square

variable {x y z x' y' : StepDelooping R} {f : x ⟶ x} {g : y ⟶ y} {h : z ⟶ z} {a : x ⟶ y} {b : y ⟶ z}
  {u : Hom.obj f ⟶ Z} {v : Hom.obj g ⟶ Z} {w : Hom.obj h ⟶ Z} {n : f ≫ a ≅ a ≫ g}
  {m : g ≫ b ≅ b ≫ h}

theorem congr (hn : SquarePasses s u v n) {u' : Hom.obj f ⟶ Z} {v' : Hom.obj g ⟶ Z} (hs : s = s')
    (hu : u = u') (hv : v = v') : SquarePasses s' u' v' n :=
  hs ▸ hu ▸ hv ▸ hn

theorem comp (hn : SquarePasses s u v n) (p : Z ⟶ W) : SquarePasses s (u ≫ p) (v ≫ p) n :=
  Passes.comp hn p

/-- The scalar does not change along isomorphic 1-morphisms. -/
theorem conj {a' : x ⟶ y} {n' : f ≫ a' ≅ a' ≫ g} (hn : SquarePasses s u v n) (e : a ≅ a')
    (h : Bicategory.whiskerLeft f e.hom ≫ n'.hom = n.hom ≫ Bicategory.whiskerRight e.hom g) :
    SquarePasses s u v n' :=
  Passes.conj hn (mor e.hom) h

theorem idNat (f : x ⟶ x) : SquarePasses 1 (𝟙 (Hom.obj f)) (𝟙 _) (Bicategory.idNat f) := by
  change ((ρ_ (Hom.obj f)).hom ≫ (λ_ (Hom.obj f)).inv) ≫ 𝟙_ M ◁ 𝟙 (Hom.obj f) =
    (1 : ℂ) • (𝟙 (Hom.obj f) ▷ 𝟙_ M ≫ (β_ (Hom.obj f) (𝟙_ M)).hom)
  simp

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem pasteNat {v' : Hom.obj g ⟶ Z} (hn : SquarePasses s u v n) (hm : SquarePasses s' v' w m)
    (hv : v = v') : SquarePasses (s * s') u w (Bicategory.pasteNat n m) :=
  Passes.paste (hv ▸ hn) hm

theorem tensorNat (α : Bicategory.Equivalence (tensorLeftAssoc (tensor R))
      (tensorRightAssoc (tensor R)))
    {f' : x' ⟶ x'} {g' : y' ⟶ y'} {b' : x' ⟶ y'} {u' : Hom.obj f' ⟶ Z'} {v' : Hom.obj g' ⟶ Z'}
    {m' : f' ≫ b' ≅ b' ≫ g'} (hn : SquarePasses s u v n) (hm : SquarePasses s' u' v' m')
    (ht : (β_ (Hom.obj a) Z').inv = t • (β_ Z' (Hom.obj a)).hom) :
    SquarePasses (s * s' * t) (u ⊗ₘ u') (v ⊗ₘ v')
      ((⟨tensor R, α⟩ : TensorAssociator (StepDelooping R)).tensorNat n m') :=
  Passes.tensor hn hm ht

end Square

section Transformation

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {G G' : A ⥤ᵖ StepDelooping R} (θ : G ⟶ G') {x : A}
  {f f' : x ⟶ x}

theorem naturality_id (x : A) :
    SquarePasses (Z := 𝟙_ M) 1 (mor (G.mapId x).hom) (mor (G'.mapId x).hom)
      (θ.naturality (𝟙 x)) :=
  ((θ.naturality_id x).trans
    (congrArg (_ ≫ ·) (braiding_tensorUnit_left (Hom.obj (θ.app x))).symm)).trans
      (one_smul ℂ _).symm

theorem map₂ {u : Hom.obj (G.map f') ⟶ Z} {v : Hom.obj (G'.map f') ⟶ Z}
    (h : SquarePasses s u v (θ.naturality f')) (η : f ⟶ f') :
    SquarePasses s (mor (G.map₂ η) ≫ u) (mor (G'.map₂ η) ≫ v) (θ.naturality f) :=
  Passes.of_comp h _ _ (θ.naturality_naturality η).symm

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem naturality_comp {u : Hom.obj (G.map f) ⟶ Z} {v : Hom.obj (G'.map f) ⟶ Z}
    {u' : Hom.obj (G.map f') ⟶ Z'} {v' : Hom.obj (G'.map f') ⟶ Z'}
    (h : SquarePasses s u v (θ.naturality f)) (h' : SquarePasses s' u' v' (θ.naturality f')) :
    SquarePasses (s * s') (mor (G.mapComp f f').hom ≫ (u ⊗ₘ u'))
      (mor (G'.mapComp f f').hom ≫ (v ⊗ₘ v')) (θ.naturality (f ≫ f')) :=
  Passes.of_comp (Passes.vcomp h h') _ _ (θ.naturality_comp f f')

/-- The scalar at a 1-morphism of order two is a sign. -/
theorem mul_self {u : Hom.obj (G.map f) ⟶ Z} {v : Hom.obj (G'.map f) ⟶ Z}
    (h : SquarePasses s u v (θ.naturality f)) (i : f ≫ f ≅ 𝟙 x) (p : Z ⊗ Z ⟶ 𝟙_ M)
    (hG : (mor (G.mapComp f f).hom ≫ (u ⊗ₘ u)) ≫ p = mor (G.map₂ i.hom ≫ (G.mapId x).hom))
    (hG' : (mor (G'.mapComp f f).hom ≫ (v ⊗ₘ v)) ≫ p = mor (G'.map₂ i.hom ≫ (G'.mapId x).hom))
    (hz : ¬ Limits.IsZero (Hom.obj (θ.app x))) : s * s = 1 := by
  have h₁ := ((h.naturality_comp θ h).comp p).congr rfl hG hG'
  have h₂ := (naturality_id θ x).map₂ θ i.hom
  have : IsIso (G.map₂ i.hom) := inferInstanceAs (IsIso (G.map₂Iso i).hom)
  exact Passes.unique h₁ h₂ fun hz' => hz (hz'.of_iso (MonoidalCategory.leftUnitor _).symm)

end Transformation

end SquarePasses

end StepDelooping

end FurtherProofs.EmergentFermions
