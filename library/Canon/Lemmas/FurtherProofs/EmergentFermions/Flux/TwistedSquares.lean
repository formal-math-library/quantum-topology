/-
Squares at the points of an object, twisted by the passage of endomorphisms of the unit.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.PointPassing

/-!
# Squares twisted by the passage of endomorphisms of the unit

Let endomorphisms `p` of the unit pass an object `a` at its points `g`, and let `K` be a
pseudofunctor. A square `K p ≫ K g ≅ K g ≫ v` is twisted by the image of the automorphism of
`p ≫ g`. The twisted squares inherit naturality and multiplicativity in `p`, and at the composite of
an endomorphism of the unit with `g` the twist inverts the interchange.

## Main definitions and results

* `FurtherProofs.EmergentFermions.twist`: the twisted squares.
* `FurtherProofs.EmergentFermions.twist_comp_point`,
  `FurtherProofs.EmergentFermions.twist_comp`: their laws at composites.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit} {a : M}
  (σ : PointPassing θ a) {D : Type u₁} [Bicategory.{w₁, v₁} D] (K : M ⥤ᵖ D)

/-- The image of the value at the composite of an endomorphism of the unit with a point. -/
private theorem mapSquare_pass_comp_point (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) :
    K.map p ◁ (K.mapComp q g).inv ≫ (K.mapSquare (σ.pass p (q ≫ g))).hom =
      (α_ _ _ _).inv ≫ (K.mapSquare (MC.tensorUnit.endSwap θ q p)).inv ▷ K.map g ≫
        (α_ _ _ _).hom ≫ K.map q ◁ (K.mapSquare (σ.pass p g)).hom ≫ (α_ _ _ _).inv ≫
          (K.mapSquare (MC.tensorUnit.endSwap θ p q)).inv ▷ K.map g ≫ (α_ _ _ _).hom ≫
            K.map p ◁ (K.mapComp q g).inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, σ.comp_point]
  simp [SymBicatComp.core_map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]

/-- The image of the value of a composite of endomorphisms of the unit. -/
private theorem mapSquare_pass_comp (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (g : MC.tensorUnit.unit ⟶ a) :
    (K.mapComp p q).inv ▷ K.map g ≫ (K.mapSquare (σ.pass (p ≫ q) g)).hom =
      (α_ _ _ _).hom ≫ K.map p ◁ (K.mapSquare (σ.pass q g)).hom ≫ (α_ _ _ _).inv ≫
        (K.mapSquare (MC.tensorUnit.endSwap θ q p)).inv ▷ K.map g ≫ (α_ _ _ _).hom ≫
          K.map q ◁ (K.mapSquare (σ.pass p g)).hom ≫ (α_ _ _ _).inv ≫
            (K.mapSquare (MC.tensorUnit.endSwap θ q p)).hom ▷ K.map g ≫
              (K.mapComp p q).inv ▷ K.map g := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, σ.comp]
  simp [SymBicatComp.core_map₂_associator_inv, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]

variable {K} {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {g g' : MC.tensorUnit.unit ⟶ a}
  {v v' v'' : K.obj a ⟶ K.obj a}

/-- A square at the image of a point, twisted by the way in which `p` passes `a`. -/
def twist (n : K.map p ≫ K.map g ≅ K.map g ≫ v) : K.map p ≫ K.map g ≅ K.map g ≫ v :=
  K.mapSquare (σ.pass p g) ≪≫ n

/-- Twisted squares are natural in the point. -/
theorem twist_squareComm {n : K.map p ≫ K.map g ≅ K.map g ≫ v}
    {n' : K.map p ≫ K.map g' ≅ K.map g' ≫ v} (ζ : g ⟶ g')
    (h : SquareComm n n' (K.map₂ ζ) (K.map₂ ζ)) :
    SquareComm (twist σ n) (twist σ n') (K.map₂ ζ) (K.map₂ ζ) := by
  have h₁ : K.map p ◁ K.map₂ ζ ≫ (K.mapSquare (σ.pass p g')).hom =
      (K.mapSquare (σ.pass p g)).hom ≫ K.map p ◁ K.map₂ ζ := by
    have := congrArg (fun z => (K.mapComp p g).inv ≫ K.map₂ z ≫ (K.mapComp p g').hom)
      (σ.naturality_right p ζ)
    simpa [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_left] using this
  unfold SquareComm at *
  rw [twist, twist, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁, h, Category.assoc]

/-- Twisted squares are natural in the endomorphism of the unit. -/
theorem twist_legsComm {n : K.map p ≫ K.map g ≅ K.map g ≫ v} {n' : K.map q ≫ K.map g ≅ K.map g ≫ v'}
    {η : p ⟶ q} {ξ : v ⟶ v'} (h : LegsComm n n' (K.map₂ η) ξ) :
    LegsComm (twist σ n) (twist σ n') (K.map₂ η) ξ := by
  have h₁ : K.map₂ η ▷ K.map g ≫ (K.mapSquare (σ.pass q g)).hom =
      (K.mapSquare (σ.pass p g)).hom ≫ K.map₂ η ▷ K.map g := by
    have := congrArg (fun z => (K.mapComp p g).inv ≫ K.map₂ z ≫ (K.mapComp q g).hom)
      (σ.naturality_left η g)
    simpa [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right] using this
  unfold LegsComm at *
  rw [twist, twist, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁, h, Category.assoc]

/-- The twisted square at the composite of an endomorphism of the unit with a point: the twist
replaces the interchange by its inverse in the other order. -/
theorem twist_comp_point {n : K.map p ≫ K.map g ≅ K.map g ≫ v}
    {n' : K.map p ≫ K.map (q ≫ g) ≅ K.map (q ≫ g) ≫ v}
    (h : SquareComm (pasteNat (K.mapSquare (MC.tensorUnit.endSwap θ p q)) n) n'
      (K.mapComp q g).inv (K.mapComp q g).inv) :
    SquareComm (pasteNat (K.mapSquare (MC.tensorUnit.endSwap θ q p)).symm (twist σ n)) (twist σ n')
      (K.mapComp q g).inv (K.mapComp q g).inv := by
  unfold SquareComm at *
  rw [twist, Iso.trans_hom, ← Category.assoc, mapSquare_pass_comp_point]
  simp only [Category.assoc]
  rw [h]
  simp [pasteNat, twist]

/-- Twisted squares are multiplicative in the endomorphism of the unit. -/
theorem twist_comp {n : K.map p ≫ K.map g ≅ K.map g ≫ v} {n' : K.map q ≫ K.map g ≅ K.map g ≫ v'}
    {n'' : K.map (p ≫ q) ≫ K.map g ≅ K.map g ≫ v''} {m : v ≫ v' ⟶ v''}
    (h : LegsComm (sqVPaste n n') n'' (K.mapComp p q).inv m)
    (h' : SquareComm (pasteNat (K.mapSquare (MC.tensorUnit.endSwap θ q p)) n')
      (pasteNat (K.mapSquare (MC.tensorUnit.endSwap θ q p)) n')
      (K.mapSquare (σ.pass p g)).hom (K.mapSquare (σ.pass p g)).hom) :
    LegsComm (sqVPaste (twist σ n) (twist σ n')) (twist σ n'') (K.mapComp p q).inv m := by
  unfold LegsComm SquareComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h'
  rw [twist, twist, twist, Iso.trans_hom, ← Category.assoc, mapSquare_pass_comp]
  simp only [Category.assoc]
  rw [h]
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% h']
  simp

end FurtherProofs.EmergentFermions

end
