/-
Sections of relative nerves: the proofs' notion and the official one.
-/
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Published3.InfinityCat.RelativeNerve

/-!
# Sections of relative nerves

A section of the proofs attaches to each simplex of a simplicial set `X` over the nerve of a
category a simplex of a diagram `F`.  It is the same as a map over the nerve from `X` to the
relative nerve of `F`.  Pulling a section back is composing this map with a map to `X`, and pushing
it forward is composing it with a map of relative nerves.

## Main definitions

* `sectionEquiv`: the correspondence of the sections with the maps to the relative nerve.

## Main results

* `sectionEquiv_pullback`, `sectionEquiv_push`
-/

open CategoryTheory Opposite Simplicial Export InfinityCat.Monadicity
open Canon (NerveSection)

noncomputable section

namespace Published3.Links.NerveSection

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}} {p : X ⟶ nerve I} {F F' : I ⥤ SSet.{0}}

/-- A section is a compatible family over the map to the nerve. -/
@[simps]
def familyEquiv : NerveSection p F ≃ Family p F where
  toFun s := ⟨fun _ x => s.app x, fun ψ x => s.compat ψ.op x⟩
  invFun φ := ⟨fun {m} x => φ.val m.unop x, fun g x => φ.compat g.unop x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sections over `p` are the maps over the nerve to the relative nerve. -/
@[simps! apply_coe symm_apply]
def sectionEquiv : NerveSection p F ≃
    {σ : X ⟶ relativeNerve F // σ ≫ relativeNerve.proj F = p} where
  toFun s := ⟨(familyEquiv s).toHom, (familyEquiv s).toHom_proj⟩
  invFun σ := familyEquiv.symm (.ofHom σ.1 σ.2)
  left_inv s := (Equiv.symm_apply_eq _).2 (Family.ofHom_toHom (familyEquiv s))
  right_inv σ := Subtype.ext (Family.toHom_ofHom σ.1 σ.2)

/-- The values of a section are those of the corresponding map. -/
theorem val_ofHom_sectionEquiv (s : NerveSection p F) (k : SimplexCategory) (x : X.obj (op k)) :
    (Family.ofHom (sectionEquiv s).1 (sectionEquiv s).2).val k x = s.app x :=
  congrArg (fun φ : Family p F => φ.val k x) (Family.ofHom_toHom (familyEquiv s))

/-- A section attaches to each simplex the last value of its image in the relative nerve. -/
theorem lastValue_sectionEquiv (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    relativeNerve.lastValue (F := F) ((sectionEquiv s).1.app m x) = s.app x := by
  refine Eq.trans ?_ (val_ofHom_sectionEquiv s m.unop x)
  show _ = (F.map (eqToHom rfl)).app m _
  rw [eqToHom_refl, F.map_id]
  rfl

/-- Pulling a section back is composing the map to the relative nerve with the map of sources. -/
theorem sectionEquiv_pullback (s : NerveSection p F) (φ : X' ⟶ X) :
    (sectionEquiv (s.pullback φ)).1 = φ ≫ (sectionEquiv s).1 :=
  hom_ext (b := φ ≫ p) (sectionEquiv (s.pullback φ)).2 rfl fun k x =>
    (val_ofHom_sectionEquiv _ k x).trans (val_ofHom_sectionEquiv s k (φ.app _ x)).symm

/-- Pushing a section forward is composing with the map of relative nerves. -/
theorem sectionEquiv_push (s : NerveSection p F) (α : F ⟶ F') :
    (sectionEquiv (s.push α)).1 = (sectionEquiv s).1 ≫ ((relativeNerveFunctor I).map α).left :=
  hom_ext (b := p) (sectionEquiv (s.push α)).2 rfl fun k x =>
    (val_ofHom_sectionEquiv _ k x).trans <|
      (congrArg ((α.app _).app _) (val_ofHom_sectionEquiv s k x).symm).trans
        (Family.ofHom_nerveMapNat α (sectionEquiv s).1 (sectionEquiv s).2 k x).symm

end Published3.Links.NerveSection
