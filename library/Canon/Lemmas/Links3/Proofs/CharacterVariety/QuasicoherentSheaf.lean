/-
Quasi-coherent sheaves on the stack of homomorphisms and conjugations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Repack

/-!
# Quasi-coherent sheaves on the stack of homomorphisms and conjugations

For a group functor `G` on the commutative `k`-algebras and a group `Γ`, a sheaf in
`Canon.CharacterStackQCoh G Γ` is a presheaf of modules on the points `Γ → G(R)` whose transition
maps have invertible transposes.  The official `BasedCategory.QCoh` of the category of these points
consists of families of modules with semilinear maps that are extensions of scalars.

## Main results

* `Published3.Links.QuasicoherentSheaf.equivalence`: the two categories are equivalent.
* `Published3.Links.QuasicoherentSheaf.restrict_equivalence`: the modules and the maps between them
  are the same.
-/

open CategoryTheory Opposite
open FactorizationHomology.Bridge.Stack (isIso_transpose)

universe u

noncomputable section

namespace Published3.Links.QuasicoherentSheaf

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ]

/-- The category of the homomorphisms `Γ → G(R)` and their conjugations, over the algebras. -/
abbrev points : BasedCategory.{u, u + 1} (CommAlgCat.{u} k) where
  obj := Canon.CharacterStackPoint G Γ
  p :=
    { obj := fun p => p.ring
      map := fun {p q} (f : Canon.CharacterStackPoint.Hom p q) => f.ringHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

variable {G Γ}

/-- The presheaf of modules of a family of modules. -/
def toPresheaf (N : (points G Γ).QCoh) :
    PresheafOfModules.{u} (Canon.CharacterStackPoint.structurePresheaf G Γ) where
  obj X := ModuleCat.of X.unop.unop.ring (N.module X.unop.unop)
  map {X Y} f := ModuleCat.semilinearMapAddEquiv f.unop.unop.ringHom.hom.toRingHom
    (ModuleCat.of X.unop.unop.ring (N.module X.unop.unop))
    (ModuleCat.of Y.unop.unop.ring (N.module Y.unop.unop)) (N.map f.unop.unop)
  map_id X := by
    ext m
    exact N.map_id X.unop.unop m
  map_comp f g := by
    ext m
    exact N.map_comp f.unop.unop g.unop.unop m

/-- The family of modules of a quasi-coherent presheaf. -/
def ofPresheaf (M : Canon.CharacterStackQCoh G Γ) : (points G Γ).QCoh where
  module p := M.obj.obj (op (op p))
  map f := M.obj.restrictₛₗ f.op.op
  map_id p m := by
    show (M.obj.map (𝟙 (op (op p)))) m = m
    rw [M.obj.map_id]
    rfl
  map_comp f g m := M.obj.map_comp_apply f.op.op g.op.op m
  cartesian f P g :=
    Canon.CharacterStackPoint.existsUnique_extension (φ := f.ringHom.hom.toRingHom)
      (M.obj.map f.op.op) (M.property f) g

/-- The families of modules as presheaves. -/
def toCharacterStackQCoh : (points G Γ).QCoh ⥤ Canon.CharacterStackQCoh G Γ where
  obj N := ⟨toPresheaf N, fun p q f => isIso_transpose (φ := f.ringHom.hom.toRingHom)
    (A := ModuleCat.of p.ring (N.module p)) (B := ModuleCat.of q.ring (N.module q)) _
    (N.cartesian f)⟩
  map α := ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom (α.1 X.unop.unop)
      naturality := fun f => ModuleCat.hom_ext (LinearMap.ext fun m => α.2 f.unop.unop m) }

/-- The quasi-coherent presheaves as families of modules. -/
def ofCharacterStackQCoh : Canon.CharacterStackQCoh G Γ ⥤ (points G Γ).QCoh where
  obj := ofPresheaf
  map α := ⟨fun p => (α.hom.app (op (op p))).hom,
    fun f m => PresheafOfModules.naturality_apply α.hom f.op.op m⟩

variable (G Γ)

/-- The two categories of quasi-coherent sheaves are equivalent. -/
def equivalence : (points G Γ).QCoh ≌ Canon.CharacterStackQCoh G Γ :=
  CategoryTheory.Equivalence.mk toCharacterStackQCoh ofCharacterStackQCoh
    (NatIso.ofComponents (fun _ =>
      { hom := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
        inv := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩ }) fun _ => rfl)
    (NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (PresheafOfModules.isoMk (M₂ := M.obj) fun _ => Iso.refl _)) fun _ => rfl)

variable {G Γ}

/-- **Agreement.**  The two descriptions of a sheaf have the same modules and the same maps between
them. -/
theorem restrict_equivalence (N : (points G Γ).QCoh) {p q : Canon.CharacterStackPoint G Γ}
    (f : p ⟶ q) (m : N.module p) :
    ((equivalence G Γ).functor.obj N).obj.restrictₛₗ f.op.op m = N.map f m :=
  rfl

end Published3.Links.QuasicoherentSheaf

end
