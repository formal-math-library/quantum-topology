import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists

/-!
# The map of stacks of bundles along a homomorphism of groups

A homomorphism of group schemes with affine, flat, finitely presented target sends a torsor to
the torsor induced from it. On the stacks of bundles over algebras this is a based functor.

## Main definitions

* `LanglandsTheory.BunPicard.inducedAlong`: a chosen induced torsor.
* `LanglandsTheory.BunPicard.inducedMapOver`: the map of induced torsors.
* `LanglandsTheory.BunPicard.bunStackMap`: the map of stacks.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace LanglandsTheory.BunPicard

section SchemeTorsor

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {Y Y' Y'' : Over B}

/-- The torsor induced along a homomorphism, with a choice of the glued object. -/
def inducedAlong (E : SchemeTorsor G Y) : SchemeTorsor G' Y :=
  (E.exists_induced_of_monHom π).choose

/-- The map to the induced torsor. -/
def toInducedAlong (E : SchemeTorsor G Y) : E.tot ⟶ (inducedAlong π E).tot :=
  (E.exists_induced_of_monHom π).choose_spec.choose

/-- The map to the induced torsor lies over the base. -/
@[reassoc (attr := simp)]
theorem toInducedAlong_proj (E : SchemeTorsor G Y) :
    (toInducedAlong π E) ≫ (inducedAlong π E).proj = E.proj :=
  (E.exists_induced_of_monHom π).choose_spec.choose_spec.1

/-- The map to the induced torsor is equivariant along the homomorphism. -/
theorem act_toInducedAlong (E : SchemeTorsor G Y) :
    E.act ≫ (toInducedAlong π E) =
      lift (fst E.tot G ≫ (toInducedAlong π E)) (snd E.tot G ≫ π) ≫ (inducedAlong π E).act :=
  (E.exists_induced_of_monHom π).choose_spec.choose_spec.2

variable {π} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {R : SchemeTorsor G Y''}

/-- A map of torsors followed by the map to the induced torsor descends. -/
theorem existsUnique_inducedMapOver {f : Y' ⟶ Y} (m : MapOver f Q P) :
    ∃! θ : MapOver f (inducedAlong π Q) (inducedAlong π P),
      (toInducedAlong π Q) ≫ θ.hom = m.hom ≫ (toInducedAlong π P) := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc π (toInducedAlong π Q)
    (toInducedAlong_proj π Q) (act_toInducedAlong π Q) (q := f) (F := (inducedAlong π P))
    (m.hom ≫ (toInducedAlong π P))
    (by rw [Category.assoc, toInducedAlong_proj, m.isPullback.w])
    (by
      rw [reassoc_of% m.act_hom, act_toInducedAlong, comp_lift_assoc]
      simp)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁,
    fun θ' h ↦ MapOver.ext (hu θ'.hom ⟨h, θ'.isPullback.w, θ'.act_hom⟩)⟩

variable (π) in
/-- The map of induced torsors given by a map of torsors. -/
def inducedMapOver {f : Y' ⟶ Y} (m : MapOver f Q P) :
    MapOver f (inducedAlong π Q) (inducedAlong π P) :=
  (existsUnique_inducedMapOver m).choose

/-- The map of induced torsors extends the map of torsors. -/
@[reassoc]
theorem toInducedAlong_inducedMapOver {f : Y' ⟶ Y} (m : MapOver f Q P) :
    (toInducedAlong π Q) ≫ (inducedMapOver π m).hom = m.hom ≫ (toInducedAlong π P) :=
  (existsUnique_inducedMapOver m).choose_spec.1

/-- A map of induced torsors that extends a map of torsors is the induced one. -/
theorem eq_inducedMapOver {f : Y' ⟶ Y} (m : MapOver f Q P)
    {θ : MapOver f (inducedAlong π Q) (inducedAlong π P)}
    (h : (toInducedAlong π Q) ≫ θ.hom = m.hom ≫ (toInducedAlong π P)) :
    θ = inducedMapOver π m :=
  (existsUnique_inducedMapOver m).choose_spec.2 θ h

/-- The identity induces the identity. -/
theorem inducedMapOver_idMap {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    inducedMapOver π (MapOver.idMap P hf) = MapOver.idMap (inducedAlong π P) hf :=
  (eq_inducedMapOver _ (by simp)).symm

/-- Composites induce composites. -/
theorem inducedMapOver_compOver {g : Y'' ⟶ Y'} {f : Y' ⟶ Y} {f' : Y'' ⟶ Y} (e : MapOver g R Q)
    (e' : MapOver f Q P) (w : g ≫ f = f') :
    inducedMapOver π (e.compOver e' w) =
      (inducedMapOver π e).compOver (inducedMapOver π e') w :=
  (eq_inducedMapOver _ (by
    change _ ≫ _ ≫ _ = (e.hom ≫ e'.hom) ≫ _
    rw [toInducedAlong_inducedMapOver_assoc, toInducedAlong_inducedMapOver, Category.assoc])).symm

end SchemeTorsor

section ClassicalLanglands

open AlgebraicGeometry ClassicalLanglands

open AlgebraicGeometry

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {G G' : Over (Spec k)} [GrpObj G] [GrpObj G']
  (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom]

/-- The functor on points that takes induced torsors. -/
def inducedFunctor : BunPoint X G ⥤ BunPoint X G' where
  obj A := ⟨A.algebra, (inducedAlong π A.torsor)⟩
  map m := { map := m.map, torsor := inducedMapOver π m.torsor }
  map_id A := BunPoint.Hom.ext rfl
    (congrArg SchemeTorsor.MapOver.hom (inducedMapOver_idMap
      (show X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ by simp)))
  map_comp m n := BunPoint.Hom.ext rfl
    (congrArg SchemeTorsor.MapOver.hom
      (inducedMapOver_compOver n.torsor m.torsor
        (show _ = X ◁ (algSpec k).map (m.map ≫ n.map).op by simp)))

/-- The map of stacks of bundles along a homomorphism of groups. -/
def bunStackMap : (bunStack X G).toBasedCategory ⥤ᵇ (bunStack X G').toBasedCategory where
  toFunctor := inducedFunctor X π
  w := rfl

end ClassicalLanglands

end LanglandsTheory.BunPicard

end
