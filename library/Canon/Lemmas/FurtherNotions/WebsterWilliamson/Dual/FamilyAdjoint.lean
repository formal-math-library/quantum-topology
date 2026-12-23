import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionKernels

/-!
# Sheaves of maps from the values of an exact functor

Let a functor `H` commute with functors `F X` that depend on an object `X` of a site. If `H` is
exact with a right adjoint `G`, then the sheaf of the maps from `F X (H K)` to a complex `L` is that
of the maps from `F X K` to the derived functor of `G`. A map to an object `H K` compares the sheaf
of the maps from `K` with a sheaf of maps to a value of `H`.

## Main definitions and results

* `WebsterWilliamson.mapsSheafAdjoint`: the isomorphism for adjoint functors.
* `WebsterWilliamson.embedsUpTo_mapsSheaf_of_map`: the comparison for a map to an object `H K`.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R] {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [Linear R A] [Linear R B] [HasDerivedCategory A] [HasDerivedCategory B]
  [LocallySmall.{0} (Plus A)] [LocallySmall.{0} (Plus B)] [EnoughInjectives B] {E : C ⥤ A ⥤ A}
  {E' : C ⥤ B ⥤ B} [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] [∀ X, (E'.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E'.obj X)] [∀ X, PreservesFiniteColimits (E'.obj X)] {H : A ⥤ B}
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] {G : B ⥤ A} [G.Additive]
  [G.Linear R]

/-- Let an exact functor `H` with a right adjoint `G` commute with exact functors that depend on an
object. The sheaves of the maps from the values of `H` to a complex are those of the maps to the
derived functor of `G`. -/
def mapsSheafAdjoint (adj : H ⊣ G) (e : H.mapDerivedPlus ⋙ (derivedFamily E').flip ≅
      (derivedFamily E).flip ⋙ (Functor.whiskeringRight C _ _).obj H.mapDerivedPlus) (L : Plus B) :
    H.mapDerivedPlus.op ⋙ (mapsSheaf J R (derivedFamily E')).obj L ≅
      (mapsSheaf J R (derivedFamily E)).obj (G.rightDerivedFunctorPlus.obj L) :=
  mapsSheafIso J e (mapsToIso (linearHomEquiv adj.derivedPlus R · L)
    fun f x ↦ adj.derivedPlus.homEquiv_naturality_left f x)

end

section

variable {R : Type} [CommRing R] {D D' : Type*} [Category* D] [Category* D'] [Preadditive D]
  [Preadditive D'] [Linear R D] [Linear R D'] [LocallySmall.{0} D] [LocallySmall.{0} D']
  {H : D' ⥤ D} [H.Additive] [H.Linear R] {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
  (J : GrothendieckTopology C) {F : C ⥤ D ⥤ D} {F' : C ⥤ D' ⥤ D'}

/-- Let a linear functor `H` commute with functors that depend on an object, and let `u` be a map to
an object `H K`. A map `x` from `F' X K` to `L` has an image under `H` and `u`. If these images are
zero only for maps that `r` kills, then `r` kills the kernel of the map between the sheaves. -/
theorem embedsUpTo_mapsSheaf_of_map
    (e : H ⋙ F.flip ≅ F'.flip ⋙ (Functor.whiskeringRight C D' D).obj H) {N : D} {K L : D'}
    (u : N ⟶ H.obj K) {r : R} (h : ∀ (X : C) (x : (F'.obj X).obj K ⟶ L),
      (F.obj X).map u ≫ (e.hom.app K).app X ≫ H.map x = 0 → r • x = 0) :
    EmbedsUpTo r (((mapsSheaf J R F').obj L).obj (op K))
      (((mapsSheaf J R F).obj (H.obj L)).obj (op N)) := by
  let f : ((mapsPresheaf R F').obj L).obj (op K) ⟶ ((mapsPresheaf R F).obj (H.obj L)).obj (op N) :=
    (mapsPresheafMap e L).app (op K) ≫ ((mapsPresheaf R F).obj (H.obj L)).map u.op
  have hf (X : C) (x : (F'.obj X).obj K ⟶ L) : f.app (op X) (mapsToEquiv R x) =
      mapsToEquiv R ((F.obj X).map u ≫ (e.hom.app K).app X ≫ H.map x) :=
    (congrArg ((((mapsPresheaf R F).obj (H.obj L)).map u.op).app (op X))
      (mapsPresheafMap_app_app e x)).trans (map_mapsToEquiv ..)
  refine EmbedsUpTo.map (A := Cᵒᵖ ⥤ ModuleCat.{0} R) ⟨f, fun Z g hg ↦ ?_⟩ (presheafToSheaf J _)
  refine NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_))
  obtain ⟨x, hx⟩ := (mapsToEquiv R).surjective (g.app X z)
  have h₁ := ConcreteCategory.congr_hom (congr_app hg X) z
  have h₂ := h X.unop x ((mapsToEquiv R).injective ((hf X.unop x).symm.trans
    ((congrArg (f.app X) hx).trans (h₁.trans (map_zero _).symm))))
  exact (congrArg (r • ·) hx.symm).trans (((mapsToEquiv R).map_smul r x).symm.trans
    ((congrArg (mapsToEquiv R) h₂).trans (map_zero _)))

end

end WebsterWilliamson
