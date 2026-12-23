import Canon.Lemmas.FusionFieldTheory.FixedPoints.Induced
import Canon.Published2.Coinduced.Transpose

/-!
# Coinduced simplicial sets

A proof coinduces along an action of a simplicial group `H` on a simplicial group `G` that commutes
with right multiplication: it takes the `H`-equivariant maps from `G` to `Y`, with the action of `G`
by right translation.  Such an action is left multiplication along a homomorphism from `H` to `G`,
the orbit map of the unit.  The equivariant maps are the maps `x ↦ f(x⁻¹)` for `f` in the official
coinduced simplicial set `map_H(G, Y)`.

## Main results

* `Published2.Links.Coinduced.coinducedIso`: the isomorphism of the two coinduced simplicial sets.
* `Published2.Links.Coinduced.isModHom_coinducedIso`: it respects the actions of `G`.
* `Published2.Links.Coinduced.transpose_comp_coinducedIso`: it respects the adjuncts of maps to `Y`.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat FusionFieldTheory
open Published2.SimplicialGroup Published2.Coinduced

universe u

namespace Published2.Links.Coinduced

variable {H G Y Z : SSet.{u}} [GrpObj H] [GrpObj G]

/-- The map `x ↦ a(x⁻¹)` made of a map `a` from a simplicial group. -/
def compInv {n : SimplexCategoryᵒᵖ} (a : ((ihom G).obj Y).obj n) : ((ihom G).obj Y).obj n where
  app c b := ↾fun x => a.app c b (invApp G x)
  naturality {c d} θ b := by
    ext x
    exact (congrArg (a.app d (b ≫ θ)) (map_invApp G θ x).symm).trans (ihom_app_map a b θ _)

/-- Inverting the argument twice gives the map back. -/
theorem compInv_compInv {n : SimplexCategoryᵒᵖ} (a : ((ihom G).obj Y).obj n) :
    compInv (compInv a) = a := by
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext x
  exact congrArg (a.app c b) (invApp_invApp x)

variable [ModObj H G]

variable (H G) in
/-- The orbit map of the unit. -/
def unitOrbit : H ⟶ G where
  app n := ↾fun h => smulApp H G h (oneApp G n)
  naturality n m θ := by
    ext h
    exact (congrArg (smulApp H G (H.map θ h)) (map_oneApp G θ).symm).trans
      (map_smulApp H G θ h _).symm

variable [ModObj H Y] [ModObj G Z]
  (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
    smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g)

include hG in
/-- An action that commutes with right multiplication is left multiplication along the orbit map of
the unit. -/
theorem unitOrbit_mulApp {c : SimplexCategoryᵒᵖ} (h : H.obj c) (x : G.obj c) :
    mulApp G ((unitOrbit H G).app c h) x = smulApp H G h x :=
  (hG c h _ x).symm.trans (congrArg (smulApp H G h) (oneApp_mulApp G x))

include hG in
/-- The orbit map of the unit is a homomorphism. -/
theorem isMonHom_unitOrbit : IsMonHom (unitOrbit H G) where
  one_hom := by
    ext n x
    exact oneApp_smulApp H G _
  mul_hom := by
    ext n x
    exact (mulApp_smulApp H G x.1 x.2 _).trans (unitOrbit_mulApp hG x.1 _).symm

include hG in
/-- The inverse of a translate. -/
theorem invApp_smulApp {c : SimplexCategoryᵒᵖ} (h : H.obj c) (x : G.obj c) :
    invApp G (smulApp H G h x) = mulApp G (invApp G x) ((unitOrbit H G).app c (invApp H h)) := by
  have := isMonHom_unitOrbit hG
  rw [← unitOrbit_mulApp hG, invApp_mulApp_rev, app_invApp]

/-- **Coinduced simplicial sets.** The official coinduced simplicial set is isomorphic to that of
the proof, by `f ↦ (x ↦ f(x⁻¹))`. -/
def coinducedIso :
    letI := isMonHom_unitOrbit hG
    (coinduced (unitOrbit H G) Y).toSSet ≅ (equivariantHom H G Y).toSSet :=
  letI := isMonHom_unitOrbit hG
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun f := ⟨compInv f.1, fun c b h x =>
        (congrArg (f.1.app c b) (invApp_smulApp hG h x)).trans (f.2 c b _ h)⟩
      invFun a := ⟨compInv a.1, fun c b x h => by
        refine Eq.trans (congrArg (a.1.app c b) ?_) (a.2 c b h (invApp G x))
        rw [← invApp_invApp (smulApp H G h (invApp G x)), invApp_smulApp hG, invApp_invApp]⟩
      left_inv f := Subtype.ext (compInv_compInv f.1)
      right_inv a := Subtype.ext (compInv_compInv a.1) }) fun {n m} θ => by
    ext f
    rfl

/-- The isomorphism respects the actions of `G`. -/
theorem isModHom_coinducedIso :
    letI := isMonHom_unitOrbit hG
    letI := coinducedModObj (Y := Y) hG
    IsModHom G (coinducedIso (Y := Y) hG).hom := by
  let _ := isMonHom_unitOrbit hG
  let _ := coinducedModObj (Y := Y) hG
  refine (isModHom_iff_smulApp G _ _ _).2 fun n g f => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext x
  exact congrArg (f.1.app c b) (invApp_mulApp_rev G x (G.map b g)).symm

include hG in
/-- A map from a simplicial set with an action of `G` is equivariant along the orbit map of the unit
exactly if it is equivariant along all orbit maps. -/
theorem isModHom_unitOrbit_iff (q : Z ⟶ Y) :
    letI := isMonHom_unitOrbit hG
    letI := Mod.scalarRestriction (unitOrbit H G) Z
    IsModHom H q ↔ ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x : G.obj c) (z : Z.obj c),
      q.app c (smulApp G Z (smulApp H G h x) z) = smulApp H Y h (q.app c (smulApp G Z x z)) := by
  let _ := isMonHom_unitOrbit hG
  let _ := Mod.scalarRestriction (unitOrbit H G) Z
  refine (isModHom_iff_smulApp H _ _ _).trans ⟨fun h c a x z => ?_, fun h c a z => ?_⟩
  · refine Eq.trans (congrArg (q.app c) ?_) (h c a (smulApp G Z x z))
    rw [← unitOrbit_mulApp hG, mulApp_smulApp]
    rfl
  · refine Eq.trans (h c a (oneApp G c) z) ?_
    rw [oneApp_smulApp]

/-- The isomorphism respects the adjuncts of a map to `Y` that is equivariant along the orbit
maps. -/
theorem transpose_comp_coinducedIso (q : Z ⟶ Y)
    (hq : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x : G.obj c) (z : Z.obj c),
      q.app c (smulApp G Z (smulApp H G h x) z) = smulApp H Y h (q.app c (smulApp G Z x z))) :
    letI := isMonHom_unitOrbit hG
    transpose (unitOrbit H G) q ((isModHom_unitOrbit_iff hG q).2 hq) ≫ (coinducedIso hG).hom =
      coinducedOrbit q hq := by
  ext n z
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext x
  exact congrArg (fun y => q.app c (smulApp G Z y (Z.map b z))) (invApp_invApp x)

end Published2.Links.Coinduced
