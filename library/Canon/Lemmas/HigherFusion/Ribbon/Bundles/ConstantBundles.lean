import Canon.Lemmas.HigherCat.SimplicialPower
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Groupoids
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IdentityLinks

/-!
# Families of constructible bundles over the point are constant

A constructible bundle over the `0`-simplex is a framed manifold with walls.  A family of such
bundles over a simplex is isomorphic to a constant one.

## Main results

* `HigherFusion.ConstructibleBundle.nonempty_iso_const`
* `HigherFusion.ConstructibleBundle.exists_hom_constObj`,
  `HigherFusion.ConstructibleBundle.exists_hom_constObj_simplicialPower`
-/

open CategoryTheory Set Opposite Simplicial

noncomputable section

namespace HigherFusion.ConstructibleBundle

open ParameterSpace (cube simplex)

variable {P : ParameterSpace}

/-- Isomorphisms of framed manifolds with walls are isomorphisms of bundles over the `0`-simplex. -/
def isoOfPoint {X Y : ConstructibleBundle P 0} (Φ : (X.unzip 0).Iso (Y.unzip 0) (overCube P 0)) :
    X ≅ Y :=
  isoMk (fun j => match j with | 0 => Φ) fun i j _ w hw _ => by
    match i, j with
    | 0, 0 =>
      have hX := X.refl 0 w hw
      have hY := Y.refl 0 _ (Φ.isFramedMap_hom.mapsTo w hw (mem_overCube hw))
      have e : (X.link 0 0 le_rfl w, w.2.1, Region.lower le_rfl w.2.2) = w := Prod.ext hX.1 rfl
      refine ⟨hY.1.trans (congrArg Φ.hom e).symm, fun t => ?_⟩
      exact (congrArg (· * Φ.homFrame w t) (hY.2 t)).trans ((one_mul _).trans
        ((mul_one _).symm.trans (congrArg₂ (Φ.homFrame · t * ·) e (hX.2 t)).symm))

/-- **Families of constructible bundles over the `0`-simplex are constant.** -/
theorem nonempty_iso_const [FiniteDimensional ℝ P.Vec] (X : ConstructibleBundle P 0) (p : P.Point) :
    Nonempty (X ≅ X.pull (fun _ : P.Point => p) contDiff_const) := by
  have : FiniteDimensional ℝ (P.prod (cube 0)).Vec :=
    inferInstanceAs (FiniteDimensional ℝ (P.Vec × (Fin 0 → ℝ)))
  have h₁ : overCube P 0 = univ := eq_univ_of_forall fun _ k => k.elim0
  have h₂ : overStratum P 0 = univ := eq_univ_of_forall fun _ k => k.elim0
  obtain ⟨Φ⟩ := (X.unzip 0).exists_iso_constant (h₁ ▸ X.isManifold 0) (h₂ ▸ X.isFibreBundle 0)
    (p, 0)
  have e : (X.unzip 0).pull (fun _ : (P.prod (cube 0)).Point => (p, 0)) =
      (X.pull (fun _ : P.Point => p) contDiff_const).unzip 0 :=
    congrArg (X.unzip 0).pull (funext fun b => Prod.ext rfl (funext fun k => k.elim0))
  have Ψ : (X.unzip 0).Iso ((X.pull (fun _ : P.Point => p) contDiff_const).unzip 0)
      (overCube P 0) := e ▸ h₁ ▸ Φ.symm
  exact ⟨isoOfPoint Ψ⟩

/-- **Every family over a simplex of bundles over the `0`-simplex is isomorphic to a constant
one.** -/
theorem exists_hom_constObj (L : SimplexCategoryᵒᵖ) (a : (bundleGroupoid linkedBundles 0).obj L) :
    ∃ y, Nonempty (a ⟶ HigherCat.constObj y L) := by
  let X : ConstructibleBundle (simplex L.unop.len) 0 := a.of.obj
  let p : (simplex L.unop.len).Point := (simplex L.unop.len).retract 0
  obtain ⟨Φ⟩ := X.nonempty_iso_const p
  let Y : ConstructibleBundle (simplex 0) 0 := X.pull (fun _ => p) contDiff_const
  have hY : linkedBundles.holds Y := fun i j h _ _ => by
    obtain rfl : i = j := Fin.ext (by omega)
    exact Y.isConstructibleMap_refl i _
  exact ⟨⟨⟨Y, hY⟩⟩, ⟨⟨ObjectProperty.isoMk _ Φ⟩⟩⟩

/-- Families of several bundles over the `0`-simplex are isomorphic to constant ones. -/
theorem exists_hom_constObj_simplicialPower (N L : SimplexCategoryᵒᵖ)
    (a : (HigherCat.simplicialPower (bundleGroupoid linkedBundles 0) N).obj L) :
    ∃ y, Nonempty (a ⟶ HigherCat.constObj y L) := by
  choose y h using fun v => exists_hom_constObj L (a v)
  exact ⟨y, ⟨fun v => (h v).some⟩⟩

end HigherFusion.ConstructibleBundle

end
