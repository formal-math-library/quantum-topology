/-
Extensions of the rectilinear maps of a cube to a cube of higher dimension.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.ChainFactorization.SliceExtension
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.Edges

/-!
# Extensions of rectilinear maps

For `d ≤ n`, a continuous homomorphism from the rectilinear maps of the `d`-cube to those of the
`n`-cube, under which the first `d` coordinates move as before, extends the rectilinear embeddings
of unions of `d`-cubes to unions of `n`-cubes.

## Main definitions and results

* `FurtherTheory.RectExtension h`: such a homomorphism.
* `FurtherTheory.RectExtension.functor`: the extension of embeddings, with
  `keepsDisjoint_functor` and `continuous_functor_map`.
-/

open CategoryTheory FactorizationHomology ChainFactorization ChainFactorization.SliceExtension

noncomputable section

namespace FurtherTheory

variable {d n : ℕ}

/-- A continuous homomorphism from the rectilinear maps of the `d`-cube to those of the `n`-cube
under which the first `d` coordinates move as before. -/
structure RectExtension (h : d ≤ n) where
  /-- The extension of a rectilinear map. -/
  rect : RectMap d → RectMap n
  rect_one : rect RectMap.one = RectMap.one
  rect_comp : ∀ r s, rect (r.comp s) = (rect r).comp (rect s)
  continuous_rect : Continuous rect
  restrict_apply : ∀ r y, cubeRestrict h ((rect r).apply y) = r.apply (cubeRestrict h y)

namespace RectExtension

variable {h : d ≤ n} (s : RectExtension h) {a b c : CubeObj d}

/-- The points of the slices move as under the given embedding. -/
theorem map_restrict (f : a ⟶ b) (p : Fin a.down × Cube n) :
    f.1.map (p.1, cubeRestrict h p.2) =
      (cubeIndex f p.1, cubeRestrict h ((s.rect (cubeMap f p.1)).apply p.2)) :=
  (map_eq_cubeMap f _ _).trans (congrArg _ (s.restrict_apply _ _).symm)

theorem injective_rectMap (f : a ⟶ b) :
    Function.Injective (rectMap (cubeIndex f) fun i => s.rect (cubeMap f i)) := by
  rintro ⟨i, y⟩ ⟨i', y'⟩ hpq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
  obtain rfl : i = i' := congrArg Prod.fst (f.1.injective_map ((s.map_restrict f (i, y)).trans
    ((congrArg₂ Prod.mk h₁ (congrArg (cubeRestrict h) h₂)).trans (s.map_restrict f (i', y')).symm)))
  exact Prod.ext rfl (RectMap.apply_injective _ h₂)

/-- The extension of embeddings of unions of `d`-cubes to unions of `n`-cubes. -/
def functor : CubeObj d ⥤ CubeObj n where
  obj a := ULift.up a.down
  map f := ofCubeMaps (cubeIndex f) (fun i => s.rect (cubeMap f i)) (s.injective_rectMap f)
  map_id a := CubeEdges.hom_ext fun p => Prod.ext rfl (by
    have e : cubeMap (𝟙 a) p.1 = RectMap.one :=
      cubeMap_eq fun y => congrArg (Prod.mk p.1) (RectMap.apply_one y).symm
    change (s.rect (cubeMap (𝟙 a) p.1)).apply p.2 = p.2
    rw [e, s.rect_one, RectMap.apply_one])
  map_comp f g := CubeEdges.hom_ext fun p => by
    obtain ⟨h₁, h₂⟩ := cubeMap_comp f g (f ≫ g).2 p.1
    refine Prod.ext h₁ ?_
    change (s.rect (cubeMap (f ≫ g) p.1)).apply p.2 =
      (s.rect (cubeMap g (cubeIndex f p.1))).apply ((s.rect (cubeMap f p.1)).apply p.2)
    rw [← RectMap.apply_comp, ← s.rect_comp]
    exact congrArg (fun r => (s.rect r).apply p.2) h₂

theorem keepsDisjoint_functor : KeepsDisjoint (CubeObj.points d) (CubeObj.points n) s.functor := by
  refine ⟨fun f _ => (s.functor.map f).1.injective_map, fun f g hfg => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hq
  exact Set.disjoint_left.1 hfg ⟨(p.1, cubeRestrict h p.2), s.map_restrict f p⟩
    ⟨(q.1, cubeRestrict h q.2), (s.map_restrict g q).trans
      (congrArg₂ Prod.mk h₁ (congrArg (cubeRestrict h) h₂))⟩

theorem continuous_functor_map (a b : CubeObj d) :
    Continuous fun f : a ⟶ b => s.functor.map f :=
  continuous_ofCubeMaps _ _ (fun _ => continuous_cubeIndex (k := a.down) (l := b.down) _)
    (fun _ => s.continuous_rect.comp (continuous_cubeMap (k := a.down) (l := b.down) _))
    s.injective_rectMap

end RectExtension

end FurtherTheory

end
