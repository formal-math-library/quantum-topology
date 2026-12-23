import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Pairings out of the bar construction

A pairing of a functor to sets with a presheaf of simplicial sets, natural and compatible with the
maps of the index category, gives a map out of the diagonal of their bar construction: the
coefficient is moved to the last object of the chain and paired with the simplex there.

## Main definitions

* `HigherCat.BarPairing P Φ Z`: the pairings with values in `Z`, and `HigherCat.BarPairing.desc`.
* `HigherCat.BarPairing.eval c Φ`: evaluation of `Φ` at the maps to the values of `c`.
-/

universe u

open CategoryTheory Simplicial Opposite CobordismProgram.Bisimplicial

open SatakeTheory.AnimatedEquivalence

namespace HigherCat

variable {J : Type} [Category.{u} J]

/-- A pairing of a presheaf of simplicial sets with a functor to sets. -/
structure BarPairing (P : Jᵒᵖ ⥤ SSet.{u}) (Φ : J ⥤ Type u) (Z : SSet.{u}) where
  /-- The value at a coefficient and a simplex over one object. -/
  pair {j : J} (m : SimplexCategoryᵒᵖ) (g : Φ.obj j) (x : (P.obj (op j)).obj m) : Z.obj m
  map_pair {j : J} {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (g : Φ.obj j)
    (x : (P.obj (op j)).obj m) : Z.map θ (pair m g x) = pair m' g ((P.obj (op j)).map θ x)
  pair_map {j j' : J} (f : j ⟶ j') (m : SimplexCategoryᵒᵖ) (g : Φ.obj j)
    (x : (P.obj (op j')).obj m) : pair m (Φ.map f g) x = pair m g ((P.map f.op).app m x)

variable {P : Jᵒᵖ ⥤ SSet.{u}} {Φ : J ⥤ Type u} {Z : SSet.{u}}

/-- The map out of the diagonal of the bar construction given by a pairing. -/
def BarPairing.desc (e : BarPairing P Φ Z) : diag.obj (coefficientBar P Φ) ⟶ Z where
  app m := ↾fun s : BarSimplex P Φ m.unop.len m =>
    e.pair m (Φ.map (s.1.1.map (homOfLE (Fin.zero_le (Fin.last _)))) s.1.2) s.2
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨⟨c, g⟩, x⟩ => ?_
    have hc : c.map (homOfLE (Fin.zero_le (Fin.last _))) = (firstMap θ c ≫
        (pullChain θ c).map (homOfLE (Fin.zero_le (Fin.last _)))) ≫ lastMap θ c :=
      (c.map_comp (homOfLE _ ≫ homOfLE _) (homOfLE _)).trans
        (congrArg (· ≫ lastMap θ c) (c.map_comp _ _))
    refine Eq.trans ?_ (e.map_pair θ _ x).symm
    rw [hc, Functor.map_comp_apply Φ, Functor.map_comp_apply Φ, e.pair_map]
    change e.pair m' (j := (pullChain θ c).obj (Fin.last _))
      (Φ.map ((pullChain θ c).map (homOfLE (Fin.zero_le (Fin.last _)))) (Φ.map (firstMap θ c) g))
        ((P.obj (op ((pullChain θ c).obj (Fin.last _)))).map θ
          ((P.map (lastMap θ c).op).app m x)) = _
    exact congrArg (e.pair m' _) (NatTrans.naturality_apply (P.map (lastMap θ c).op) θ x).symm

/-- A map of bar constructions followed by a pairing is a pairing followed by a map when the values
agree. -/
theorem BarPairing.map_desc {P' : Jᵒᵖ ⥤ SSet.{u}} {Φ' : J ⥤ Type u} {Z' : SSet.{u}}
    (e : BarPairing P Φ Z) (e' : BarPairing P' Φ' Z') (α : P ⟶ (𝟭 J).op ⋙ P')
    (β : Φ ⟶ 𝟭 J ⋙ Φ') (f : Z ⟶ Z')
    (h : ∀ j m (g : Φ.obj j) (x : (P.obj (op j)).obj m),
      e'.pair m (β.app j g) ((α.app (op j)).app m x) = f.app m (e.pair m g x)) :
    diag.map (coefficientBarMap (𝟭 J) α β) ≫ e'.desc = e.desc ≫ f := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨c, g⟩, x⟩ => ?_
  refine Eq.trans ?_ (h _ m _ x)
  exact congrArg (fun g => e'.pair m g _) (NatTrans.naturality_apply β _ g).symm

/-- The evaluation of a functor at the maps to the values of a simplicial object. -/
def BarPairing.eval (c : SimplexCategoryᵒᵖ ⥤ J) (Φ : J ⥤ Type u) :
    BarPairing (coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj c) Φ (c ⋙ Φ) where
  pair {j} m g (x : j ⟶ c.obj m) := Φ.map x g
  map_pair _ g _ := (Functor.map_comp_apply Φ _ _ g).symm
  pair_map _ _ g _ := (Functor.map_comp_apply Φ _ _ g).symm

end HigherCat
