import Canon.Lemmas.HigherCat.BarPairing

/-!
# The bar construction of the maps into a simplicial object

For a simplicial object `p` of a category and a functor `Φ` to sets, the two-sided bar construction
of `Φ` with the maps into `p` is weakly equivalent to the simplicial set of the values of `Φ` on
`p`.

## Main results

* `HigherCat.isWeakEquivalence_eval_desc`.
-/

universe u

open CategoryTheory Simplicial Opposite CobordismProgram.Bisimplicial
  SatakeTheory.AnimatedEquivalence

noncomputable section

namespace HigherCat

variable {J : Type} [Category.{u} J] (p : SimplexCategoryᵒᵖ ⥤ J) (Φ : J ⥤ Type u)

/-- The maps into a simplicial object, as a presheaf of simplicial sets. -/
abbrev mapsInto : Jᵒᵖ ⥤ SSet.{u} :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj p

/-- A chain with a coefficient at the first object and a map from the last one to the simplicial
object gives a value. -/
def valueOfBar : coefficientBar (mapsInto p) Φ ⟶ (Functor.const _).obj (p ⋙ Φ) where
  app n := sigmaDesc fun i =>
    { app := fun b => ↾fun f =>
        (BarPairing.eval p Φ).pair b (Φ.map (i.1.map (homOfLE (Fin.zero_le (Fin.last _)))) i.2) f
      naturality := fun b b' θ => ConcreteCategory.hom_ext _ _ fun f =>
        ((BarPairing.eval p Φ).map_pair θ _ f).symm }
  naturality n n' θ := by
    ext b ⟨⟨c, x⟩, f⟩
    let y := Φ.map (firstMap θ c) x
    let z := Φ.map ((pullChain θ c).map (homOfLE (Fin.zero_le (Fin.last _)))) y
    refine ((BarPairing.eval p Φ).pair_map (lastMap θ c) b z f).symm.trans ?_
    refine congrArg (fun w => (BarPairing.eval p Φ).pair b w f) ?_
    refine ((Functor.map_comp_apply Φ _ _ y).symm.trans
      (Functor.map_comp_apply Φ _ _ x).symm).trans (congrArg (fun g => Φ.map g x) ?_)
    exact (congrArg (firstMap θ c ≫ ·) (c.map_comp _ _).symm).trans (c.map_comp _ _).symm

/-- **The bar construction of the maps into a simplicial object** consists of the values on it, up
to weak equivalence. -/
theorem isWeakEquivalence_eval_desc : IsWeakEquivalence (BarPairing.eval p Φ).desc := by
  have e : (BarPairing.eval p Φ).desc = diag.map (valueOfBar p Φ) ≫
      (NatIso.ofComponents fun _ => Iso.refl _ :
        diag.obj ((Functor.const _).obj (p ⋙ Φ)) ≅ p ⋙ Φ).hom :=
    SSet.hom_ext fun _ => rfl
  rw [e]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  refine isWeakEquivalence_diag_map_of_flip _ fun b => ?_
  refine (isWeakEquivalence_of_isIso (TwistedElement.chains (mapsInto p) Φ b)).of_comp_left ?_
  let E := TwistedElement (mapsInto p) Φ b
  let f (z : E) : z.base ⟶ p.obj b := z.simplex
  let v (z : E) : Φ.obj (p.obj b) := Φ.map (f z) z.coefficient
  have hv {z z' : E} (g : z ⟶ z') : v z = v z' := by
    have e : g.base ≫ f z' = f z := g.map_simplex
    refine (congrArg (fun h => Φ.map h z.coefficient) e).symm.trans ?_
    exact (Functor.map_comp_apply Φ g.base (f z') z.coefficient).trans
      (congrArg (Φ.map (f z')) g.map_coefficient)
  let k (x : Φ.obj (p.obj b)) : E := ⟨p.obj b, 𝟙 (p.obj b), x⟩
  let L : E ⥤ E :=
    { obj := fun z => k (v z)
      map := fun {z z'} g => eqToHom (congrArg k (hv g)) }
  let η : 𝟭 E ⟶ L :=
    { app := fun z => ⟨f z, Category.comp_id (f z), rfl⟩
      naturality := fun z z' g => TwistedElement.hom_ext (by
        change g.base ≫ f z' = f z ≫ (eqToHom (congrArg k (hv g))).base
        rw [TwistedElement.eqToHom_base]
        exact Eq.trans g.map_simplex (Category.comp_id (f z)).symm) }
  let r : (((Functor.const _).obj (p ⋙ Φ) : SimplexCategoryᵒᵖ ⥤ SSet.{u}).flip.obj b :
      SSet.{u}) ⟶ nerve E :=
    { app := fun n => ↾fun x => (Functor.const (Fin (n.unop.len + 1))).obj (k x)
      naturality := fun _ _ _ => rfl }
  refine isWeakEquivalence_of_homotopyInverse _ r ?_ ?_
  · refine Eq.trans (congrArg HomotopyClass.mk ?_) (homotopyClass_nerveMap_eq η).symm
    ext n s
    let t : ComposableArrows E n.unop.len := s
    have e : Φ.map (f (t.obj (Fin.last _)))
        (Φ.map (t.map (homOfLE (Fin.zero_le (Fin.last _)))).base (t.obj 0).coefficient) =
          v (t.obj (Fin.last _)) :=
      congrArg (Φ.map (f (t.obj (Fin.last _)))) (t.map _).map_coefficient
    have h (i : Fin (n.unop.len + 1)) := e.trans (hv (t.map (homOfLE (Fin.le_last i)))).symm
    refine CategoryTheory.Functor.ext (fun i => congrArg k (h i)) fun i j g => ?_
    have h' : eqToHom (congrArg k (h i)) ≫ eqToHom (congrArg k (hv (t.map g))) ≫
        eqToHom (congrArg k (h j)).symm = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_trans, eqToHom_refl]
    exact h'.symm
  · refine congrArg HomotopyClass.mk ?_
    ext n x
    exact (Functor.map_id_apply Φ _ _).trans (Functor.map_id_apply Φ _ x)

end HigherCat

end
