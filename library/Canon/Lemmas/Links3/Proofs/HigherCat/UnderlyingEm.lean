import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.UnderlyingEm
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping

/-!
# The `E_m`-monoidal object under a symmetric monoidal one

`Canon.GammaSpace.iteratedDeloop` and `HigherCat.underlyingEm` both restrict a diagram over finite
pointed sets along the functor `([a₁], …, [a_m]) ↦ ⟨a₁ ⋯ a_m⟩`. They number the `a₁ ⋯ a_m` tuples
of edges differently, and are isomorphic by the change of numbering.

## Main definitions

* `Published3.Links.UnderlyingEm.cutIso`: the two functors to finite pointed sets.
* `Published3.Links.UnderlyingEm.iso`: the two multi-simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat

namespace Published3.Links.UnderlyingEm

variable {m n : ℕ}

/-- The isomorphism of finite pointed sets given by a bijection of the points other than the base
points. -/
def isoOfEquiv {p q : ℕ} (e : Fin p ≃ Fin q) :
    Canon.SegalGamma.mk p ≅ Canon.SegalGamma.mk q where
  hom := ⟨fun i => some (e i)⟩
  inv := ⟨fun i => some (e.symm i)⟩
  hom_inv_id := Canon.SegalGamma.Hom.ext (funext fun i => congrArg some (e.symm_apply_apply i))
  inv_hom_id := Canon.SegalGamma.Hom.ext (funext fun i => congrArg some (e.apply_symm_apply i))

/-- The pointed map of a function is recorded by that function. -/
theorem toCanonGamma_map_gammaHom {p q : ℕ} (α : Fin p → Option (Fin q)) (i : Fin p) :
    (Bridge.toCanonGamma.map (FinPtd.gammaHom α)).toFun i = α i := by
  change finSuccEquiv _ ((α i).elim 0 Fin.succ) = α i
  cases α i with
  | none => exact finSuccEquiv_zero
  | some j => exact finSuccEquiv_succ j

/-- The pointed map of a morphism `f` of multi-simplices sends the cell `c` to the cell `d` exactly
when each edge of `d` covers that of `c`. -/
theorem map_cut_eq_some_iff {a b : Fin m → SimplexCategory} (f : a ⟶ b) (c : DeltaN.Cell b)
    (d : DeltaN.Cell a) :
    (Bridge.toCanonGamma.map (FinPtd.toGamma.{0}.map ((DeltaN.cut.{0} m).map
      ((DeltaN.lift.{0} m).map f).op))).toFun (DeltaN.cellEquiv b c) =
        some (DeltaN.cellEquiv a d) ↔ ∀ k, Canon.SegalGamma.Covers (f k) (d k) (c k) :=
  (Eq.congr_left (toCanonGamma_map_gammaHom _ _)).trans
    (DeltaN.cut_map_eq_some_iff (X := DeltaN.of a) (Y := DeltaN.of b) f c d)

/-- Renaming the values of a partial function along a bijection. -/
theorem bind_some_eq_some_iff {α β : Type*} (e : α ≃ β) {x : Option α} {y : α} :
    (x.bind fun i => some (e i)) = some (e y) ↔ x = some y := by
  cases x with
  | none => simp
  | some z => simp

/-- The two functors from multi-simplices to finite pointed sets are isomorphic: both send
`([a₁], …, [a_m])` to the set of tuples of edges with a base point added. -/
noncomputable def cutIso (m : ℕ) :
    (DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m ⋙ FinPtd.toGamma.{0} ⋙ Bridge.toCanonGamma ≅
      Canon.SegalGamma.ofSimplices m :=
  NatIso.ofComponents
    (fun a => isoOfEquiv ((DeltaN.cellEquiv a.unop).symm.trans finPiFinEquiv)) fun {a b} θ => by
      refine Canon.SegalGamma.Hom.ext (funext fun β => Option.ext fun γ => ?_)
      obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv a.unop).surjective β
      obtain ⟨d, rfl⟩ := (finPiFinEquiv (n := fun i => (b.unop i).len)).surjective γ
      refine Iff.trans ?_ ((map_cut_eq_some_iff θ.unop c d).trans ?_)
      · refine (Eq.congr_right (congrArg (fun x => some (finPiFinEquiv x))
          ((DeltaN.cellEquiv b.unop).symm_apply_apply d).symm)).trans ?_
        exact bind_some_eq_some_iff ((DeltaN.cellEquiv b.unop).symm.trans finPiFinEquiv)
      · refine Iff.trans ?_ (Canon.SegalGamma.ofSimplicesHom_eq_some_iff θ.unop _ _).symm
        refine forall_congr' fun i => ?_
        have h₁ := congrFun ((finPiFinEquiv (n := fun i => (b.unop i).len)).symm_apply_apply d) i
        have h₂ := congrFun ((finPiFinEquiv (n := fun i => (a.unop i).len)).symm_apply_apply
          ((DeltaN.cellEquiv a.unop).symm (DeltaN.cellEquiv a.unop c))) i
        have h₃ := congrFun ((DeltaN.cellEquiv a.unop).symm_apply_apply c) i
        exact iff_of_eq (congrArg₂ _ h₁ (h₂.trans h₃)).symm

/-- The two index functors are isomorphic. -/
noncomputable def indexIso (m n : ℕ) :
    HigherCat.deloopIndex m n ⋙ Bridge.toCanonGamma.prod (𝟭 _) ≅
      Canon.GammaSpace.deloopIndex m n :=
  NatIso.ofComponents (fun K => ((cutIso m).app (op ((headIndex m n).obj K.unop))).prod
    (Iso.refl (op ((tailIndex m n).obj K.unop)))) fun f =>
      CategoryTheory.Prod.hom_ext ((cutIso m).hom.naturality ((headIndex m n).map f.unop).op)
        ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The value of a diagram on a pair of morphisms, one at a time. -/
noncomputable def uncurryIso (A : Canon.GammaSpace.{u} n) :
    Functor.uncurry.obj (Bridge.ofGammaSpace A) ≅ Bridge.toCanonGamma.prod (𝟭 _) ⋙ A :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (A.map_comp (X := (Bridge.toCanonGamma.obj p.1, p.2))
      (Y := (Bridge.toCanonGamma.obj q.1, p.2)) (Z := (Bridge.toCanonGamma.obj q.1, q.2))
      (Bridge.toCanonGamma.map f.1, 𝟙 p.2) (𝟙 _, f.2)).symm.trans ?_
    exact congrArg A.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- The two `E_m`-monoidal objects under a symmetric monoidal one, in delooped form, are
isomorphic. -/
noncomputable def iso (m : ℕ) (A : Canon.GammaSpace.{u} n) :
    underlyingEm m (Bridge.ofGammaSpace A) ≅ Canon.GammaSpace.iteratedDeloop m A :=
  Functor.isoWhiskerLeft (HigherCat.deloopIndex m n) (uncurryIso A) ≪≫
    Functor.isoWhiskerRight (indexIso m n) A

end Published3.Links.UnderlyingEm
