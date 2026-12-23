import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.Over

/-!
# Modules with given values

A module over a commutative algebra is a map on the semi-inert maps out of its pointed set.  So a
map on the semi-inert maps out of the pointed sets of the objects of `K`, which is given by the
algebra on null maps, makes every object of `K` a module (Lurie, *Higher algebra*, Definition
3.3.3.8).

## Main definitions and results

* `InfinityCat.commutativeModules.ofValues`: the modules with given values, with `ofValues_proj` and
  `ofValues_forget`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}} {k : K ⟶ NFin.{u}}
  {s : NFin.{u} ⟶ C} (hs : IsOperadMap (𝟙 NFin.{u}) q s)
  (Ψ : (matchedPairs k semiInertArrows.source : SSet.{u}) ⟶ C)
  (hproj : Ψ ≫ q = (matchedPairs k semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target)
  (hnull : ∀ Δ (p : (matchedPairs k semiInertArrows.source : SSet.{u}).obj Δ),
    p.1.2 ∈ semiInertArrows.null.obj Δ →
      Ψ.app Δ p = s.app Δ (semiInertArrows.target.app Δ p.1.2))
  (hinert : ∀ (x : K _⦋0⦌) (p : (matchedPairs k semiInertArrows.source : SSet.{u}) _⦋1⦌),
    p.1.1 = K.σ 0 x → NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
      IsCoCartesianEdge q (Ψ.app _ p))

/-- The simplex of modules with given values. -/
def ofValuesSimplex {n : SimplexCategory} (x : SSet.stdSimplex.{u}.obj n ⟶ K) :
    CommutativeModuleSimplex q n where
  chain := x ≫ k
  algebra := SSet.const (algebraOfOperadMap hs)
  map := matchedPairs.map x k semiInertArrows.source ≫ Ψ
  map_proj := by
    rw [Category.assoc, hproj]
    rfl
  map_null Δ p hp := by
    rw [algebraEval_app_const, algebraSection_algebraOfOperadMap]
    exact hnull Δ _ hp
  map_inert v p hv hp := hinert (x.app _ v) _
    ((congrArg (x.app _) hv).trans (NatTrans.naturality_apply x (SimplexCategory.σ 0).op v)) hp

/-- The faces and degeneracies of these simplices are those of `K`. -/
theorem ofValuesSimplex_naturality {m n : SimplexCategory} (α : m ⟶ n)
    (x : K.obj (op n)) :
    ofValuesSimplex hs Ψ hproj hnull hinert (SSet.yonedaEquiv.symm (K.map α.op x)) =
      (ofValuesSimplex hs Ψ hproj hnull hinert (SSet.yonedaEquiv.symm x)).restrict α := by
  have e : SSet.yonedaEquiv.symm (K.map α.op x) = SSet.stdSimplex.map α ≫ SSet.yonedaEquiv.symm x :=
    (SSet.yonedaEquiv_symm_naturality_left α x).symm
  refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
  · exact (congrArg (· ≫ k) e).trans (Category.assoc _ _ _)
  · exact (comp_const _ _).symm
  · refine congrArg (fun z => Ψ.app Δ z) (Subtype.ext ?_)
    refine Prod.ext ?_ (congrArg Prod.snd h :)
    exact (congrArg (fun φ => φ.app Δ p.1.1) e).trans
      (congrArg (fun a => (SSet.yonedaEquiv.symm x).app Δ ((SSet.stdSimplex.map α).app Δ a))
        (congrArg Prod.fst h))

/-- **Modules with given values**: a map from `K` to `C` on the semi-inert maps out of the pointed
sets makes every object of `K` a module. -/
def ofValues : K ⟶ (commutativeModulesOver q (algebraOfOperadMap hs) : SSet.{u}) :=
  Subcomplex.lift
    { app := fun _ => TypeCat.ofHom fun x =>
        ofValuesSimplex hs Ψ hproj hnull hinert (SSet.yonedaEquiv.symm x)
      naturality := fun _ _ α => ConcreteCategory.hom_ext _ _ fun x =>
        ofValuesSimplex_naturality hs Ψ hproj hnull hinert α.unop x }
    (range_le_fibre _ _ _ (by
      ext n x
      rfl))

/-- They lie over the pointed sets of the objects. -/
theorem ofValues_proj :
    ofValues hs Ψ hproj hnull hinert ≫ commutativeModulesOver.proj q _ = k := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ k) = k.app n x
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The module of an object has the value at the identity. -/
theorem ofValues_forget :
    ofValues hs Ψ hproj hnull hinert ≫ (commutativeModulesOver q _).ι ≫ forget q =
      Subcomplex.lift (lift (𝟙 K) (k ≫ semiInertArrows.diagonal)) (by
        rintro Δ _ ⟨x, rfl⟩
        exact (congrArg (fun φ => φ.app Δ x) (Category.comp_id k)).symm) ≫ Ψ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (fun z => Ψ.app n z) (Subtype.ext (Prod.ext ?_ ?_))
  · change (SSet.yonedaEquiv.symm x).app n ((SSet.stdSimplex.objEquiv (n := n.unop)).symm (𝟙 _)) = x
    exact SSet.yonedaEquiv.apply_symm_apply x
  · change semiInertArrows.diagonal.app n (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ k)) =
      semiInertArrows.diagonal.app n (k.app n x)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The values of the modules. -/
theorem value_ofValues {m : SimplexCategoryᵒᵖ} (x : K.obj m) (t : semiInertArrows.{u}.obj m)
    (h : k.app m x = semiInertArrows.source.app m t) (h') :
    value ((ofValues hs Ψ hproj hnull hinert).app m x).1 t h' = Ψ.app m ⟨(x, t), h⟩ :=
  congrArg (Ψ.app m) (Subtype.ext (Prod.ext (SSet.yonedaEquiv.apply_symm_apply x) rfl))

/-- The edge of modules of an edge over an inert map is coCartesian if its values are, at the maps
with constant target. -/
theorem isCoCartesianEdge_ofValues [InnerFibration q] (e : K _⦋1⦌)
    (he : NFin.IsInertEdge (k.app _ e))
    (h : ∀ (t : semiInertArrows.{u} _⦋1⦌) (ht : k.app _ e = semiInertArrows.source.app _ t),
      (∃ T, semiInertArrows.target.app _ t = NFin.{u}.σ 0 T) →
        IsCoCartesianEdge q (Ψ.app _ ⟨(e, t), ht⟩)) :
    IsCoCartesianEdge (commutativeModulesOver.proj q (algebraOfOperadMap hs))
      ((ofValues hs Ψ hproj hnull hinert).app _ e) := by
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (ofValues_proj hs Ψ hproj hnull hinert)
    (op ⦋1⦌)) e
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q _)
    (isCoCartesianEdge_proj_of_inert _ ((congrArg NFin.IsInertEdge hp).mpr he) fun t ht hT => ?_)
  have ht' : k.app _ e = semiInertArrows.source.app _ t := hp.symm.trans ht
  exact (congrArg (IsCoCartesianEdge q)
    (value_ofValues hs Ψ hproj hnull hinert e t ht' ht)).mpr (h t ht' hT)

end InfinityCat.commutativeModules
