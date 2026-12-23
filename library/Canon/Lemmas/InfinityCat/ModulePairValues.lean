import Canon.InfinityCat.ModulePair
import Canon.Lemmas.InfinityCat.CommutativeModules.ModuleAtPoint
import Canon.Lemmas.InfinityCat.CommutativeModules.PairFamily

/-!
# Pairs of modules by their values

Let `T` be a pointed finite set and `V` a map to `C` from the pointed finite sets under `T`, given
by the algebra `A` at null maps and coCartesian at inert maps.  Then each map `f` out of `T` has an
object of `Mod_A(C)^⊗` whose value at a semi-inert map `s` is `V` at the composite of `f` and `s`,
and maps under `T` give edges between these objects.

For two points this gives a pair of modules with its edges to the two modules and to a third one
over the product of the points, and the diagram of the pair is `V` on the injective maps.

## Main definitions and results

* `InfinityCat.HasPushedValues`
* `InfinityCat.exists_hasPushedValues`
* `InfinityCat.HasPushedValues.modulePair_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The pointed sets under `T` pushed along a chain of semi-inert maps. -/
def underPush (T : FinPtd.{u}) :
    (matchedPairs (nerveMap (Under.forget T)) semiInertArrows.source : SSet.{u}) ⟶
      nerve (Under T) where
  app d := ↾fun p ↦
    let y : ComposableArrows (Under T) d.unop.len := p.1.1
    let s : ComposableArrows FinPtd.SemiInertArrow.{u} d.unop.len := p.1.2
    let h : y ⋙ Under.forget _ = s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc := p.2
    { obj := fun k ↦ Under.mk
        ((y.obj k).hom ≫ eqToHom (Functor.congr_obj h k) ≫ (s.obj k).obj.hom)
      map := fun g ↦ Under.homMk (s.map g).hom.right
        (MarkedPointed.push_triangle _ _ _ (Under.w (y.map g)) _ _ _ (Functor.congr_hom h g) _ _ _
          (Arrow.w (s.map g).hom))
      map_id := fun k ↦ Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_id k))
      map_comp := fun f g ↦
        Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_comp f g)) }
  naturality _ _ _ := rfl

/-- The null maps out of `T`. -/
def underNull (T : FinPtd.{u}) : NFin.{u} ⟶ nerve (Under T) :=
  nerveMap
    { obj := fun S ↦ Under.mk (show T ⟶ S from fun _ ↦ none)
      map := fun f ↦ Under.homMk f }

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  {T : FinPtd.{u}}

variable (q A) in
/-- The map `F` sends a map `f` out of `T` to the object of `Mod_A(C)^⊗` whose value at a semi-inert
map `s` is the value of `V` at the composite of `f` and `s`. -/
def HasPushedValues (V : nerve (Under T) ⟶ C)
    (F : nerve (Under T) ⟶ (commutativeModulesOver q A : SSet.{u})) : Prop :=
  F ≫ commutativeModulesOver.proj q A = nerveMap (Under.forget T) ∧
    ∀ n y Δ (p : (matchedPairs (CommutativeModuleSimplex.chain (F.app n y).1)
      semiInertArrows.source : SSet.{u}).obj Δ) p',
      p'.1 = ((SSet.yonedaEquiv.symm y).app Δ p.1.1, p.1.2) →
        (CommutativeModuleSimplex.map (F.app n y).1).app Δ p = V.app Δ ((underPush T).app Δ p')

/-- **Objects of `Mod_A(C)^⊗` by their values at the maps out of a pointed set.** -/
theorem exists_hasPushedValues {V : nerve (Under T) ⟶ C}
    (hV : V ≫ q = nerveMap (Under.forget T))
    (hnull : ∀ d (y : (nerve (Under T)).obj d),
      (∀ i, FinPtd.IsNull ((y : ComposableArrows (Under T) _).obj i).hom) →
        V.app d y = (algebraSection q A).app d ((nerveMap (Under.forget T)).app d y))
    (hinert : ∀ e, NFin.IsInertEdge ((nerveMap (Under.forget T)).app _ e) →
      IsCoCartesianEdge q (V.app (op ⦋1⦌) e)) :
    ∃ F : nerve (Under T) ⟶ (commutativeModulesOver q A : SSet.{u}), HasPushedValues q A V F := by
  have hs : underNull T ≫ V = algebraSection q A :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ hnull _ _ fun _ _ ↦ rfl
  have hsec : IsOperadMap (𝟙 NFin.{u}) q (underNull T ≫ V) :=
    (congrArg (IsOperadMap _ _) hs).mpr (isOperadMap_algebraSection q A)
  have hA : algebraOfOperadMap hsec = A :=
    Subtype.ext ((congrArg (homVertexEquiv _ _) hs).trans (Equiv.apply_symm_apply _ _))
  subst hA
  refine ⟨commutativeModules.insertion (underPush T) (underNull T) V
    ((congrArg (underPush T ≫ ·) hV).trans rfl)
    (fun Δ p hp ↦ ?_) (fun x p _ hp ↦ hinert _ hp) hsec,
    commutativeModules.insertion_proj _ _ _ _ _ _ _, fun n y Δ p p' h ↦
      congrArg (fun z ↦ V.app Δ ((underPush T).app Δ z)) (Subtype.ext h.symm)⟩
  exact (hnull _ _ fun i ↦ (hp i).comp_left.comp_left).trans
    (congrArg (fun φ : NFin.{u} ⟶ C ↦ φ.app Δ (semiInertArrows.target.app Δ p.1.2)) hs).symm

namespace HasPushedValues

variable {V : nerve (Under T) ⟶ C} {F : nerve (Under T) ⟶ (commutativeModulesOver q A : SSet.{u})}
  (h : HasPushedValues q A V F)

include h

/-- The chain of pointed sets of a simplex. -/
theorem chain_eq {n : SimplexCategoryᵒᵖ} (y : (nerve (Under T)).obj n) :
    CommutativeModuleSimplex.chain (F.app n y).1 =
      SSet.yonedaEquiv.symm y ≫ nerveMap (Under.forget T) :=
  SSet.yonedaEquiv.injective ((congrArg (fun φ ↦ φ.app n y) h.1).trans
    ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((nerveMap (Under.forget T)).app n)
      (Equiv.apply_symm_apply SSet.yonedaEquiv y))).symm)

/-- The values of a simplex. -/
theorem map_eq {n : SimplexCategoryᵒᵖ} (y : (nerve (Under T)).obj n) {Δ : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (CommutativeModuleSimplex.chain (F.app n y).1)
      semiInertArrows.source : SSet.{u}).obj Δ) :
    (CommutativeModuleSimplex.map (F.app n y).1).app Δ p = V.app Δ ((underPush T).app Δ
      ⟨((SSet.yonedaEquiv.symm y).app Δ p.1.1, p.1.2),
        (congrArg (fun φ : stdSimplex.{u}.obj n.unop ⟶ NFin.{u} ↦ φ.app Δ p.1.1)
          (h.chain_eq y)).symm.trans p.2⟩) :=
  h.2 n y Δ p _ rfl

/-- The edges over inert maps are coCartesian. -/
theorem isCoCartesianEdge [InnerFibration q]
    (hinert : ∀ e, NFin.IsInertEdge ((nerveMap (Under.forget T)).app _ e) →
      IsCoCartesianEdge q (V.app (op ⦋1⦌) e))
    (e : (nerve (Under T)) _⦋1⦌) (he : NFin.IsInertEdge ((nerveMap (Under.forget T)).app _ e)) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) (F.app _ e) := by
  have hp : (commutativeModulesOver.proj q A).app _ (F.app _ e) =
      (nerveMap (Under.forget T)).app _ e := congrArg (fun φ ↦ φ.app _ e) h.1
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A)
    (commutativeModules.isCoCartesianEdge_proj_of_inert _ (hp.symm ▸ he) fun s hs hT ↦ ?_)
  obtain ⟨T, hT⟩ := hT
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective T
  refine (congrArg (IsCoCartesianEdge q) (h.map_eq e _)).mpr (hinert _ ?_)
  exact (congrArg NFin.IsInertEdge hT).mpr fun j ↦ ⟨j, rfl, fun _ h ↦ Option.some.inj h⟩

/-- The object of a map lies over its target. -/
theorem mem_fibre (f : Under T) : F.app (op ⦋0⦌) (nerveEquiv.symm f) ∈
    (fibre (commutativeModulesOver.proj q A) (nerveEquiv.symm f.right)).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm f)) h.1).trans
    (nerveEquiv.injective rfl))

end HasPushedValues

/-! ### Two points -/

namespace TwoPointed

/-- The injective maps out of `⟨2⟩` as maps out of `⟨2⟩`. -/
abbrev toUnder : TwoPointed.{u} ⥤ Under (FinPtd.of.{u} 2) :=
  MorphismProperty.Under.forget _ _ _

/-- The active maps to `⟨1⟩`, as maps under `⟨2⟩`. -/
def toFold : toUnder.{u} ⟶ (Functor.const _).obj (Under.mk (FinPtd.fold.{u} 2)) where
  app P := Under.homMk (fun _ ↦ some (0 : Fin 1)) (by
    funext i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i)
    change (P.hom i).bind _ = some (0 : Fin 1)
    rw [hj]
    rfl)
  naturality P P' u := Under.UnderMorphism.ext (by
    funext i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (u.prop_hom_right i)
    change (u.right i).bind _ = some (0 : Fin 1)
    rw [hj]
    rfl)

end TwoPointed

/-- **The diagram of a pair of modules** given by its values. -/
theorem HasPushedValues.modulePair_eq {V : nerve (Under (FinPtd.of.{u} 2)) ⟶ C}
    {F : nerve (Under (FinPtd.of.{u} 2)) ⟶ (commutativeModulesOver q A : SSet.{u})}
    (h : HasPushedValues q A V F)
    (hX : F.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.of.{u} 2)))) ∈
      (fibre (commutativeModulesOver.proj q A) (NFin.pt 2)).obj (op ⦋0⦌)) :
    modulePair q A ⟨_, hX⟩ = nerveMap TwoPointed.toUnder ≫ V := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine (h.map_eq _ _).trans (congrArg (V.app d) ?_)
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end InfinityCat
