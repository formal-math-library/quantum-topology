import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Homotopies in the simplicial category of left fibrations

An edge of a mapping object of the simplicial category of left fibrations is a homotopy over the
base, and pullback of a left fibration is a pullback square.

## Main results

* `InfinityCat.exists_homotopy_of_sHomEdge`, `InfinityCat.exists_sHomEdge_of_mapOverHomotopy`
* `InfinityFoundations.isPullback_pullbackOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
  Opposite

noncomputable section

namespace InfinityFoundations

/-- The projection of a pullback to the map that is pulled back. -/
def pullbackOverMap {S T : SSet.{u}} (f : T ⟶ S) (X : Over S) :
    (pullbackOver f X).left ⟶ X.left :=
  (fibreProduct f X).ι ≫ fst X.left T

/-- The pullback of a map over the base, after projection, is the map. -/
theorem underlying_pullback_map_left {S T : SSet.{u}} (f : T ⟶ S) {X Y : SSet.LFib S}
    (g : X ⟶ Y) :
    (show (pullbackOver f X.obj).left ⟶ (pullbackOver f Y.obj).left from
      ((CoherentNerve.underlying (pullbackEnrichedFunctor f)).map g).hom.left) ≫
        pullbackOverMap f Y.obj = pullbackOverMap f X.obj ≫ g.hom.left := by
  ext d p
  rfl

/-- The pullback of a map over the base lies over the new base. -/
theorem underlying_pullback_map_hom {S T : SSet.{u}} (f : T ⟶ S) {X Y : SSet.LFib S}
    (g : X ⟶ Y) :
    (show (pullbackOver f X.obj).left ⟶ (pullbackOver f Y.obj).left from
      ((CoherentNerve.underlying (pullbackEnrichedFunctor f)).map g).hom.left) ≫
        (pullbackOver f Y.obj).hom = (pullbackOver f X.obj).hom :=
  Over.w ((CoherentNerve.underlying (pullbackEnrichedFunctor f)).map g).hom

/-- The pullback of a map over the base is a pullback square. -/
theorem isPullback_pullbackOver {S T : SSet.{u}} (f : T ⟶ S) (X : Over S) :
    IsPullback (pullbackOverMap f X) (pullbackOver f X).hom X.hom f :=
  IsPullback.of_forall_isPullback_app fun _ => (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun p => p.2,
      fun _ _ h => Subtype.ext (Prod.ext h.1 h.2),
      fun a b h => ⟨⟨(a, b), h⟩, rfl, rfl⟩⟩

end InfinityFoundations

namespace InfinityCat

variable {B : SSet.{u}} {X Y : SSet.LFib B} {f g : X ⟶ Y}

/-- An edge of a mapping object is a homotopy over the base between its ends. -/
theorem exists_homotopy_of_sHomEdge (e : (sHom X Y) _⦋1⦌)
    (h₁ : (sHom X Y).δ 1 e = homEquiv' X Y f) (h₀ : (sHom X Y).δ 0 e = homEquiv' X Y g) :
    ∃ H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left, H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧
      ι₀ ≫ H = f.hom.left ∧ ι₁ ≫ H = g.hom.left := by
  refine ⟨((overSHomIsoMapOver X.obj Y.obj).hom.app (op ⦋1⦌) e).1,
    ((overSHomIsoMapOver X.obj Y.obj).hom.app (op ⦋1⦌) e).2, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₁) x
  · refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₀) x

/-- A homotopy over the base is an edge of the mapping object between its ends. -/
theorem exists_sHomEdge_of_mapOverHomotopy (H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left)
    (hH : H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom) (H₀ : ι₀ ≫ H = f.hom.left)
    (H₁ : ι₁ ≫ H = g.hom.left) :
    ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  refine ⟨overSHomOfMap (n := op ⦋1⦌) H hH, Subtype.ext (Functor.functorHom_ext fun d θ => ?_),
    Subtype.ext (Functor.functorHom_ext fun d θ => ?_)⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (congrArg (fun φ : X.obj.left ⟶ Y.obj.left => φ.app d x) H₀)
    exact congrArg (fun t => H.app d (x, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (0 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Eq.trans ?_ (congrArg (fun φ : X.obj.left ⟶ Y.obj.left => φ.app d x) H₁)
    exact congrArg (fun t => H.app d (x, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (1 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)

end InfinityCat

end
