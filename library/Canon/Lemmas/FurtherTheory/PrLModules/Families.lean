import Canon.InfinityCat.PrLModules
import Canon.Lemmas.FurtherTheory.PrLModules.Classes
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CommutativeModules.PointedFamily

/-!
# The family of a module on the marked pointed sets

A simplex of modules over `⟨1⟩` gives a map on the nerve of the pointed sets with a marked point
times the simplex.  For a module it is a map out of the marked pointed sets that agrees with the
algebra on those marked at the base point, and for a map of modules a transformation of these,
whose components commute with the values at arrows.

## Main definitions and results

* `FurtherTheory.moduleMap`, `FurtherTheory.markedMap`: the families of simplices and of modules.
* `FurtherTheory.componentEdge`, `FurtherTheory.opMap_naturality`: transformations.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace FurtherTheory

section Transformations

variable {K : SSet.{u + 1}} (Φ : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrLTensor.{w, u})

/-- The map at an end of a transformation. -/
def endMap (i : Fin 2) : K ⟶ PrLTensor.{w, u} :=
  lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ Φ

/-- Its value at an edge. -/
theorem endMap_app_edge (i : Fin 2) (s : K _⦋1⦌) :
    (endMap Φ i).app (op ⦋1⦌) s = Φ.app (op ⦋1⦌) (s, CatTransfer.intervalEdge i i le_rfl) :=
  congrArg (fun t => Φ.app (op ⦋1⦌) (s, t))
    ((congrArg (fun g => (Δ[1] : SSet.{u + 1}).map (Quiver.Hom.op g)
      (SSet.stdSimplex.obj₀Equiv.symm i))
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)).trans (CatTransfer.intervalEdge_self i).symm)

/-- The component of a transformation at a vertex. -/
def componentEdge (x : K _⦋0⦌) : Edge ((endMap Φ 0).app _ x) ((endMap Φ 1).app _ x) :=
  Edge.mk (Φ.app (op ⦋1⦌) (K.σ 0 x, CatTransfer.intervalEdge 0 1 zero_le_one))
    ((δ_naturality_apply Φ 1 _).symm.trans (congrArg (Φ.app (op ⦋0⦌))
      (Prod.ext (δ_comp_σ_succ_apply 0 x)
        ((CatTransfer.δ_intervalEdge 0 1 zero_le_one).1.trans
          (congrArg (fun g => (Δ[1] : SSet.{u + 1}).map (Quiver.Hom.op g)
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _) _))))))
    ((δ_naturality_apply Φ 0 _).symm.trans (congrArg (Φ.app (op ⦋0⦌))
      (Prod.ext (δ_comp_σ_self_apply 0 x)
        ((CatTransfer.δ_intervalEdge 0 1 zero_le_one).2.trans
          (congrArg (fun g => (Δ[1] : SSet.{u + 1}).map (Quiver.Hom.op g)
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
            (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _) _))))))

/-- The components commute with the values at edges. -/
theorem opMap_naturality {x y : K _⦋0⦌} (e : Edge x y) (a : OpCls ((endMap Φ 0).app _ x)) :
    opMap (componentEdge Φ y) (opMap (e.map (endMap Φ 0)) a) =
      opMap (e.map (endMap Φ 1)) (opMap (componentEdge Φ x) a) := by
  obtain ⟨s, rfl, rfl⟩ := e
  have h₀₁ : ((SSet.yonedaEquiv.symm s : (Δ[1] : SSet.{u + 1}) ⟶ K)).app (op ⦋1⦌)
      (CatTransfer.intervalEdge 0 1 zero_le_one) = s := by
    rw [CatTransfer.intervalEdge_zero_one]
    exact SSet.yonedaEquiv.apply_symm_apply s
  have hσ : ∀ i : Fin 2, ((SSet.yonedaEquiv.symm s : (Δ[1] : SSet.{u + 1}) ⟶ K)).app (op ⦋1⦌)
      (CatTransfer.intervalEdge i i le_rfl) = K.σ 0
        (((SSet.yonedaEquiv.symm s : (Δ[1] : SSet.{u + 1}) ⟶ K)).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm i)) := fun i => by
    rw [CatTransfer.intervalEdge_self]
    exact σ_naturality_apply _ 0 _
  obtain ⟨hv₀, hv₁⟩ := CatTransfer.symm_app_vertex (Edge.mk' s)
  obtain ⟨g, ⟨p⟩, ⟨q⟩⟩ := CatTransfer.exists_compStruct_square
    (((SSet.yonedaEquiv.symm s : (Δ[1] : SSet.{u + 1}) ⟶ K) ▷ Δ[1]) ≫ Φ)
    (e₀ := (Edge.mk' s).map (endMap Φ 0)) (e₁ := componentEdge Φ _)
    (f₀ := componentEdge Φ _) (f₁ := (Edge.mk' s).map (endMap Φ 1))
    ((congrArg (fun r => Φ.app (op ⦋1⦌) (r, CatTransfer.intervalEdge 0 0 le_rfl)) h₀₁).trans
      (endMap_app_edge Φ 0 s).symm)
    (congrArg (fun r => Φ.app (op ⦋1⦌) (r, CatTransfer.intervalEdge 0 1 zero_le_one))
      ((hσ 1).trans (congrArg (K.σ 0) hv₁)))
    (congrArg (fun r => Φ.app (op ⦋1⦌) (r, CatTransfer.intervalEdge 0 1 zero_le_one))
      ((hσ 0).trans (congrArg (K.σ 0) hv₀)))
    ((congrArg (fun r => Φ.app (op ⦋1⦌) (r, CatTransfer.intervalEdge 1 1 le_rfl)) h₀₁).trans
      (endMap_app_edge Φ 1 s).symm)
  exact (opMap_comp p a).symm.trans (opMap_comp q a)

end Transformations

section Families

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The family of a simplex of modules over `⟨1⟩`, on the marked pointed sets. -/
def familyMap {n : SimplexCategory} (z : CommutativeModuleSimplex q n)
    (hc : z.chain = SSet.const (NFin.pt 1)) :
    nerve MarkedPointed.{u} ⊗ SSet.stdSimplex.{u}.obj n ⟶ C :=
  Subcomplex.lift (lift (snd _ _) (fst _ _ ≫ nerveMap MarkedPointed.toArrows))
    (by
      rintro d _ ⟨⟨y, θ⟩, rfl⟩
      exact MarkedPointed.mem_matchedPairs_congr hc.symm
        (MarkedPointed.mem_matchedPairs_toArrows θ y)) ≫ z.map

/-- It lies over the targets. -/
theorem familyMap_proj {n : SimplexCategory} (z : CommutativeModuleSimplex q n)
    (hc : z.chain = SSet.const (NFin.pt 1)) :
    familyMap z hc ≫ q = fst _ _ ≫ MarkedPointed.target :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) z.map_proj).trans rfl)

/-- At the sets marked at the base point it is given by the algebras. -/
theorem familyMap_app_null {n : SimplexCategory} (z : CommutativeModuleSimplex q n)
    (hc : z.chain = SSet.const (NFin.pt 1)) {d : SimplexCategoryᵒᵖ}
    {y : (nerve MarkedPointed.{u}).obj d} (hy : y ∈ MarkedPointed.null.obj d)
    (θ : (SSet.stdSimplex.{u}.obj n).obj d) :
    (familyMap z hc).app d (y, θ) =
      (algebraEval q).app d (z.algebra.app d θ, MarkedPointed.target.app d y) :=
  z.map_null d _ hy

/-- At each vertex inert arrows go to coCartesian edges. -/
theorem isInertPreserving_familyMap {n : SimplexCategory} (z : CommutativeModuleSimplex q n)
    (hc : z.chain = SSet.const (NFin.pt 1)) (v : (SSet.stdSimplex.{u}.obj n) _⦋0⦌) :
    MarkedPointed.IsInertPreserving q (lift (𝟙 _) (SSet.const v) ≫ familyMap z hc) :=
  fun _ he => z.map_inert v _
    (congrArg (fun g => (SSet.stdSimplex.{u}.obj n).map (Quiver.Hom.op g) v)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) he

/-- At the identities of `⟨1⟩` it is the forgetful map. -/
theorem familyMap_app_base {n : SimplexCategory} (z : CommutativeModuleSimplex q n)
    (hc : z.chain = SSet.const (NFin.pt 1)) :
    (familyMap z hc).app (op n) ((SSet.const MarkedPointed.base :
        SSet.stdSimplex.{u}.obj n ⟶ nerve MarkedPointed.{u}).app (op n)
          (SSet.stdSimplex.objEquiv.symm (𝟙 n)), SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      (commutativeModules.forget q).app (op n) z := by
  refine congrArg (z.map.app (op n)) (Subtype.ext (Prod.ext rfl ?_))
  change (SSet.const MarkedPointed.base ≫ nerveMap MarkedPointed.toArrows).app (op n)
    (SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      semiInertArrows.diagonal.app (op n) (SSet.yonedaEquiv z.chain)
  rw [hc]
  change _ = ((SSet.const (NFin.pt 1) : SSet.stdSimplex.{u}.obj n ⟶ NFin.{u}) ≫
    semiInertArrows.diagonal).app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  rw [SSet.const_comp, SSet.const_comp]
  exact congrArg (fun v => (SSet.const v : SSet.stdSimplex.{u}.obj n ⟶ semiInertArrows.{u}).app
    (op n)
    (SSet.stdSimplex.objEquiv.symm (𝟙 n))) (ComposableArrows.ext₀ rfl)

end Families

section Modules

variable (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌)

/-- The modules over `A`. -/
abbrev Modules : SSet.{u + 1} := underlying (commutativeModulesOver.proj proj.{w, u} A)

variable {A}

/-- Membership in a fibre at a simplex. -/
theorem eq_of_mem_fibre {X S : SSet.{u}} {p : X ⟶ S} {s : S _⦋0⦌} {d : SimplexCategoryᵒᵖ}
    {x : X.obj d} (hx : x ∈ (fibre p s).obj d) :
    p.app d x = (SSet.const s : X ⟶ S).app d x := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  exact hf.symm.trans (congrArg (fun g => S.map (Quiver.Hom.op g) s)
    (Subsingleton.elim (α := d.unop ⟶ ⦋0⦌) _ _))

/-- The chain of a simplex of modules over `A` stays at `⟨1⟩`. -/
theorem chain_module {n : SimplexCategory} (x : (Modules A).obj (op n)) :
    (x.1.1 : CommutativeModuleSimplex proj.{w, u} n).chain = SSet.const (NFin.pt 1) :=
  SSet.yonedaEquiv.injective (eq_of_mem_fibre x.2)

/-- Its algebras are constantly `A`. -/
theorem algebra_module {n : SimplexCategory} (x : (Modules A).obj (op n)) :
    (x.1.1 : CommutativeModuleSimplex proj.{w, u} n).algebra = SSet.const A :=
  SSet.yonedaEquiv.injective (eq_of_mem_fibre x.1.2)

/-- The family of a simplex of modules over `A`. -/
def moduleMap {n : SimplexCategory} (x : (Modules A).obj (op n)) :
    nerve MarkedPointed.{u + 1} ⊗ SSet.stdSimplex.{u + 1}.obj n ⟶ PrLTensor.{w, u} :=
  familyMap (x.1.1 : CommutativeModuleSimplex proj.{w, u} n) (chain_module x)

/-- The map of a module on the marked pointed sets. -/
def markedMap (m : (Modules A) _⦋0⦌) : nerve MarkedPointed.{u + 1} ⟶ PrLTensor.{w, u} :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ moduleMap m

/-- It lies over the targets. -/
theorem markedMap_proj (m : (Modules A) _⦋0⦌) :
    markedMap m ≫ proj.{w, u} = MarkedPointed.target :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (familyMap_proj _ (chain_module m))).trans rfl)

/-- At the sets marked at the base point it is the algebra. -/
theorem markedMap_app_null (m : (Modules A) _⦋0⦌) {d : SimplexCategoryᵒᵖ}
    {y : (nerve MarkedPointed.{u + 1}).obj d} (hy : y ∈ MarkedPointed.null.obj d) :
    (markedMap m).app d y =
      (algebraSection proj.{w, u} A).app d (MarkedPointed.target.app d y) := by
  refine (familyMap_app_null _ (chain_module m) hy _).trans ?_
  rw [algebra_module m]
  rfl

/-- Inert arrows go to coCartesian edges. -/
theorem isInertPreserving_markedMap (m : (Modules A) _⦋0⦌) :
    MarkedPointed.IsInertPreserving proj.{w, u} (markedMap m) :=
  isInertPreserving_familyMap _ _ _

/-- At the identity of `⟨1⟩` it is the underlying object. -/
theorem markedMap_app_base (m : (Modules A) _⦋0⦌) :
    (markedMap m).app (op ⦋0⦌) MarkedPointed.base = ((moduleForget proj.{w, u} A).app _ m).1 := by
  refine Eq.trans ?_ (familyMap_app_base (m.1.1 : CommutativeModuleSimplex proj.{w, u} ⦋0⦌)
    (chain_module m))
  refine congrArg ((moduleMap m).app (op ⦋0⦌)) (Prod.ext ?_ ?_)
  · exact (congrArg (fun g => (nerve MarkedPointed.{u + 1}).map (Quiver.Hom.op g)
      MarkedPointed.base) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _))).trans
        (Functor.map_id_apply (nerve MarkedPointed.{u + 1}) _ _) |>.symm
  · exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The ends of the family of a map of modules are the families of its ends. -/
theorem endMap_moduleMap {m m' : (Modules A) _⦋0⦌} (e : Edge m m') :
    endMap (moduleMap e.edge) 0 = markedMap m ∧ endMap (moduleMap e.edge) 1 = markedMap m' := by
  obtain ⟨s, rfl, rfl⟩ := e
  constructor <;>
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    refine congrArg (fun θ => (moduleMap s).app d (y, θ)) ?_
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext t
    rfl

/-- The component at the identity of `⟨1⟩` is the underlying edge. -/
theorem componentEdge_base {m m' : (Modules A) _⦋0⦌} (e : Edge m m') :
    (componentEdge (moduleMap e.edge) MarkedPointed.base).edge =
      ((moduleForget proj.{w, u} A).app _ e.edge).1 := by
  refine Eq.trans ?_ (familyMap_app_base (e.edge.1.1 : CommutativeModuleSimplex proj.{w, u} ⦋1⦌)
    (chain_module e.edge))
  refine congrArg ((moduleMap e.edge).app (op ⦋1⦌)) (Prod.ext ?_ CatTransfer.intervalEdge_zero_one)
  exact congrArg (fun g => (nerve MarkedPointed.{u + 1}).map (Quiver.Hom.op g) MarkedPointed.base)
    (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

/-- The component at a set marked at the base point is degenerate. -/
theorem componentEdge_null {m m' : (Modules A) _⦋0⦌} (e : Edge m m')
    {y : (nerve MarkedPointed.{u + 1}) _⦋0⦌} (hy : y ∈ MarkedPointed.null.obj (op ⦋0⦌)) :
    (componentEdge (moduleMap e.edge) y).edge =
      PrLTensor.{w, u}.σ 0 ((algebraSection proj.{w, u} A).app _
        (MarkedPointed.target.app _ y)) := by
  refine (familyMap_app_null _ (chain_module e.edge)
    (MarkedPointed.null.map (SimplexCategory.σ 0).op hy) _).trans ?_
  rw [algebra_module e.edge]
  exact σ_naturality_apply (MarkedPointed.target ≫ algebraSection proj.{w, u} A) 0 y

end Modules

end FurtherTheory
