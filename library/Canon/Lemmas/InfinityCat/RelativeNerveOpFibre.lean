import Canon.Lemmas.InfinityCat.Monadicity.FinalSection

/-!
# The relative nerve of an opposite diagram, turned around

For a diagram `D` the opposite of the relative nerve of `D` followed by opposites lies over the
opposite of the nerve of the index category.  Its fibre over an object is the value of `D`, and
its edges over a morphism `φ : X ⟶ Y`, from a vertex `y` over `Y` to a vertex `x` over `X`, are
as many as the edges from `y` to the image of `x` under `φ`.

## Main results

* `InfinityCat.opFibreIso`: the fibre over an object is the value.
* `InfinityCat.exists_edge_opValueIncl_iff`: the edges over a morphism.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity (valueIncl constFamily objVertex homEdge)

namespace InfinityCat

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

/-- The fibre of an opposite map is the opposite of the fibre. -/
def fibreOpIso {X S : SSet.{u}} (p : X ⟶ S) (v : S _⦋0⦌) :
    (fibre p v : SSet.{u}).op ≅ (fibre (opFunctor.map p) (opObjEquiv.symm v) : SSet.{u}) :=
  NatIso.ofComponents (fun _ => (Equiv.subtypeEquivRight (p := fun x => x ∈ (fibre p v).obj _)
    (q := fun x => x ∈ (fibre (opFunctor.map p) (opObjEquiv.symm v)).obj _) fun x => by
      change p.app _ x ∈ (Subcomplex.ofSimplex v).obj _ ↔
        (opFunctor.map p).app _ x ∈ (Subcomplex.ofSimplex (opObjEquiv.symm v)).obj _
      rw [Subcomplex.mem_ofSimplex_obj_iff, Subcomplex.mem_ofSimplex_obj_iff]
      refine ⟨fun ⟨f, hf⟩ => ⟨f, Eq.trans ?_ hf⟩, fun ⟨f, hf⟩ => ⟨f, Eq.trans ?_ hf⟩⟩ <;>
        exact congrArg (fun g => S.map g v)
          (Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))).toIso)
    fun _ => rfl

variable {I : Type u} [SmallCategory I] (D : I ⥤ SSet.{u}) {X Y : I}

/-- The fibre over an object is the value there. -/
def opFibreIso (X : I) :
    D.obj X ≅ (fibre (opFunctor.map (Export.relativeNerve.proj (D ⋙ opFunctor)))
      (opObjEquiv.symm (objVertex X)) : SSet.{u}) :=
  (opFunctorCompOpFunctorIso.app (D.obj X)).symm ≪≫
    opFunctor.mapIso (Monadicity.fibreValueIso (D ⋙ opFunctor) (𝟙 _) X) ≪≫
      fibreOpIso (Export.relativeNerve.proj (D ⋙ opFunctor) ≫ 𝟙 _) (objVertex X)

/-- The inclusion of a value, over its object. -/
def opValueIncl (X : I) : D.obj X ⟶ (relativeNerve (D ⋙ opFunctor)).op :=
  opFunctorCompOpFunctorIso.inv.app (D.obj X) ≫ opFunctor.map (valueIncl (D ⋙ opFunctor) X)

/-- The inclusion of a value lies over its object. -/
theorem opValueIncl_proj (X : I) :
    opValueIncl D X ≫ opFunctor.map (Export.relativeNerve.proj (D ⋙ opFunctor)) =
      SSet.const (opObjEquiv.symm (objVertex X)) := by
  rw [opValueIncl, Category.assoc, ← opFunctor.map_comp, Monadicity.valueIncl_proj]
  ext n x
  exact congrArg (fun g => (nerve I).map g (objVertex X))
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- An edge of the relative nerve over a morphism has as its last component an edge from the image
of its source to its target. -/
theorem lastValue_edge {F : I ⥤ SSet.{u}} {φ : X ⟶ Y} (s : RelativeNerveSimplex F ⦋1⦌)
    (hc : s.chain = homEdge φ) (a : (F.obj X) _⦋0⦌) (b : (F.obj Y) _⦋0⦌)
    (h₁ : (relativeNerve F).δ 1 s = (valueIncl F X).app _ a)
    (h₀ : (relativeNerve F).δ 0 s = (valueIncl F Y).app _ b) :
    ∃ e : (F.obj Y) _⦋1⦌, (F.obj Y).δ 1 e = (F.map φ).app _ a ∧ (F.obj Y).δ 0 e = b := by
  obtain ⟨c, g, hg⟩ := s
  obtain rfl : c = homEdge φ := hc
  refine ⟨g ⦋1⦌ (𝟙 _), ?_, ?_⟩
  · have ha : g ⦋0⦌ (SimplexCategory.δ 1 ≫ 𝟙 ⦋1⦌) = a := by
      refine eq_of_heq ((congr_arg_heq (g ⦋0⦌) ?_).trans
        ((congr_arg_heq (fun t : RelativeNerveSimplex F ⦋0⦌ => t.family ⦋0⦌ (𝟙 _)) h₁).trans
          ((Monadicity.map_eqToHom_heq F rfl _).symm.trans (heq_of_eq (Monadicity.lastValue_valueIncl X a)))))
      rw [Category.comp_id, Category.id_comp]
      rfl
    refine (hg ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) (𝟙 _)).symm.trans ?_
    exact congrArg ((F.map φ).app (op ⦋0⦌)) ha
  · have hb : g ⦋0⦌ (SimplexCategory.δ 0 ≫ 𝟙 ⦋1⦌) = b := by
      refine eq_of_heq ((congr_arg_heq (g ⦋0⦌) ?_).trans
        ((congr_arg_heq (fun t : RelativeNerveSimplex F ⦋0⦌ => t.family ⦋0⦌ (𝟙 _)) h₀).trans
          ((Monadicity.map_eqToHom_heq F rfl _).symm.trans (heq_of_eq (Monadicity.lastValue_valueIncl Y b)))))
      rw [Category.comp_id, Category.id_comp]
      rfl
    refine (hg ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) (𝟙 _)).symm.trans ?_
    refine (congrArg ((F.map _).app (op ⦋0⦌)) hb).trans ?_
    exact (congrArg (fun f => (F.map f).app (op ⦋0⦌) b)
      ((homEdge φ).map_id 1)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.map_id Y) _) b)

/-- The components of the edge of the relative nerve given by an edge out of an image. -/
def outEdgeComponent {F : I ⥤ SSet.{u}} (φ : X ⟶ Y) (a : (F.obj X) _⦋0⦌) (e : (F.obj Y) _⦋1⦌)
    {k : SimplexCategory} (θ : k ⟶ ⦋1⦌) :
    (j : Fin 2) → (F.obj ((homEdge φ).obj j)).obj (op k) := fun j =>
  match j with
  | 0 => (F.obj X).map (SimplexCategory.const k ⦋0⦌ 0).op a
  | 1 => (F.obj Y).map θ.op e

/-- The edge of the relative nerve over a morphism given by an edge out of an image. -/
def nerveEdge {F : I ⥤ SSet.{u}} (φ : X ⟶ Y) (a : (F.obj X) _⦋0⦌) (e : (F.obj Y) _⦋1⦌)
    (he : (F.obj Y).δ 1 e = (F.map φ).app _ a) : RelativeNerveSimplex F ⦋1⦌ where
  chain := homEdge φ
  family _ θ := outEdgeComponent φ a e θ (θ.toOrderHom (Fin.last _))
  compat k l ψ θ := by
    have key : ∀ (i j : Fin 2) (hij : i ≤ j), θ.toOrderHom (ψ.toOrderHom (Fin.last l.len)) = i →
        θ.toOrderHom (Fin.last k.len) = j →
        (F.map ((homEdge φ).map (homOfLE hij))).app (op l) (outEdgeComponent φ a e (ψ ≫ θ) i) =
          (F.obj ((homEdge φ).obj j)).map ψ.op (outEdgeComponent φ a e θ j) := by
      intro i j hij hi hj
      fin_cases i <;> fin_cases j
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((congrArg F.map ((homEdge φ).map_id 0)).trans (F.map_id X)) _) _).trans ?_
        refine Eq.trans ?_ ((F.obj X).map_comp_apply _ _ a)
        exact congrArg (fun g => (F.obj X).map g a)
          (Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))
      · change (F.map φ).app (op l) ((F.obj X).map _ a) = (F.obj Y).map ψ.op ((F.obj Y).map θ.op e)
        rw [NatTrans.naturality_apply (F.map φ), ← he]
        refine ((F.obj Y).map_comp_apply _ _ e).symm.trans
          (Eq.trans ?_ ((F.obj Y).map_comp_apply _ _ e))
        refine congrArg (fun g => (F.obj Y).map g e) (Quiver.Hom.unop_inj
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_))))
        have ht := θ.toOrderHom.monotone (ψ.toOrderHom.monotone (Fin.le_last t))
        rw [hi] at ht
        exact (le_antisymm ht (Fin.zero_le _)).symm
      · exact absurd hij (by decide)
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((congrArg F.map ((homEdge φ).map_id 1)).trans (F.map_id Y)) _) _).trans ?_
        exact (F.obj Y).map_comp_apply _ _ e
    exact key _ _ (θ.toOrderHom.monotone (Fin.le_last _)) rfl rfl

/-- The edge given by an edge out of an image starts at the vertex and ends at its end. -/
theorem δ_nerveEdge {F : I ⥤ SSet.{u}} (φ : X ⟶ Y) (a : (F.obj X) _⦋0⦌) (e : (F.obj Y) _⦋1⦌)
    (he : (F.obj Y).δ 1 e = (F.map φ).app _ a) :
    (relativeNerve F).δ 1 (nerveEdge φ a e he) = (valueIncl F X).app _ a ∧
      (relativeNerve F).δ 0 (nerveEdge φ a e he) = (valueIncl F Y).app _ ((F.obj Y).δ 0 e) := by
  constructor <;> refine Monadicity.simplex_ext (ComposableArrows.ext₀ rfl) fun k θ => ?_
  all_goals
    refine eq_of_heq ((Monadicity.map_eqToHom_heq F _ _).trans
      (HEq.trans ?_ (Monadicity.map_eqToHom_heq F _ _).symm))
  · have hj : (θ ≫ SimplexCategory.δ 1).toOrderHom (Fin.last k.len) = (0 : Fin 2) :=
      congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        (Subsingleton.elim (α := Fin 1) (θ.toOrderHom (Fin.last k.len)) 0)
    refine (congr_arg_heq (outEdgeComponent φ a e (θ ≫ SimplexCategory.δ 1)) hj).trans
      (heq_of_eq ?_)
    exact congrArg (fun g => (F.obj X).map g a)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))
  · have hj : (θ ≫ SimplexCategory.δ 0).toOrderHom (Fin.last k.len) = (1 : Fin 2) :=
      congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        (Subsingleton.elim (α := Fin 1) (θ.toOrderHom (Fin.last k.len)) 0)
    refine (congr_arg_heq (outEdgeComponent φ a e (θ ≫ SimplexCategory.δ 0)) hj).trans
      (heq_of_eq ?_)
    exact (F.obj Y).map_comp_apply _ _ e

/-- The edges over a morphism `φ : X ⟶ Y` from a vertex `y` over `Y` to a vertex `x` over `X` come
from, and give, edges from `y` to the image of `x`. -/
theorem exists_edge_opValueIncl_iff (φ : X ⟶ Y) (x : (D.obj X) _⦋0⦌) (y : (D.obj Y) _⦋0⦌) :
    (∃ e : (relativeNerve (D ⋙ opFunctor)).op _⦋1⦌,
      (relativeNerve (D ⋙ opFunctor)).op.δ 1 e = (opValueIncl D Y).app _ y ∧
      (relativeNerve (D ⋙ opFunctor)).op.δ 0 e = (opValueIncl D X).app _ x ∧
      (opFunctor.map (Export.relativeNerve.proj (D ⋙ opFunctor))).app _ e =
        opObjEquiv.symm (homEdge φ)) ↔
    ∃ e : (D.obj Y) _⦋1⦌, (D.obj Y).δ 1 e = y ∧ (D.obj Y).δ 0 e = (D.map φ).app _ x := by
  constructor
  · rintro ⟨e, hy, hx, hc⟩
    rw [SSet.op_δ] at hy hx
    obtain ⟨s, h₁, h₀⟩ := lastValue_edge (F := D ⋙ opFunctor) (φ := φ)
      (show RelativeNerveSimplex (D ⋙ opFunctor) ⦋1⦌ from opObjEquiv e) hc
      (opObjEquiv.symm x) (opObjEquiv.symm y) hx hy
    refine ⟨opObjEquiv s, ?_, ?_⟩
    · rw [δ_opObjEquiv]
      exact congrArg opObjEquiv h₀
    · rw [δ_opObjEquiv]
      exact congrArg opObjEquiv h₁
  · rintro ⟨e, hy, hx⟩
    have he : ((D ⋙ opFunctor).obj Y).δ 1 (opObjEquiv.symm e) =
        ((D ⋙ opFunctor).map φ).app _ (opObjEquiv.symm x) := by
      refine (SSet.op_δ (D.obj Y) 1 _).trans ?_
      exact congrArg opObjEquiv.symm hx
    have he₀ : ((D ⋙ opFunctor).obj Y).δ 0 (opObjEquiv.symm e) = opObjEquiv.symm y :=
      (SSet.op_δ (D.obj Y) 0 _).trans (congrArg opObjEquiv.symm hy)
    obtain ⟨h₁, h₀⟩ := δ_nerveEdge φ _ _ he
    refine ⟨opObjEquiv.symm (nerveEdge φ _ _ he), ?_, ?_, rfl⟩
    · rw [SSet.op_δ]
      exact h₀.trans (congrArg ((valueIncl (D ⋙ opFunctor) Y).app _) he₀)
    · rw [SSet.op_δ]
      exact h₁

end

end InfinityCat
