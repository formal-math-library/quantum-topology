import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.CorepresentedFamilies

/-!
# Arrows out of an object over a diagram of cycles

Let `H` be a functor to the cycles of degree zero of a differential graded category.  The families
of chains in the complexes of morphisms from an object `a` to its values are a diagram of simplicial
sets, and its relative nerve maps to the arrows out of `a` in the differential graded nerve, over
the nerve of `H`.  On a value it is the inclusion of a fibre.

## Main definitions and results

* `FurtherNotions.relativeArrows a H`: the map.
* `FurtherNotions.relativeArrows_forget`: it lies over the nerve of `H`.
* `FurtherNotions.valueIncl_relativeArrows`: its values.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.DGNerve EnrichedDGCategory
  LanglandsSpectral
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace FurtherNotions

variable {C : Type (u + 1)} [EnrichedDGCategory.{u} ℤ C] (a : C) {A : Type (u + 1)} [Category.{u} A]
  (H : A ⥤ ZeroCycles ℤ C)

/-- The diagram of the families of chains in the morphisms from an object to a functor. -/
abbrev familiesDiagram : ULiftHom.{u + 1} A ⥤ SSet.{u + 1} :=
  ULiftHom.down ⋙ H ⋙ familiesSpace a

/-- The inclusion of the vertices up to one. -/
def initialFace {n : ℕ} (j : Fin (n + 1)) : ⦋(j : ℕ)⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => ⟨t, t.isLt.trans_le j.isLt⟩, fun _ _ h => h⟩

/-- The retraction onto the vertices up to one. -/
def retraction {n : ℕ} (j : Fin (n + 1)) : ⦋n⦌ ⟶ ⦋(j : ℕ)⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => ⟨min t j, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    fun _ _ h => Fin.mk_le_mk.2 (min_le_min_right _ h)⟩

/-- A face that ends before a vertex is fixed by the retraction. -/
theorem comp_retraction_initialFace {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) {j : Fin (n + 1)}
    (h : g.toOrderHom (Fin.last m) ≤ j) : (g ≫ retraction j) ≫ initialFace j = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => Fin.ext (min_eq_left
    (Fin.le_def.1 ((g.toOrderHom.monotone (Fin.le_last t)).trans h)))))

variable {a H} {n : ℕ}

/-- The string of cycles under a simplex of the relative nerve. -/
abbrev chainString (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) :
    ComposableArrows (ZeroCycles ℤ C) n :=
  s.chain ⋙ ULiftHom.down ⋙ H

/-- The families of a simplex of the relative nerve. -/
def chainFamily (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) (j : Fin (n + 1)) :
    familySubgroup (hom (k := ℤ) a ((chainString s).obj j).as) ⦋n⦌ :=
  restrictFamily (retraction j) (s.family ⦋(j : ℕ)⦌ (initialFace j)).down

/-- The chain that a simplex of the relative nerve gives on a face. -/
def faceChain (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (hom (k := ℤ) a ((chainString s).obj (g.toOrderHom (Fin.last m))).as).X (m : ℤ) :=
  (s.family ⦋m⦌ g).down.1 m (𝟙 _)

/-- The value of the families on a face is the chain there, carried along the string. -/
theorem chainFamily_apply (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) {m : ℕ}
    (g : ⦋m⦌ ⟶ ⦋n⦌) {j : Fin (n + 1)} (h : g.toOrderHom (Fin.last m) ≤ j) :
    (chainFamily s j).1 m g =
      ((postCycle a ((chainString s).map (homOfLE h))).f m).hom (faceChain s g) := by
  have key : ∀ (g' : ⦋m⦌ ⟶ ⦋n⦌) (_ : g' = g) (h' : g'.toOrderHom (Fin.last m) ≤ j),
      ((postCycle a ((chainString s).map (homOfLE h'))).f m).hom (faceChain s g') =
        ((postCycle a ((chainString s).map (homOfLE h))).f m).hom (faceChain s g) := by
    rintro _ rfl _
    rfl
  refine Eq.trans ?_ (key _ (comp_retraction_initialFace g h)
    ((congrArg (fun f : ⦋m⦌ ⟶ ⦋n⦌ => f.toOrderHom (Fin.last m))
      (comp_retraction_initialFace g h)).trans_le h))
  exact (congrFun (congrFun (congrArg (fun x => (ULift.down x).1)
    (s.compat ⦋(j : ℕ)⦌ ⦋m⦌ (g ≫ retraction j) (initialFace j))) m) (𝟙 _)).symm

/-- At the end of a face the value is the chain there. -/
theorem chainFamily_last (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) {m : ℕ}
    (g : ⦋m⦌ ⟶ ⦋n⦌) : (chainFamily s (g.toOrderHom (Fin.last m))).1 m g = faceChain s g := by
  rw [chainFamily_apply s g le_rfl, Subsingleton.elim (homOfLE _) (𝟙 _),
    CategoryTheory.Functor.map_id]
  exact EnrichedDGCategory.id_comp (k := ℤ) (m : ℤ) _

/-- The families are compatible. -/
theorem isCompatible_chainFamily (s : RelativeNerveSimplex (familiesDiagram a H) ⦋n⦌) :
    IsCompatible a (chainString s) (chainFamily s) := by
  rintro _ j hij m g rfl
  rw [chainFamily_apply s g hij, chainFamily_last]

variable (a H) in
/-- **The arrows out of an object over a diagram of cycles.** -/
def relativeArrows : relativeNerve (familiesDiagram a H) ⟶ underVertex (dgVertex a) where
  app n := ↾fun s => ⟨arrowSimplex a (n := n.unop.len) (chainString s) (chainFamily s)
    (isCompatible_chainFamily s), Simplex.ext_point rfl⟩
  naturality n n' θ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext <| by
    refine Eq.trans ?_ (arrowSimplex.map_cons (isCompatible_chainFamily s) θ.unop).symm
    refine arrowSimplex.ext_of_last (isCompatible_chainFamily
      ((relativeNerve (familiesDiagram a H)).map θ s)) _ fun m g => ?_
    exact (chainFamily_last _ g).trans (chainFamily_last s (g ≫ θ.unop)).symm

variable (a H)

/-- They lie over the diagram. -/
theorem relativeArrows_forget :
    relativeArrows a H ≫ underVertex.forget (dgVertex a) =
      Export.relativeNerve.proj (familiesDiagram a H) ≫ (RelativeLocalization.nerveDownIso A).hom ≫
        nerveMap H ≫ nerveToDGNerve ℤ C :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun s =>
    arrowSimplex.map_tailFace (isCompatible_chainFamily s)

/-- **On a value the arrows are the fibre.** -/
theorem valueIncl_relativeArrows (i : ULiftHom.{u + 1} A) :
    Monadicity.valueIncl (familiesDiagram a H) i ≫ relativeArrows a H =
      fibreArrows a (H.obj (ULiftHom.down.obj i)) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  let s := (Monadicity.valueIncl (familiesDiagram a H) i).app n x
  have hF : chainString (n := n.unop.len) s =
      arrowSimplex.constString n.unop.len (H.obj (ULiftHom.down.obj i)) :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun j k f =>
      (H.map_id (ULiftHom.down.obj i)).trans
        ((Category.id_comp _).trans (Category.id_comp (𝟙 (H.obj (ULiftHom.down.obj i))))).symm
  have hs : ∀ (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n.unop.len⦌), RelativeNerveSimplex.family s ⦋m⦌ g =
      ((familiesDiagram a H).obj i).map g.op x := fun m g => by
    change ((familiesDiagram a H).map (eqToHom (rfl : i = i))).app _ _ = _
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  have key : ∀ (F : ComposableArrows (ZeroCycles ℤ C) n.unop.len) (hF : chainString s = F)
      (φ : ∀ j, familySubgroup (hom (k := ℤ) a (F.obj j).as) ⦋n.unop.len⦌)
      (hφ : IsCompatible a F φ) (_ : ∀ (m : ℕ) (g : ⦋m⦌ ⟶ ⦋n.unop.len⦌),
        HEq (faceChain (n := n.unop.len) s g) ((φ (g.toOrderHom (Fin.last m))).1 m g)),
      arrowSimplex a (chainString s) (chainFamily s) (isCompatible_chainFamily s) =
        arrowSimplex a F φ hφ := by
    rintro _ rfl φ hφ h
    exact arrowSimplex.ext_of_last _ _ fun m g => (chainFamily_last _ g).trans (eq_of_heq (h m g))
  exact key _ hF _ (arrowSimplex.isCompatible_const x.down) fun m g =>
    heq_of_eq ((congrArg (fun y => (ULift.down y).1 m (𝟙 _)) (hs m g)).trans
      (congrArg (x.down.1 m) (Category.id_comp g)))

end FurtherNotions

end
