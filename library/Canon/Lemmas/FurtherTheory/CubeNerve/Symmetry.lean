/-
Symmetries of the cube acting on the operadic nerve of unions of cubes.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope
import Canon.Lemmas.FurtherTheory.CubeNerve.Edges

/-!
# Symmetries of unions of cubes

An involution of the cube that carries rectilinear maps to rectilinear maps, together with
involutions of the numbers of the cubes in a union, acts on the rectilinear embeddings of unions
of cubes by conjugation, and so on their operadic nerve, over pointed finite sets.

## Main definitions and results

* `FurtherTheory.CubeSymmetry`: such a symmetry.
* `FurtherTheory.CubeSymmetry.functor`: its action on unions of cubes.
* `FurtherTheory.CubeSymmetry.nerveIso`: its action on the operadic nerve, with
  `nerveIso_hom_comp_proj`, `nerveIso_app_edge` and `nerveIso_app_edge_single_ne`.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve FactorizationHomology
  ChainFactorization

noncomputable section

namespace FurtherTheory

/-- A symmetry of unions of cubes: an involution of the cube under which rectilinear maps stay
rectilinear, and an involution of the numbers of the cubes of every union. -/
structure CubeSymmetry (n : ℕ) where
  /-- The number that a cube gets. -/
  number : ∀ k : ℕ, Fin k → Fin k
  /-- The place of a point in its cube. -/
  point : Cube n → Cube n
  /-- The rectilinear map that a rectilinear map becomes. -/
  rect : RectMap n → RectMap n
  involutive_number : ∀ k, Function.Involutive (number k)
  involutive_point : Function.Involutive point
  continuous_rect : Continuous rect
  rect_apply : ∀ ρ y, (rect ρ).apply y = point (ρ.apply (point y))

namespace CubeSymmetry

variable {n : ℕ} (s : CubeSymmetry n) {a b c : CubeObj n}

/-- The action on the points of a union of `k` cubes. -/
def act {k : ℕ} (p : Fin k × Cube n) : Fin k × Cube n :=
  (s.number k p.1, s.point p.2)

theorem involutive_act {k : ℕ} : Function.Involutive (s.act (k := k)) := fun p =>
  Prod.ext (s.involutive_number k p.1) (s.involutive_point p.2)

/-- The conjugate of an embedding sends the cube `i` by `conjMap f i` into `conjIndex f i`. -/
def conjIndex (f : a ⟶ b) (i : Fin a.down) : Fin b.down :=
  s.number _ (cubeIndex f (s.number _ i))

/-- The rectilinear map of the conjugate of an embedding on the cube `i`. -/
def conjMap (f : a ⟶ b) (i : Fin a.down) : RectMap n :=
  s.rect (cubeMap f (s.number _ i))

theorem rectMap_conj (f : a ⟶ b) (p : Fin a.down × Cube n) :
    rectMap (s.conjIndex f) (s.conjMap f) p = s.act (f.1.map (s.act p)) := by
  refine Eq.trans ?_ (congrArg s.act (map_eq_cubeMap f _ _)).symm
  exact Prod.ext rfl (s.rect_apply _ _)

theorem injective_conj (f : a ⟶ b) :
    Function.Injective (rectMap (s.conjIndex f) (s.conjMap f)) := fun p q h =>
  s.involutive_act.injective (f.1.injective_map (s.involutive_act.injective
    ((s.rectMap_conj f p).symm.trans (h.trans (s.rectMap_conj f q)))))

/-- The conjugate of an embedding of unions of cubes. -/
def conj (f : a ⟶ b) : a ⟶ b :=
  ofCubeMaps (s.conjIndex f) (s.conjMap f) (s.injective_conj f)

theorem conj_map (f : a ⟶ b) (p : Fin a.down × Cube n) :
    (s.conj f).1.map p = s.act (f.1.map (s.act p)) :=
  s.rectMap_conj f p

theorem conj_conj (f : a ⟶ b) : s.conj (s.conj f) = f := CubeEdges.hom_ext fun p => by
  rw [conj_map, conj_map, s.involutive_act, s.involutive_act]

/-- The action on unions of cubes and rectilinear embeddings. -/
def functor : CubeObj n ⥤ CubeObj n where
  obj a := a
  map := s.conj
  map_id a := CubeEdges.hom_ext fun p => (s.conj_map (𝟙 a) p).trans (s.involutive_act p)
  map_comp f g := CubeEdges.hom_ext fun p => (s.conj_map (f ≫ g) p).trans <|
    ((s.conj_map g _).trans (congrArg (fun q => s.act (g.1.map q))
      ((congrArg s.act (s.conj_map f p)).trans (s.involutive_act _)))).symm

theorem continuous_conj (a b : CubeObj n) : Continuous fun f : a ⟶ b => s.functor.map f :=
  continuous_ofCubeMaps _ _
    (fun _ => continuous_of_discreteTopology.comp (continuous_cubeIndex (k := a.down) _))
    (fun _ => s.continuous_rect.comp (continuous_cubeMap (k := a.down) _)) s.injective_conj

theorem keepsDisjoint_functor : KeepsDisjoint (CubeObj.points n) (CubeObj.points n) s.functor := by
  refine ⟨fun f _ => (s.conj f).1.injective_map, fun f g h => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 h ⟨s.act p, rfl⟩ ⟨s.act q, s.involutive_act.injective
    ((s.conj_map g q).symm.trans (hq.trans (s.conj_map f p)))⟩

/-- The action on the operadic nerve. -/
def nerveMap : OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) ⟶
    OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) :=
  operadicNerveMap s.keepsDisjoint_functor s.continuous_conj

theorem nerveMap_comp_nerveMap : s.nerveMap ≫ s.nerveMap = 𝟙 _ := by
  ext d S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (S.map i j ≫ ·) ?_)
    (Category.comp_id _))
  refine (Functor.map_comp ..).symm.trans (Eq.trans (congrArg _ ?_) (TopCat.toSSet.map_id _))
  ext F
  refine Subtype.ext (funext fun k => ?_)
  change componentMap s.functor (componentMap s.functor (F.1 k)) = F.1 k
  rcases F.1 k with u | ⟨l, f⟩
  · rfl
  · exact congrArg (fun g : (S.obj i).2 k ⟶ (S.obj j).2 l =>
      (Sum.inr ⟨l, g⟩ : Fam.Component (S.obj i) (S.obj j) k)) (s.conj_conj f)

/-- The action on the operadic nerve is by isomorphisms. -/
def nerveIso : OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) ≅
    OperadicNerve (CubeObj.points n) (CubeObj.continuous_comp (n := n)) :=
  ⟨s.nerveMap, s.nerveMap, s.nerveMap_comp_nerveMap, s.nerveMap_comp_nerveMap⟩

/-- The action is over pointed finite sets. -/
theorem nerveIso_hom_comp_proj : s.nerveIso.hom ≫ OperadicNerve.proj _ _ =
    OperadicNerve.proj (CubeObj.points n) (CubeObj.continuous_comp (n := n)) :=
  operadicNerveMap_comp_proj _ _

/-- The edge of a morphism goes to the edge of its conjugate. -/
theorem nerveIso_app_edge {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    s.nerveIso.hom.app _ (OperadicNerve.edge F) =
      OperadicNerve.edge (X := X) (Y := Y) ((familyFunctor s.keepsDisjoint_functor).map F) := by
  refine (mapOfEnriched_app_edge _ F).trans ?_
  rw [underlying_familyEnrichedFunctor_map]
  rfl

/-- An embedding of unions of cubes as a morphism of families with one member. -/
abbrev single (f : a ⟶ b) : Fam.copies (CubeObj.points n) CubeObj.continuous_comp 1 a ⟶
    Fam.copies (CubeObj.points n) CubeObj.continuous_comp 1 b :=
  Fam.Hom.ofCopies (fun i => i) (fun _ => f) (fun _ => f.1.injective_map)
    fun i i' h _ => (h (Subsingleton.elim i i')).elim

/-- A symmetry that moves an embedding moves its edge. -/
theorem nerveIso_app_edge_single_ne {f : a ⟶ b} {p : Fin a.down × Cube n}
    (h : s.act (f.1.map (s.act p)) ≠ f.1.map p) :
    s.nerveIso.hom.app _ (OperadicNerve.edge (single f)) ≠ OperadicNerve.edge (single f) := by
  rw [nerveIso_app_edge]
  intro he
  have h1 := congrFun (congrArg Subtype.val (CubeEdges.edge_injective he)) (0 : Fin 1)
  have h2 : s.conj f = f := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h1)).2
  exact h ((s.conj_map f p).symm.trans (congrArg (fun g : a ⟶ b => g.1.map p) h2))

end CubeSymmetry

end FurtherTheory
