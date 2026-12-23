/-
The inclusions of families of disks that algebras on an interval invert.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# Inclusions that algebras on an interval invert

An algebra on an interval inverts every morphism of families of disks that keeps the indices and is
an isotopy equivalence on each member.

## Main results

* `FurtherNotions.LineAlgebras.isInvertibleEdge_homMk_some`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

variable {J : Set ℝ}

/-- The projection of a family of disks to one of its members. -/
def toMember (X : Fam.{u} J) (i : Fin X.card) : X ⟶ Fam.single (X.down.2 i).2 :=
  Fam.homMk (Y := Fam.single (X.down.2 i).2) (FinPtd.rho.{0} X.card i)
    ⟨fun j j' l hj hj' hne => by
      simp only [FinPtd.rho, Option.ite_none_right_eq_some] at hj hj'
      exact absurd (hj.1.trans hj'.1.symm) hne,
    fun j l hj => by
      simp only [FinPtd.rho, Option.ite_none_right_eq_some] at hj
      exact hj.1 ▸ subset_rfl⟩

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} J).1 ⟶ V}

/-- The projection to a member is coCartesian. -/
theorem isCoCartesianEdge_toMember (X : Fam.{u} J) (i : Fin X.card) :
    IsCoCartesianEdge (IntervalOp.proj.{u} J) (ComposableArrows.mk₁ (toMember X i)) := by
  refine Fam.isCoCartesianEdge_of_mem_eq _ fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
  refine subset_antisymm (Fam.subset_pushMem X _ (if_pos rfl)) (iUnion₂_subset fun i' hi' => ?_)
  obtain rfl : i' = i := by_contra fun h => Option.some_ne_none _ (hi'.symm.trans (if_neg h))
  exact subset_rfl

/-- Composable morphisms of families go to composable edges. -/
theorem nonempty_compStruct_map {X Y Z : Fam.{u} J} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Edge.CompStruct ((nerve.edgeMk f).map T) ((nerve.edgeMk g).map T)
      ((nerve.edgeMk (f ≫ g)).map T)) :=
  let ⟨σ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  ⟨σ.map T⟩

/-- An algebra on an interval keeps the maps of indices. -/
theorem map_edgeMk_comp (hT : IsAlgebra J q T) {X Y : Fam.{u} J} (f : X ⟶ Y) :
    q.app _ ((nerve.edgeMk f).map T).edge = (nerve.edgeMk ((Fam.index J).map f)).edge :=
  (congrArg (fun φ : (IntervalOp.{u} J).1 ⟶ NFin.{u + 1} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f :)) hT.2.1.1).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An algebra on an interval inverts the morphisms of families that keep the indices and are
isotopy equivalences on the members. -/
theorem isInvertibleEdge_homMk_some (hT : IsAlgebra J q T) {k : ℕ}
    {A A' : Fin k → {U : Set ℝ // IsDiscLike J U}}
    (h : ∀ i, IsIsotopyEquivalence J (A i).1 (A' i).1)
    (hA : Fam.IsAdmissible (Fam.of.{u} A) (Fam.of A') some) :
    V.IsInvertibleEdge ((nerve.edgeMk
      (Fam.homMk (X := Fam.of A) (Y := Fam.of A') some hA)).map T).edge := by
  have hin := hT.1.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hin _ (hT.1.isCoCartesianEdge_of_rho _
    (n := k) ?_ fun i => ?_) ?_
  · exact (congrArg (fun φ : (IntervalOp.{u} J).1 ⟶ NFin.{u + 1} =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm (Fam.of.{u} A') :)) hT.2.1.1).trans
        (ComposableArrows.ext₀ rfl)
  · let c : Fam.single.{u} (A i).2 ⟶ Fam.single (A' i).2 :=
      Fam.homMk some (Fam.isAdmissible_some_single _ _ (h i).subset)
    have e : Fam.homMk (X := Fam.of A) (Y := Fam.of A') some hA ≫ toMember (Fam.of A') i =
        toMember (Fam.of A) i ≫ c := Fam.hom_ext (funext fun j => (Option.bind_fun_some _).symm)
    refine ⟨_, (nerve.edgeMk (toMember (Fam.of A') i)).map T, _,
      hT.2.1.2 _ (isCoCartesianEdge_toMember (Fam.of A') i), map_edgeMk_comp hT _,
      nonempty_compStruct_map _ _, ?_⟩
    rw [e]
    obtain ⟨t⟩ := nonempty_compStruct_map (T := T) (toMember (Fam.of A) i) c
    refine t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hin t.simplex
      (t.d₂.symm ▸ hT.2.1.2 _ (isCoCartesianEdge_toMember (Fam.of A) i))
      (t.d₀.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hin _ ?_)
    exact (isInvertibleEdge_iff_edge _).1 (hT.2.2 _ _ (h i))
  · rw [map_edgeMk_comp hT]
    exact isInvertibleEdge_nerve_mk₁ (𝟙 (FinPtd.of k))

end FurtherNotions.LineAlgebras

end
