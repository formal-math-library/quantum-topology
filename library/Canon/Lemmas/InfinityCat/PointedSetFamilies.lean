import Canon.Lemmas.InfinityCat.TypeFamilies

/-!
# The pointed finite sets as families of types

To a pointed finite set `⟨m⟩` we attach the family of `m` copies of `⟨m⟩` itself, and to a pointed
map the map that it induces on each copy.  This gives a functor over pointed finite sets to the
types with disjoint union, and the inert map that keeps the first of two points does not go to a
coCartesian morphism: it forgets a point of the copy that it keeps.

## Main definitions and results

* `InfinityCat.TypeFam.pointedSetFunctor`: the functor.
* `InfinityCat.TypeFam.not_isCoCartesianEdge_pointedSet_rho`: its failure on the inert map.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.TypeFam

/-- The family of `m` copies of the pointed set `⟨m⟩`, on which a pointed map acts copy by
copy. -/
def pointedSetFunctor : FinPtd.{1} ⥤ TypeFam where
  obj a := ⟨a.card, fun _ => Option (Fin a.card)⟩
  map f := ⟨(f, fun x => (f x.1).map fun j => ⟨j, x.2.bind f⟩), fun x => by
    change Option.map Sigma.fst ((f x.1).map _) = f x.1
    cases f x.1 <;> rfl⟩
  map_id a := hom_ext rfl (funext fun x => by
    obtain ⟨i, v⟩ := x
    change some (Sigma.mk i (v.bind some)) = some ⟨i, v⟩
    cases v <;> rfl)
  map_comp {a b c} f g := hom_ext rfl (funext fun x => by
    obtain ⟨i, v⟩ := x
    change Option.map (fun k => (⟨k, v.bind fun l => (f l).bind g⟩ : Σ _, Option (Fin c.card)))
        ((f i).bind g) =
      ((f i).map fun j => (⟨j, v.bind f⟩ : Σ _, Option (Fin b.card))).bind
        fun y => (g y.1).map fun k => ⟨k, y.2.bind g⟩
    cases f i with
    | none => rfl
    | some j =>
      change (g j).map _ = (g j).map _
      cases v <;> rfl)

/-- The inert map that keeps the first of two points does not go to a coCartesian edge. -/
theorem not_isCoCartesianEdge_pointedSet_rho :
    ¬ IsCoCartesianEdge proj (ComposableArrows.mk₁
      (pointedSetFunctor.map (FinPtd.rho.{1} 2 0))) := by
  intro h
  let g : pointedSetFunctor.obj (FinPtd.of 2) ⟶ (⟨1, fun _ => Option (Fin 2)⟩ : TypeFam) :=
    ⟨(FinPtd.rho.{1} 2 0, fun x => (FinPtd.rho.{1} 2 0 x.1).map fun j => ⟨j, x.2⟩), fun x => by
      change Option.map Sigma.fst ((FinPtd.rho.{1} 2 0 x.1).map _) = FinPtd.rho.{1} 2 0 x.1
      cases FinPtd.rho.{1} 2 0 x.1 <;> rfl⟩
  obtain ⟨k, ⟨-, hk⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff index
    (pointedSetFunctor.map (FinPtd.rho.{1} 2 0))).1 h g (𝟙 _) (Category.comp_id _)
  have h0 : FinPtd.rho.{1} 2 0 (0 : Fin 2) = some (0 : Fin 1) := if_pos rfl
  have h1 : FinPtd.rho.{1} 2 0 (1 : Fin 2) = none := if_neg (by decide)
  have key : ∀ v : Option (Fin 2), (pointedSetFunctor.map (FinPtd.rho.{1} 2 0) ≫ k).1.2
      ⟨(0 : Fin 2), v⟩ = some ⟨(0 : Fin 1), v⟩ := fun v => by
    rw [hk]
    change (FinPtd.rho.{1} 2 0 (0 : Fin 2)).map (fun j => (⟨j, v⟩ : Σ _ : Fin 1, Option (Fin 2))) =
      some ⟨(0 : Fin 1), v⟩
    rw [h0]
    rfl
  have e1 : (none : Option (Fin 2)).bind (FinPtd.rho.{1} 2 0) =
      (some (1 : Fin 2)).bind (FinPtd.rho.{1} 2 0) := h1.symm
  have h2 := (key none).symm.trans ((show _ = (pointedSetFunctor.map (FinPtd.rho.{1} 2 0) ≫ k).1.2
      ⟨(0 : Fin 2), some (1 : Fin 2)⟩ from by
    change ((FinPtd.rho.{1} 2 0 (0 : Fin 2)).map fun j =>
        (⟨j, (none : Option (Fin 2)).bind (FinPtd.rho.{1} 2 0)⟩ :
          Σ _ : Fin 1, Option (Fin 1))).bind k.1.2 =
      ((FinPtd.rho.{1} 2 0 (0 : Fin 2)).map fun j =>
        (⟨j, (some (1 : Fin 2)).bind (FinPtd.rho.{1} 2 0)⟩ :
          Σ _ : Fin 1, Option (Fin 1))).bind k.1.2
    rw [h0]
    change k.1.2 ⟨(0 : Fin 1), (none : Option (Fin 2)).bind (FinPtd.rho.{1} 2 0)⟩ =
      k.1.2 ⟨(0 : Fin 1), (some (1 : Fin 2)).bind (FinPtd.rho.{1} 2 0)⟩
    rw [e1]).trans (key (some 1)))
  exact Option.some_ne_none (1 : Fin 2)
    (eq_of_heq (Sigma.mk.inj (Option.some.inj h2)).2).symm

end InfinityCat.TypeFam
