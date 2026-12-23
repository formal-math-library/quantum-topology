import Canon.Lemmas.InfinityCat.ActCellConnected
import Canon.Lemmas.InfinityCat.ActiveArrows
import Mathlib.CategoryTheory.Limits.Final

/-!
# The bar construction among the factorisations of a morphism from the corolla

For `n = 1` and `I = [2]` the two-sided bar construction is a functor from `Δ` to the
factorisations, into an active and a cellular morphism, of the morphism from `[1]` onto the end
points of `[2]`.  It is initial: a factorisation is a map to `[2]` that takes the value `1`, and
the maps of the bar construction to it are the simplices of the nonempty linear order of the
places of that value.

## Main definitions and results

* `FurtherNotions.CompositeChains.endPoints`: the morphism from `[1]` onto the end points of `[2]`.
* `FurtherNotions.CompositeChains.barActCell`: the bar construction as a functor to the factorisations.
* `FurtherNotions.CompositeChains.initial_barActCell`: it is initial.
-/

universe u

open CategoryTheory Simplicial InfinityCat InfinityCat.DeltaN

namespace FurtherNotions.CompositeChains

/-- The morphism from `[1]` onto the end points of `[2]`. -/
def endPoints : corolla.{u} 1 ⟶ of two :=
  fun _ => SimplexCategory.mkOfLe 0 2 (Fin.zero_le _)

/-- The two-sided bar construction as a functor from `Δ` to the factorisations of the morphism
onto the end points of `[2]`. -/
def barActCell : DeltaN.{u} 1 ⥤ ActCell endPoints.{u} where
  obj X := ⟨⟨(barOverObj X).left, ActArrow.ends X, (barOverObj X).hom⟩, fun _ => ⟨rfl, rfl⟩,
    fun _ => isCellularMap_barCell _, funext fun k => by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · rfl
      · exact barCellFun_last _⟩
  map f := ⟨(barOver.map f).left, ActArrow.ends_comp f, Over.w (barOver.map f)⟩
  map_id X := Subtype.ext (congrArg CommaMorphism.left (barOver.map_id X))
  map_comp f g := Subtype.ext (congrArg CommaMorphism.left (barOver.map_comp f g))

variable {a : ActCell endPoints.{u}}

/-- The cellular part of a factorisation preserves the least element. -/
theorem cell_zero : (a.cell 0).toOrderHom 0 = 0 := by
  have h := congrArg (fun f : corolla.{u} 1 ⟶ of two => (f 0).toOrderHom 0) a.fac
  rwa [show ((a.act ≫ a.cell) 0).toOrderHom 0 = (a.cell 0).toOrderHom ((a.act 0).toOrderHom 0)
    from rfl, (a.2.1 0).1] at h

/-- The cellular part of a factorisation preserves the greatest element. -/
theorem cell_last : (a.cell 0).toOrderHom (Fin.last _) = 2 := by
  have h := congrArg (fun f : corolla.{u} 1 ⟶ of two => (f 0).toOrderHom 1) a.fac
  rwa [show ((a.act ≫ a.cell) 0).toOrderHom 1 = (a.cell 0).toOrderHom ((a.act 0).toOrderHom 1)
    from rfl, show (a.act 0).toOrderHom 1 = Fin.last _ from (a.2.1 0).2] at h

/-- A morphism from the bar construction to a factorisation preserves the least element. -/
theorem hom_zero {X : DeltaN.{u} 1} (g : barActCell.obj X ⟶ a) (k : Fin 1) :
    (g.1 k).toOrderHom 0 = 0 :=
  (congrArg (fun f : corolla.{u} 1 ⟶ a.mid => (f k).toOrderHom 0) g.2.1).trans (a.2.1 k).1

/-- A morphism from the bar construction to a factorisation preserves the greatest element. -/
theorem hom_last {X : DeltaN.{u} 1} (g : barActCell.obj X ⟶ a) (k : Fin 1) :
    (g.1 k).toOrderHom (Fin.last _) = Fin.last _ :=
  (congrArg (fun f : corolla.{u} 1 ⟶ a.mid => (f k).toOrderHom 1) g.2.1).trans (a.2.1 k).2

/-- A place of the value `1` in the cellular part of a factorisation gives a morphism from the
bar construction at `[0]`. -/
theorem exists_ofPlace (j : Fin ((a.mid.shape 0).len + 1)) (hj : (a.cell 0).toOrderHom j = 1) :
    ∃ g : barActCell.{u}.obj (of fun _ => ⦋0⦌) ⟶ a, (g.1 0).toOrderHom (1 : Fin 3) = j := by
  have hm : Monotone (![0, j, Fin.last _] : Fin 3 → _) := by simp [Fin.le_last]
  refine ⟨⟨fun k => (Subsingleton.elim 0 k) ▸ SimplexCategory.Hom.mk ⟨_, hm⟩, funext fun k => ?_,
    funext fun k => ?_⟩, rfl⟩ <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)) <;>
    obtain rfl : k = 0 := Subsingleton.elim k 0
  · fin_cases i
    · exact (a.2.1 0).1.symm
    · exact (a.2.1 0).2.symm
  · fin_cases i
    · exact cell_zero
    · exact hj
    · exact cell_last

/-- Two places of the value `1`, in their order, give a morphism from the bar construction at
`[1]`. -/
theorem exists_ofPlaces (j j' : Fin ((a.mid.shape 0).len + 1)) (h : j ≤ j')
    (hj : (a.cell 0).toOrderHom j = 1) (hj' : (a.cell 0).toOrderHom j' = 1) :
    ∃ g : barActCell.{u}.obj (of fun _ => ⦋1⦌) ⟶ a, (g.1 0).toOrderHom (1 : Fin 4) = j ∧
      (g.1 0).toOrderHom (2 : Fin 4) = j' := by
  have hm : Monotone (![0, j, j', Fin.last _] : Fin 4 → _) := by simp [Fin.le_last, h]
  refine ⟨⟨fun k => (Subsingleton.elim 0 k) ▸ SimplexCategory.Hom.mk ⟨_, hm⟩, funext fun k => ?_,
    funext fun k => ?_⟩, rfl, rfl⟩ <;>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)) <;>
    obtain rfl : k = 0 := Subsingleton.elim k 0
  · fin_cases i
    · exact (a.2.1 0).1.symm
    · exact (a.2.1 0).2.symm
  · fin_cases i
    · exact cell_zero
    · exact hj
    · exact hj'
    · exact cell_last

/-- A morphism from the bar construction at `[0]` factors through a morphism from the bar
construction that has its place among its values. -/
theorem exists_map_comp {X : DeltaN.{u} 1} (g : barActCell.obj X ⟶ a)
    (g' : barActCell.{u}.obj (of fun _ => ⦋0⦌) ⟶ a) (l : ∀ k, Fin ((X.shape k).len + 1))
    (h : (g.1 0).toOrderHom (l 0).castSucc.succ = (g'.1 0).toOrderHom (1 : Fin 3)) :
    ∃ f : of (fun _ => ⦋0⦌) ⟶ X, barActCell.map f ≫ g = g' := by
  refine ⟨fun k => SimplexCategory.const _ _ (l k), Subtype.ext (funext fun k => ?_)⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain rfl : k = 0 := Subsingleton.elim k 0
  fin_cases i
  · exact (hom_zero g 0).trans (hom_zero g' 0).symm
  · exact h
  · exact (hom_last g 0).trans (hom_last g' 0).symm

/-- The points in the middle of the bar construction go to places of the value `1`. -/
theorem cell_hom_mid {X : DeltaN.{u} 1} (g : barActCell.obj X ⟶ a) (l : Fin ((X.shape 0).len + 1)) :
    (a.cell 0).toOrderHom ((g.1 0).toOrderHom l.castSucc.succ) = 1 :=
  (congrArg (fun f : (barActCell.obj X).mid ⟶ of.{u} two => (f 0).toOrderHom l.castSucc.succ)
    g.2.2).trans (barCellFun_mid _ _)

/-- Two morphisms from the bar construction at `[0]` to a factorisation are joined through the
bar construction at `[1]`. -/
theorem zigzag_mk (g g' : barActCell.{u}.obj (of fun _ => ⦋0⦌) ⟶ a) :
    Zigzag (CostructuredArrow.mk g) (CostructuredArrow.mk g') := by
  wlog h : (g.1 0).toOrderHom (1 : Fin 3) ≤ (g'.1 0).toOrderHom (1 : Fin 3)
  · exact (this g' g (not_le.1 h).le).symm
  obtain ⟨g₁, h₀, h₁⟩ := exists_ofPlaces _ _ h (cell_hom_mid g 0) (cell_hom_mid g' 0)
  obtain ⟨f₀, hf₀⟩ := exists_map_comp g₁ g (fun _ => (0 : Fin 2)) h₀
  obtain ⟨f₁, hf₁⟩ := exists_map_comp g₁ g' (fun _ => (1 : Fin 2)) h₁
  exact (Zigzag.of_hom (CostructuredArrow.homMk f₀ hf₀ :
    CostructuredArrow.mk g ⟶ CostructuredArrow.mk g₁)).trans
    (Zigzag.of_inv (CostructuredArrow.homMk f₁ hf₁))

/-- **The bar construction is initial** among the factorisations of the morphism onto the end
points of `[2]`. -/
instance initial_barActCell : barActCell.{u}.Initial where
  out a := by
    have key : ∀ c : CostructuredArrow barActCell.{u} a,
        ∃ g : barActCell.{u}.obj (of fun _ => ⦋0⦌) ⟶ a,
          Zigzag (CostructuredArrow.mk g) c := fun c => by
      obtain ⟨g, hg⟩ := exists_ofPlace _ (cell_hom_mid c.hom 0)
      obtain ⟨f, hf⟩ := exists_map_comp c.hom g (fun _ => 0) hg.symm
      exact ⟨g, Zigzag.of_hom (CostructuredArrow.homMk f hf)⟩
    have : Nonempty (CostructuredArrow barActCell.{u} a) := by
      obtain ⟨j, hj⟩ := exists_toOrderHom_eq_one (a.cell 0) (a.2.2.1 0) cell_zero cell_last
      exact ⟨CostructuredArrow.mk (exists_ofPlace j hj).choose⟩
    refine zigzag_isConnected fun c c' => ?_
    obtain ⟨g, hg⟩ := key c
    obtain ⟨g', hg'⟩ := key c'
    exact hg.symm.trans ((zigzag_mk g g').trans hg')

end FurtherNotions.CompositeChains
