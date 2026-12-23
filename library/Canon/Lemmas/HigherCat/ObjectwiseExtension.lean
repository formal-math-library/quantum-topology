import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.HigherCat.ObjectwiseFactorization

/-!
# Objectwise weak equivalences out of an equivalent diagram

Let `a : X ⟶ C` be a map of diagrams of simplicial sets that is a weak homotopy equivalence at every
object, and let `X'` be a diagram that receives such a map from `X`.  Then `X'` has such a map to a
diagram of Kan complexes that is equivalent to `C`.  The equivalence extends along any map from `C`
to a third diagram.

## Main results

* `HigherCat.exists_extension_of_objectwise`: for diagrams.
* `HigherCat.exists_extension_of_levelwise`: for diagrams of diagrams.
-/

universe u v v' w w'

open CategoryTheory Limits

namespace HigherCat

variable {J : Type v} [Category.{w} J]

/-- Let `a : X ⟶ C` and `φ : X ⟶ X'` be weak homotopy equivalences at every object, and `f : C ⟶ B`
any map.  Then `f` is equivalent, at every object, to a map `f' : C' ⟶ B'` of diagrams of Kan
complexes for which `X'` has a map to `C'` that is a weak homotopy equivalence at every object and
that extends `a` on path components. -/
theorem exists_extension_of_objectwise {X X' C B : J ⥤ SSet.{u}} (a : X ⟶ C) (φ : X ⟶ X')
    (f : C ⟶ B) (ha : ∀ j, IsWeakEquivalence (a.app j)) (hφ : ∀ j, IsWeakEquivalence (φ.app j)) :
    ∃ (C' B' : J ⥤ SSet.{u}) (r : C ⟶ C') (t : B ⟶ B') (f' : C' ⟶ B') (a' : X' ⟶ C'),
      r ≫ f' = f ≫ t ∧ (∀ j, SSet.KanComplex (C'.obj j)) ∧ (∀ j, SSet.KanComplex (B'.obj j)) ∧
        (∀ j, IsWeakEquivalence (r.app j)) ∧ (∀ j, IsWeakEquivalence (t.app j)) ∧
          (∀ j, IsWeakEquivalence (a'.app j)) ∧
            ∀ j x, SSet.mapπ₀ ((φ ≫ a').app j) x = SSet.mapπ₀ ((a ≫ r).app j) x := by
  obtain ⟨M, i, s, q, hq, hsq, hi, hiw, -, hsw⟩ := exists_factorization φ hφ
  have key {Z : J ⥤ SSet.{u}} (b : X ⟶ Z) (j : J) :
      IsWeakEquivalence ((pushout.inr i b).app j) :=
    @isWeakEquivalence_inr_of_isPushout _ _ _ _ _ (hi j) _ _ _
      ((IsPushout.of_hasPushout i b).map ((evaluation J SSet.{u}).obj j)) (hiw j)
  have hl (j : J) : IsWeakEquivalence ((pushout.inl i a).app j) := by
    refine (hiw j).of_comp_left ?_
    rw [← NatTrans.comp_app, pushout.condition]
    exact (ha j).comp (key a j)
  let d : pushout i a ⟶ pushout i (a ≫ f) :=
    pushout.desc (pushout.inl _ _) (f ≫ pushout.inr _ _)
      (by rw [pushout.condition, Category.assoc])
  let η (Z : J ⥤ SSet.{u}) : Z ⟶ Z ⋙ SSet.toTop ⋙ TopCat.toSSet :=
    Functor.whiskerLeft Z sSetTopAdj.unit
  have hη (Z : J ⥤ SSet.{u}) (j : J) : IsWeakEquivalence ((η Z).app j) :=
    CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit (Z.obj j)
  have hK (Z : J ⥤ SSet.{u}) (j : J) :
      SSet.KanComplex ((Z ⋙ SSet.toTop ⋙ TopCat.toSSet).obj j) :=
    inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (Z.obj j))))
  have hqw (j : J) : IsWeakEquivalence (q.app j) := by
    refine (hsw j).of_comp_left ?_
    rw [← NatTrans.comp_app, hsq]
    exact isWeakEquivalence_id _
  have hφs (j : J) (x) : SSet.mapπ₀ ((φ ≫ s).app j) x = SSet.mapπ₀ (i.app j) x := by
    refine (hqw j).bijective_mapπ₀.1 ?_
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app,
      Category.assoc, hsq, hq, Category.comp_id]
  refine ⟨_, _, pushout.inr i a ≫ η _, pushout.inr i (a ≫ f) ≫ η _,
    Functor.whiskerRight d (SSet.toTop ⋙ TopCat.toSSet), s ≫ pushout.inl i a ≫ η _, ?_, hK _, hK _,
    fun j => (key a j).comp (hη _ j), fun j => (key _ j).comp (hη _ j),
    fun j => (hsw j).comp ((hl j).comp (hη _ j)), fun j x => ?_⟩
  swap
  · rw [← Category.assoc φ s, NatTrans.comp_app (φ ≫ s), SSet.mapπ₀_comp_apply, hφs,
      ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, pushout.condition_assoc]
  have hd : pushout.inr i a ≫ d = f ≫ pushout.inr i (a ≫ f) := pushout.inr_desc _ _ _
  have hn : η (pushout i a) ≫ Functor.whiskerRight d (SSet.toTop ⋙ TopCat.toSSet) = d ≫ η _ :=
    NatTrans.ext (funext fun j => (sSetTopAdj.unit.naturality (d.app j)).symm)
  rw [Category.assoc, hn, reassoc_of% hd]

/-- The same for diagrams of diagrams of simplicial sets. -/
theorem exists_extension_of_levelwise {K : Type v'} [Category.{w'} K]
    {X X' C B : J ⥤ K ⥤ SSet.{u}} (a : X ⟶ C) (φ : X ⟶ X') (f : C ⟶ B)
    (ha : ∀ j k, IsWeakEquivalence ((a.app j).app k))
    (hφ : ∀ j k, IsWeakEquivalence ((φ.app j).app k)) :
    ∃ (C' B' : J ⥤ K ⥤ SSet.{u}) (r : C ⟶ C') (t : B ⟶ B') (f' : C' ⟶ B') (a' : X' ⟶ C'),
      r ≫ f' = f ≫ t ∧ (∀ j k, SSet.KanComplex ((C'.obj j).obj k)) ∧
        (∀ j k, SSet.KanComplex ((B'.obj j).obj k)) ∧
          (∀ j k, IsWeakEquivalence ((r.app j).app k)) ∧
            (∀ j k, IsWeakEquivalence ((t.app j).app k)) ∧
              (∀ j k, IsWeakEquivalence ((a'.app j).app k)) ∧ ∀ j k x,
                SSet.mapπ₀ (((φ ≫ a').app j).app k) x = SSet.mapπ₀ (((a ≫ r).app j).app k) x := by
  obtain ⟨C', B', r, t, f', a', h, hC, hB, hr, ht, ha', hπ⟩ := exists_extension_of_objectwise
    (Functor.uncurry.map a) (Functor.uncurry.map φ) (Functor.uncurry.map f) (fun j => ha j.1 j.2)
    fun j => hφ j.1 j.2
  let e := (Functor.currying (C := J) (D := K) (E := SSet.{u})).unitIso.hom
  have he {Z : J ⥤ K ⥤ SSet.{u}} {W : J × K ⥤ SSet.{u}} (g : Functor.uncurry.obj Z ⟶ W)
      (hg : ∀ j, IsWeakEquivalence (g.app j)) (j : J) (k : K) :
      IsWeakEquivalence (((e.app Z ≫ Functor.curry.map g).app j).app k) :=
    (isWeakEquivalence_of_isIso (((e.app Z).app j).app k)).comp (hg (j, k))
  refine ⟨Functor.curry.obj C', Functor.curry.obj B', e.app C ≫ Functor.curry.map r,
    e.app B ≫ Functor.curry.map t, Functor.curry.map f', e.app X' ≫ Functor.curry.map a', ?_,
    fun j k => hC (j, k), fun j k => hB (j, k), he r hr, he t ht, he a' ha', fun j k => hπ (j, k)⟩
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp]
  exact (e.naturality_assoc f _).symm

end HigherCat
