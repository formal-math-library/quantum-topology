import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart
import Canon.LanglandsStatement.GlobalNode
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts

/-!
# Two colours with one label acting in order

Two colours with one label each act on the module in order: they are convolved and their
convolution acts, or the first acts and then the second.  If only the first acts it is also the
inert map to it followed by the action.

## Main definitions and results

* `LanglandsTheory.TwoColours.pairObject`, `keptObject`: the tuples.
* `LanglandsTheory.TwoColours.join`, `inert`, `actFirst`, `keepInclusion`, `actKept`, `forgetKept`.
* `LanglandsTheory.TwoColours.actFirst_comp_actKept`, `actFirst_comp_forgetKept`,
  `keepInclusion_comp_actKept`: the factorisations.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.UnitAssociative (steps stepsMap all surjective_all stepInert)

noncomputable section

namespace LanglandsTheory.TwoColours

/-- Two colours with one label each and the module without labels. -/
abbrev pairObject : HeckeActionOperad.{w + 1} where
  points := steps 2
  scalars := MarkedFin.of 0
  size := 0

/-- One colour and the module with one label. -/
abbrev keptObject : HeckeActionOperad.{w + 1} where
  points := (heckeObject 0).points
  scalars := MarkedFin.of 0
  size := 1

/-- The convolution of the colours. -/
def join : pairObject.{w} ⟶ heckeObject 0 where
  points := stepsMap (all 2) (surjective_all 1)
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The inert map to one colour. -/
def inert (i : Fin 2) : pairObject.{w} ⟶ heckeObject 0 where
  points := stepInert.{w} (p := 1) i
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The first colour acts and the second is kept. -/
def actFirst : pairObject.{w} ⟶ keptObject where
  points := stepInert.{w} (p := 1) 1
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) := if a = 0 then some fun _ => (0 : Fin 1) else none
  index_of_act (a : Fin 2) h := by
    fin_cases a
    · rfl
    · exact nomatch h
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total (a a' : Fin 2) h h' hne := by
    obtain ⟨h, -⟩ := h
    obtain ⟨h', -⟩ := h'
    fin_cases a <;> fin_cases a' <;> simp_all

/-- The module gets a label. -/
def keepInclusion : heckeObject.{w + 1} 0 ⟶ keptObject where
  points := 𝟙 _
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The colour kept acts at the label. -/
def actKept : keptObject.{w} ⟶ moduleObject 1 where
  points := forgetColour 0
  scalars := fun i => Fin.elim0 i
  act _ := some fun i => i
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := fun i => i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The colour kept is forgotten. -/
def forgetKept : keptObject.{w} ⟶ moduleObject 1 where
  points := forgetColour 0
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ _ := rfl
  cluster_of_act _ h := nomatch h
  label := fun i => i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- Maps of factorisation parts to the one without colours agree. -/
theorem points_ext {X : FactorisationOperad.{w}}
    (f g : X ⟶ (moduleObject.{w} 1).points) : f = g := by
  refine FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun a b _ _ _ => Fin.elim0 b)
    fun b => Fin.elim0 b
  rcases h : f.index a with _ | b
  · rcases h' : g.index a with _ | b
    · rfl
    · exact Fin.elim0 b
  · exact Fin.elim0 b

/-- A map of actions is determined by the labels that act and their order. -/
theorem hom_ext {X : HeckeActionOperad.{w + 1}} (hX : X.scalars = MarkedFin.of 0) (hs : X.size = 0)
    {f g : X ⟶ moduleObject 1} (ha : ∀ a, (f.act a).isSome ↔ (g.act a).isSome)
    (hb : ∀ a a', f.before a a' ↔ g.before a a') : f = g := by
  obtain ⟨P, S, z⟩ := X
  subst hX hs
  refine Hom.ext_of (points_ext _ _) (funext fun i => Fin.elim0 i) (fun a => ?_)
    (funext fun i => Fin.elim0 i) hb
  rcases h : f.act a with _ | l <;> rcases h' : g.act a with _ | l'
  · rfl
  · exact absurd ((ha a).2 (h' ▸ rfl)) (h ▸ nofun)
  · exact absurd ((ha a).1 (h ▸ rfl)) (h' ▸ nofun)
  · exact congrArg some (funext fun i => Subsingleton.elim (α := Fin 1) _ _)

/-- **The first acts and then the second: both act in their order.** -/
theorem actFirst_comp_actKept :
    actFirst.{w} ≫ actKept = join ≫ heckeMap 0 := by
  refine hom_ext rfl rfl (fun (a : Fin 2) => ?_) fun (a a' : Fin 2) => ?_
  · refine iff_of_true ((isSome_compAct actFirst actKept a).2 ?_)
      ((isSome_compAct join (heckeMap 0) a).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩))
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr ⟨(0 : Fin 1), rfl, rfl⟩
  · have hj : ∀ x : Fin 2, IsActingHecke (compAct join.{w} (heckeMap 0)) x := fun x =>
      ⟨(isSome_compAct join (heckeMap 0) x).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), rfl⟩
    have hk : ∀ x : Fin 2, IsActingHecke (compAct actFirst.{w} actKept) x := fun x => by
      refine ⟨(isSome_compAct actFirst actKept x).2 ?_, rfl⟩
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr ⟨(0 : Fin 1), rfl, rfl⟩
    refine (show compBefore actFirst actKept a a' ↔ compBefore join (heckeMap 0) a a' from ?_)
    fin_cases a <;> fin_cases a'
    · exact iff_of_false (fun h => h.2.2.elim (fun h => h.2.2) fun h =>
        h.elim (fun h => h.2 rfl) fun ⟨_, _, e, _⟩ => nomatch e)
        fun h => h.2.2.elim (fun h => nomatch h.1) fun h => h.elim (fun h => nomatch h.1)
          fun ⟨_, _, _, _, h⟩ => h.elim id fun ⟨_, _, _, _, hlt⟩ => lt_irrefl _ hlt
    · exact iff_of_true ⟨hk _, hk _, Or.inr (Or.inl ⟨rfl, nofun⟩)⟩
        ⟨hj _, hj _, Or.inr (Or.inr ⟨(0 : Fin 1), (0 : Fin 1), rfl, rfl,
          Or.inr ⟨rfl, (0 : Fin 1), rfl, rfl, Nat.zero_lt_one⟩⟩)⟩
    · exact iff_of_false (fun h => h.2.2.elim (fun h => nomatch h.1) fun h =>
        h.elim (fun h => nomatch h.1) fun ⟨_, _, _, e, _⟩ => nomatch e)
        fun h => h.2.2.elim (fun h => nomatch h.1) fun h => h.elim (fun h => nomatch h.1)
          fun ⟨_, _, _, _, h⟩ => h.elim id fun ⟨_, _, _, _, hlt⟩ => absurd hlt (by decide)
    · exact iff_of_false (fun h => h.2.2.elim (fun h => nomatch h.1) fun h =>
        h.elim (fun h => nomatch h.1) fun ⟨_, _, _, _, h⟩ => h.elim id fun ⟨_, _, h⟩ => h)
        fun h => h.2.2.elim (fun h => nomatch h.1) fun h => h.elim (fun h => nomatch h.1)
          fun ⟨_, _, _, _, h⟩ => h.elim id fun ⟨_, _, _, _, hlt⟩ => lt_irrefl _ hlt

/-- **Only the first acts.** -/
theorem actFirst_comp_forgetKept :
    actFirst.{w} ≫ forgetKept = inert 0 ≫ heckeMap 0 := by
  have h₁ : ∀ x : Fin 2, (compAct actFirst.{w} forgetKept x).isSome → x = 0 := fun x h => by
    rcases (isSome_compAct actFirst forgetKept x).1 h with h | ⟨_, -, h⟩
    · fin_cases x
      · rfl
      · exact nomatch h
    · exact nomatch h
  have h₂ : ∀ x : Fin 2, (compAct (inert.{w} 0) (heckeMap 0) x).isSome → x = 0 := fun x h => by
    rcases (isSome_compAct (inert 0) (heckeMap 0) x).1 h with h | ⟨b, hb, -⟩
    · exact nomatch h
    · exact (UnitAssociative.stepInert_index_eq_some.{w} (0 : Fin 2)).1 hb
  refine hom_ext rfl rfl (fun (a : Fin 2) => ?_) fun (a a' : Fin 2) => ?_
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := h₁ a h
      exact (isSome_compAct (inert 0) (heckeMap 0) (0 : Fin 2)).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩)
    · obtain rfl := h₂ a h
      exact (isSome_compAct actFirst forgetKept (0 : Fin 2)).2 (Or.inl rfl)
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · obtain ⟨h, h', hlt⟩ := h
      obtain rfl := h₁ a h.1
      obtain rfl := h₁ a' h'.1
      exact (actFirst.{w} ≫ forgetKept).before_irrefl _ ⟨h, h', hlt⟩
    · obtain ⟨h, h', hlt⟩ := h
      obtain rfl := h₂ a h.1
      obtain rfl := h₂ a' h'.1
      exact (inert.{w} 0 ≫ heckeMap 0).before_irrefl _ ⟨h, h', hlt⟩

/-- The kept colour acts as the colour does. -/
theorem keepInclusion_comp_actKept :
    keepInclusion.{w} ≫ actKept = heckeMap 0 := by
  refine hom_ext rfl rfl (fun a => iff_of_true
    ((isSome_compAct keepInclusion actKept a).2 (Or.inr ⟨a, rfl, rfl⟩)) rfl)
    fun (a a' : Fin 1) => iff_of_false (fun h => ?_) id
  obtain rfl : a = a' := Subsingleton.elim _ _
  exact (keepInclusion.{w} ≫ actKept).before_irrefl _ h

end LanglandsTheory.TwoColours

end
