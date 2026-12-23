import Canon.InfinityCat.TensorPairing
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Adding an ordinary point to a marked set

A set with one marked point, read with that point as the second of two, gets a further ordinary
point from the first.  The inclusion of the set is a section both of forgetting this point and of
sending it to the marked one.  The further point of the promotion of a set with two marked points
goes back to the first marked one.

## Main definitions

* `InfinityCat.MarkedFin.asSecond`, `InfinityCat.MarkedFin.addPoint`.
* `InfinityCat.MarkedFin.inclPoint`, `InfinityCat.MarkedFin.forgetAdded`,
  `InfinityCat.MarkedFin.mergeAdded`, `InfinityCat.MarkedFin.promotedToFirst`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MarkedPos

/-- The last point becomes the first of two marked points. -/
def lastToFirst (n : ℕ) : Fin (n + 1) → MarkedPos (Fin 2) n :=
  Fin.lastCases (marked 0) elem

end MarkedPos

namespace MarkedFin

/-- The one marked point as the second of two. -/
def asSecondIndex (_ : Unit) : Option (Fin 2) :=
  some 1

/-- The one marked point forgotten. -/
def keepNone (_ : Unit) : Option Unit :=
  none

/-- A set with one marked point read with it as the second of two. -/
abbrev asSecond : MarkedFin.{u} Unit ⥤ MarkedFin.{u} (Fin 2) :=
  relabel asSecondIndex

/-- A further ordinary point added to a set with one marked point. -/
abbrev addPoint : MarkedFin.{u} Unit ⥤ MarkedFin.{u} Unit :=
  asSecond ⋙ promote

/-- Renamings of marked points compose. -/
theorem relabel_comp {ι κ ν : Type} (φ : ι → Option κ) (ψ : κ → Option ν) (χ : ι → Option ν)
    (h : ∀ a, (φ a).bind ψ = χ a) : relabel φ ⋙ relabel ψ = relabel.{u} χ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change (((f i).relabel φ).relabel ψ : MarkedPos ν y.card) = (f i).relabel χ
  rcases f i with _ | a | j
  · rfl
  · simp only [MarkedPos.relabel, Option.bind_some, Sum.elim_inl, ← h a]
    cases φ a <;> rfl
  · rfl

/-- Renaming every marked point to itself changes nothing. -/
theorem relabel_some {ι : Type} (φ : ι → Option ι) (h : ∀ a, φ a = some a) :
    relabel φ = 𝟭 (MarkedFin.{u} ι) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change ((f i).relabel φ : MarkedPos ι y.card) = f i
  rcases f i with _ | a | j
  · rfl
  · simp [MarkedPos.relabel, h]
  · rfl

/-- Forgetting the marked points does not see their names. -/
theorem relabel_collapse {ι κ : Type} (φ : ι → Option κ) :
    relabel φ ⋙ collapse = collapse.{u} := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change (((f i).relabel φ).elem? : Option (Fin y.card)) = (f i).elem?
  rcases f i with _ | a | j
  · rfl
  · simp only [MarkedPos.relabel, Option.bind_some, Sum.elim_inl]
    cases φ a <;> rfl
  · rfl

/-- The promotion as pointed sets keeps the first marked point. -/
theorem promote_collapse :
    promote.{u} ⋙ collapse = relabel NMarked.keepFst ⋙ withMarked := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext fun i => ?_)
  change (MarkedPos.promoteMap f i).elem? =
    MarkedPos.keepMap (fun k => (f k).relabel NMarked.keepFst) i
  induction i using Fin.lastCases with
  | last => simp [MarkedPos.promoteMap, MarkedPos.keepMap, MarkedPos.elem?]
  | cast j =>
    rcases h : f j with _ | b | l
    · simp [MarkedPos.promoteMap, MarkedPos.keepMap, MarkedPos.elem?, MarkedPos.promote,
        MarkedPos.relabel, MarkedPos.keep, h]
    · fin_cases b <;> simp [MarkedPos.promoteMap, MarkedPos.keepMap, MarkedPos.elem?,
        MarkedPos.promote, MarkedPos.relabel, MarkedPos.keep, NMarked.keepFst, h]
    · simp [MarkedPos.promoteMap, MarkedPos.keepMap, MarkedPos.elem?, MarkedPos.promote,
        MarkedPos.relabel, MarkedPos.keep, h]

/-- The further point as the point kept from a forgotten marked one. -/
theorem addPoint_collapse : addPoint.{u} ⋙ collapse = relabel keepNone ⋙ withMarked := by
  rw [Functor.assoc, promote_collapse, ← Functor.assoc,
    relabel_comp asSecondIndex NMarked.keepFst keepNone fun _ => by
      simp [asSecondIndex, NMarked.keepFst, keepNone]]

/-- The inclusion of a set into it with a further point. -/
def inclPoint : 𝟭 (MarkedFin.{u} Unit) ⟶ addPoint where
  app x := fun i => MarkedPos.elem (n := x.card + 1) i.castSucc
  naturality x y f := funext fun i => by
    change (f i).bind (fun k => MarkedPos.elem k.castSucc) =
      MarkedPos.promoteMap (fun k => (f k).relabel asSecondIndex) i.castSucc
    rcases h : f i with _ | a | j <;>
      simp [MarkedPos.bind, MarkedPos.promoteMap, MarkedPos.promote, MarkedPos.relabel,
        asSecondIndex, h]

/-- Forget the further point. -/
def forgetAdded : addPoint.{u} ⟶ 𝟭 (MarkedFin.{u} Unit) where
  app x := MarkedPos.sendLast (n := x.card) .base
  naturality x y f := funext fun (i : Fin (x.card + 1)) => by
    change (MarkedPos.promoteMap (fun k => (f k).relabel asSecondIndex) i).bind
      (MarkedPos.sendLast .base) = (MarkedPos.sendLast .base i).bind f
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.promoteMap, MarkedPos.sendLast, MarkedPos.bind]
    | cast j =>
      rcases h : f j with _ | a | k <;>
        simp [MarkedPos.promoteMap, MarkedPos.sendLast, MarkedPos.bind, MarkedPos.promote,
          MarkedPos.relabel, asSecondIndex, h]

/-- Send the further point to the marked one. -/
def mergeAdded : addPoint.{u} ⟶ 𝟭 (MarkedFin.{u} Unit) where
  app x := MarkedPos.sendLast (n := x.card) (.marked ())
  naturality x y f := funext fun (i : Fin (x.card + 1)) => by
    change (MarkedPos.promoteMap (fun k => (f k).relabel asSecondIndex) i).bind
      (MarkedPos.sendLast (.marked ())) = (MarkedPos.sendLast (.marked ()) i).bind f
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.promoteMap, MarkedPos.sendLast, MarkedPos.bind]
    | cast j =>
      rcases h : f j with _ | a | k <;>
        simp [MarkedPos.promoteMap, MarkedPos.sendLast, MarkedPos.bind, MarkedPos.promote,
          MarkedPos.relabel, asSecondIndex, h]

/-- The inclusion is a section of forgetting the further point. -/
theorem inclPoint_forgetAdded : inclPoint.{u} ≫ forgetAdded = 𝟙 _ := by
  ext x
  funext i
  change MarkedPos.bind (MarkedPos.elem i.castSucc) (MarkedPos.sendLast .base) = MarkedPos.elem i
  simp [MarkedPos.bind, MarkedPos.sendLast]

/-- The inclusion is a section of merging the further point. -/
theorem inclPoint_mergeAdded : inclPoint.{u} ≫ mergeAdded = 𝟙 _ := by
  ext x
  funext i
  change MarkedPos.bind (MarkedPos.elem i.castSucc) (MarkedPos.sendLast (.marked ())) =
    MarkedPos.elem i
  simp [MarkedPos.bind, MarkedPos.sendLast]

/-- The point made from the first marked one goes back to it. -/
def promotedToFirst : promote.{u} ⋙ asSecond ⟶ 𝟭 (MarkedFin.{u} (Fin 2)) where
  app x := MarkedPos.lastToFirst x.card
  naturality x y f := funext fun (i : Fin (x.card + 1)) => by
    change ((MarkedPos.promoteMap f i).relabel asSecondIndex).bind
      (MarkedPos.lastToFirst y.card) = (MarkedPos.lastToFirst x.card i).bind f
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.promoteMap, MarkedPos.lastToFirst, MarkedPos.bind, MarkedPos.relabel]
    | cast j =>
      rcases h : f j with _ | a | k
      · simp [MarkedPos.promoteMap, MarkedPos.lastToFirst, MarkedPos.bind, MarkedPos.promote,
          MarkedPos.relabel, h]
      · fin_cases a <;>
          simp [MarkedPos.promoteMap, MarkedPos.lastToFirst, MarkedPos.bind, MarkedPos.promote,
            MarkedPos.relabel, asSecondIndex, h]
      · simp [MarkedPos.promoteMap, MarkedPos.lastToFirst, MarkedPos.bind, MarkedPos.promote,
          MarkedPos.relabel, h]

/-- A renaming of the image of a transformation, at an object. -/
theorem relabel_lastToFirst {n : ℕ} (φ : Fin 2 → Option Unit) (z : MarkedPos Unit n)
    (hz : z = (MarkedPos.marked 0 : MarkedPos (Fin 2) n).relabel φ) (i : Fin (n + 1)) :
    (MarkedPos.lastToFirst n i).relabel φ = MarkedPos.sendLast z i := by
  induction i using Fin.lastCases with
  | last => simp [MarkedPos.lastToFirst, MarkedPos.sendLast, hz]
  | cast j => simp [MarkedPos.lastToFirst, MarkedPos.sendLast, MarkedPos.relabel]

end MarkedFin

namespace NMarked

/-- Sending the promoted point back and keeping the second marked point forgets it. -/
theorem promotedToFirst_keepSnd :
    nerveHomotopy MarkedFin.promotedToFirst.{u} ≫ relabel keepSnd =
      nerveHomotopy MarkedFin.forgetPromoted := by
  refine (nerveHomotopy_whiskerRight _ _).trans (nerveHomotopy_congr ?_ ?_ fun x => ?_)
  · rw [Functor.assoc, MarkedFin.relabel_comp MarkedFin.asSecondIndex keepSnd some fun _ => by
      simp [MarkedFin.asSecondIndex, keepSnd], MarkedFin.relabel_some some fun _ => rfl,
      Functor.comp_id]
  · rw [Functor.id_comp]
  · exact heq_of_eq (funext (MarkedFin.relabel_lastToFirst keepSnd .base
      (by simp [MarkedPos.relabel, keepSnd])))

/-- Sending the promoted point back and keeping both marked points merges it. -/
theorem promotedToFirst_keepBoth :
    nerveHomotopy MarkedFin.promotedToFirst.{u} ≫ relabel keepBoth =
      nerveHomotopy MarkedFin.mergePromoted := by
  refine (nerveHomotopy_whiskerRight _ _).trans (nerveHomotopy_congr ?_ ?_ fun x => ?_)
  · rw [Functor.assoc, MarkedFin.relabel_comp MarkedFin.asSecondIndex keepBoth some fun _ => by
      simp [MarkedFin.asSecondIndex, keepBoth], MarkedFin.relabel_some some fun _ => rfl,
      Functor.comp_id]
  · rw [Functor.id_comp]
  · exact heq_of_eq (funext (MarkedFin.relabel_lastToFirst keepBoth (.marked ())
      (by simp [MarkedPos.relabel, keepBoth])))

/-- The promoted point forgotten, as pointed sets. -/
theorem forgetPromoted_collapse :
    nerveHomotopy MarkedFin.forgetPromoted.{u} ≫ collapse =
      relabel keepFst ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked := by
  refine (nerveHomotopy_whiskerRight MarkedFin.forgetPromoted MarkedFin.collapse).trans
    (Eq.trans ?_ (nerveMap_whiskerRight_nerveHomotopy (MarkedFin.relabel keepFst)
      MarkedFin.forgetMarked).symm)
  refine nerveHomotopy_congr MarkedFin.promote_collapse ?_
    fun x => heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
  · rw [MarkedFin.relabel_collapse, MarkedFin.relabel_collapse]
  · change (MarkedPos.sendLast .base i).elem? = MarkedPos.forgetKept x.card i
    induction i using Fin.lastCases <;>
      simp [MarkedPos.sendLast, MarkedPos.forgetKept, MarkedPos.elem?]

/-- Merging the promoted point and forgetting it agree as pointed sets. -/
theorem mergePromoted_collapse :
    nerveHomotopy MarkedFin.mergePromoted.{u} ≫ collapse =
      nerveHomotopy MarkedFin.forgetPromoted ≫ collapse := by
  refine (nerveHomotopy_whiskerRight MarkedFin.mergePromoted MarkedFin.collapse).trans
    (Eq.trans ?_ (nerveHomotopy_whiskerRight MarkedFin.forgetPromoted MarkedFin.collapse).symm)
  refine nerveHomotopy_congr rfl ?_ fun x => heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
  · rw [MarkedFin.relabel_collapse, MarkedFin.relabel_collapse]
  · change (MarkedPos.sendLast (.marked ()) i).elem? = (MarkedPos.sendLast .base i).elem?
    induction i using Fin.lastCases <;> simp [MarkedPos.sendLast, MarkedPos.elem?]

/-- The further point forgotten, as pointed sets. -/
theorem forgetAdded_collapse :
    nerveHomotopy MarkedFin.forgetAdded.{u} ≫ collapse =
      relabel MarkedFin.keepNone ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked := by
  refine (nerveHomotopy_whiskerRight MarkedFin.forgetAdded MarkedFin.collapse).trans
    (Eq.trans ?_ (nerveMap_whiskerRight_nerveHomotopy (MarkedFin.relabel MarkedFin.keepNone)
      MarkedFin.forgetMarked).symm)
  refine nerveHomotopy_congr MarkedFin.addPoint_collapse ?_
    fun x => heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
  · rw [Functor.id_comp, MarkedFin.relabel_collapse]
  · change (MarkedPos.sendLast .base i).elem? = MarkedPos.forgetKept x.card i
    induction i using Fin.lastCases <;>
      simp [MarkedPos.sendLast, MarkedPos.forgetKept, MarkedPos.elem?]

/-- Forgetting the promoted point, on a set whose first marked point is absent. -/
theorem asSecond_forgetPromoted :
    nerveMap MarkedFin.asSecond.{u} ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetPromoted =
      nerveHomotopy MarkedFin.forgetAdded := by
  refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans
    (nerveHomotopy_congr rfl ?_ fun x => HEq.rfl)
  rw [MarkedFin.relabel_comp MarkedFin.asSecondIndex keepSnd some fun _ => by
    simp [MarkedFin.asSecondIndex, keepSnd], MarkedFin.relabel_some some fun _ => rfl]

/-- Merging the promoted point, on a set whose first marked point is absent. -/
theorem asSecond_mergePromoted :
    nerveMap MarkedFin.asSecond.{u} ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted =
      nerveHomotopy MarkedFin.mergeAdded := by
  refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans
    (nerveHomotopy_congr rfl ?_ fun x => HEq.rfl)
  rw [MarkedFin.relabel_comp MarkedFin.asSecondIndex keepBoth some fun _ => by
    simp [MarkedFin.asSecondIndex, keepBoth], MarkedFin.relabel_some some fun _ => rfl]

end NMarked

end InfinityCat
