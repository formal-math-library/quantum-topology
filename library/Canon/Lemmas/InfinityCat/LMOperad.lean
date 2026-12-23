/- The operad of left modules in every universe -/
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.AssociativeOperad
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.InfinityOperad
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory

/-!
# The operad of left modules

The category `LM^⊗` of coloured finite sets and ordered maps is an ∞-operad, in every universe.  So
an infinity-category `q : C ⟶ LM^⊗` left tensored over a monoidal one is an `LM^⊗`-monoidal
infinity-category.

## Main results

* `CategoryTheory.LM.isProductOver_entry`: an object of `LM^⊗` is the product of its entries.
* `SSet.isInfinityOperad_lmProj`: `LM^⊗` is an ∞-operad.
* `SSet.isLeftTensored_iff_isOMonoidal`: left-tensored infinity-categories are the `LM^⊗`-monoidal
  ones.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open ComplementaryLemmas ComplementaryLemmas.OperatorNerve

namespace CategoryTheory.LM

/-- The map out of an object of `LM^⊗` that keeps one entry. -/
def entry (x : LM) (i : Fin x.n) : x ⟶ LM.ofColor (x.col i) :=
  ⟨Ass.ofOrdering [i] (List.nodup_singleton _), fun _ => LM.IsColoring.singleton x.col i⟩

/-- It lies over the projection to one point. -/
theorem entry_map (x : LM) (i : Fin x.n) :
    (LM.toAss ⋙ Ass.toFinPointed).map (entry x i) = FinPointed.proj x.n i :=
  congrArg FinPointed.ofPartial (funext fun j => by simp only [List.mem_singleton])

/-- It is coCartesian over pointed finite sets. -/
theorem isCocartesianOver_entry (x : LM) (i : Fin x.n) :
    IsCocartesianOver (LM.toAss ⋙ Ass.toFinPointed) (entry x i) :=
  LM.isCoCartesian_of_inert _ ((entry_map x i).symm ▸ FinPointed.inert_proj _ i)

/-- An inert map of pointed finite sets lifts to a map out of a given object of `LM^⊗`. -/
theorem exists_lift_of_inert (x : LM) {n : ℕ} (α : FinPointed.of x.n ⟶ FinPointed.of n)
    (hα : FinPointed.inert α) :
    ∃ (c : Fin n → LM.Color) (f : x ⟶ ⟨n, c⟩), (LM.toAss ⋙ Ass.toFinPointed).map f = α := by
  obtain ⟨f, rfl, -⟩ := LittleCubesTower.existsUnique_lift_of_inert α hα
  have h (j : Fin n) : ∃ i, f.fibre j = [i] := by
    obtain ⟨i, hi, hu⟩ := hα j
    cases i with
    | none => exact absurd (f.toFinPointed.hom.map_point.symm.trans hi) (by simp)
    | some i =>
      exact ⟨i, BMInert.eq_singleton_of_nodup (f.nodup j) i fun k => (f.mem_fibre k j).trans
        ⟨fun hk => Option.some_injective _ (hu _ hk), fun hk => hk ▸ hi⟩⟩
  choose s hs using h
  exact ⟨fun j => x.col (s j), ⟨f, fun j => hs j ▸ LM.IsColoring.singleton x.col (s j)⟩, rfl⟩

/-- An object of `LM^⊗` is the product of its entries, relative to pointed finite sets. -/
theorem isProductOver_entry (x : LM) :
    IsProductOver (LM.toAss ⋙ Ass.toFinPointed) (entry x) := by
  intro z α g hg
  obtain ⟨h, ⟨hα, hh⟩, hu⟩ := LittleCubesTower.existsUnique_of_proj
    (fun i => (entry x i).toAss) (entry_map x) α (fun i => (g i).toAss) hg
  have hfib (i : Fin x.n) : h.fibre i = (g i).toAss.fibre (0 : Fin 1) := by
    rw [← hh i]
    exact (List.flatMap_singleton _ _).symm
  exact ⟨⟨h, fun i => hfib i ▸ (g i).coloring (0 : Fin 1)⟩, ⟨hα, fun i => LM.Hom.ext (hh i)⟩,
    fun k hk => LM.Hom.ext (hu k.toAss ⟨hk.1, fun i => congrArg LM.Hom.toAss (hk.2 i)⟩)⟩

end CategoryTheory.LM

namespace SSet

open CategoryTheory.LM

/-- **The operad of left modules** is an ∞-operad. -/
theorem isInfinityOperad_lmProj : IsInfinityOperad lmProj.{u} := by
  refine UniverseLift.isInfinityOperad.{u} (isInfinityOperad_projection
    (P := LM.toAss ⋙ Ass.toFinPointed) (fun x b α hα => ?_) (fun x => ?_) fun n y hy => ?_)
  · obtain ⟨c, f, hf⟩ := exists_lift_of_inert x (n := b) α hα
    exact ⟨⟨b, c⟩, rfl, f, hf.trans (Category.comp_id _).symm,
      LM.isCoCartesian_of_inert f (hf ▸ hα)⟩
  · exact ⟨fun i => LM.ofColor (x.col i), fun _ => rfl, entry x, isProductOver_entry x, fun i =>
      ⟨isCocartesianOver_entry x i, (entry_map x i).trans (Category.comp_id _).symm⟩⟩
  · have h (i : Fin n) : ∃ c, y i = LM.ofColor c := by
      have h := hy i
      generalize y i = z at h
      obtain ⟨m, c⟩ := z
      obtain rfl : m = 1 := h
      exact ⟨c (0 : Fin 1), congrArg (LM.mk 1) (funext fun j => congrArg c (Subsingleton.elim _ _))⟩
    choose c hc using h
    obtain rfl : y = fun i => LM.ofColor (c i) := funext hc
    exact ⟨⟨n, c⟩, rfl, entry ⟨n, c⟩, fun i => ⟨isCocartesianOver_entry ⟨n, c⟩ i,
      (entry_map ⟨n, c⟩ i).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)⟩⟩

/-- The nerve of `LM^⊗` is an infinity-category. -/
instance : Quasicategory lmNerve.{u} :=
  quasicategory_of_innerFibrations_finPointedNerve lmProj isInfinityOperad_lmProj.1

variable {C : SSet.{u}} {q : C ⟶ lmNerve.{u}}

/-- **Left-tensored infinity-categories are the `LM^⊗`-monoidal infinity-categories.** -/
theorem isLeftTensored_iff_isOMonoidal : IsLeftTensored q ↔ IsOMonoidal lmProj q :=
  ⟨fun h => ⟨isInfinityOperad_lmProj, h.1, h.2.1, h.2.2⟩,
    fun h => ⟨h.cocartesian, h.totalOperad, h.inert⟩⟩

end SSet
