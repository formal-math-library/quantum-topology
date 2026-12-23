import Canon.Lemmas.InfinityCat.LMOperad
import Canon.Lemmas.InfinityCat.MonoidalSegal

/-!
# Left-tensored infinity-categories by their fibres

A coCartesian fibration over `LM^⊗` is left tensored if its fibre over every object is the product
of its fibres over the entries, by the maps that keep one entry.

See more: Lurie, *Higher algebra*, Proposition 2.1.2.12.

## Main definitions and results

* `CategoryTheory.LM.entryEdge`: the map that keeps an entry, as an edge.
* `InfinityCat.LMLinear.isLeftTensored_of_splitsFibreOver`
-/

universe u

open CategoryTheory SSet Simplicial

namespace CategoryTheory.LM

/-- The map out of an object of `LM^⊗` that keeps one entry, as an edge. -/
def entryEdge (x : LM) (i : Fin x.n) : Edge (lmVertex.{u} x) (lmVertex (LM.ofColor (x.col i))) :=
  Edge.mk (lmEdge (LM.entry x i)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- The vertices of the nerve of `LM^⊗` are its objects. -/
theorem exists_eq_lmVertex (v : lmNerve.{u} _⦋0⦌) : ∃ x, v = lmVertex x :=
  ⟨v.down.obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The edges of `LM^⊗` over the projection to a point are the maps that keep an entry. -/
theorem eq_entryEdge {x : LM} {i : Fin x.n} {g : lmNerve.{u} _⦋1⦌}
    (h₁ : lmNerve.{u}.δ 1 g = lmVertex x)
    (h₂ : lmProj.app _ g = finStarEdge (FinPointed.proj x.n i)) : g = (entryEdge x i).edge := by
  obtain ⟨g⟩ := g
  obtain ⟨a, ⟨n, c⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : a = x := congrArg (fun z : lmNerve.{u} _⦋0⦌ => z.down.obj 0) h₁
  obtain rfl : n = 1 := congrArg (fun z : finPointedNerve.{u} _⦋1⦌ => z.down.obj 1) h₂
  have hf : f.toAss.toFinPointed = FinPointed.proj a.n i :=
    eq_of_heq (congr_arg_heq (fun z : finPointedNerve.{u} _⦋1⦌ => z.down.hom) h₂)
  have hs (j : Fin 1) : f.toAss.fibre j = (LM.entry a i).toAss.fibre j := by
    refine BMInert.eq_singleton_of_nodup (f.toAss.nodup j) i fun k =>
      (f.toAss.mem_fibre k j).trans ?_
    rw [hf]
    change (if k = i then some (0 : Fin 1) else none) = some j ↔ k = i
    rw [Subsingleton.elim j 0]
    split_ifs with hk <;> simp [hk]
  obtain rfl : c = fun _ => a.col i := funext fun j => by
    obtain ⟨k, hk⟩ := f.coloring j
    rw [hs j] at hk
    change [a.col i] = _ at hk
    rcases k with _ | _ | k <;> cases hc : c j <;>
      simp_all [List.replicate_succ, List.replicate_zero]
  exact congrArg lmEdge (LM.Hom.ext (Ass.Hom.ext (hf.trans (LM.entry_map a i).symm) (funext hs)))

end CategoryTheory.LM

namespace InfinityCat.LMLinear

open CategoryTheory.LM

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- **A coCartesian fibration over `LM^⊗` is left tensored** if the maps that keep one entry exhibit
its fibres as products of its fibres over the entries. -/
theorem isLeftTensored_of_splitsFibreOver (hq : IsCoCartesianFibration q)
    (h : ∀ x : LM, SplitsFibreOver q (entryEdge.{u} x)) : SSet.IsLeftTensored q := by
  refine isLeftTensored_iff_isOMonoidal.2 (isOMonoidal_of_splitsFibreOver isInfinityOperad_lmProj hq
    fun {n x Y} ρ ⟨hx, hρ⟩ => ?_)
  obtain ⟨X, rfl⟩ := exists_eq_lmVertex x
  obtain rfl : X.n = n := congrArg (fun z : finPointedNerve.{u} _⦋0⦌ => z.down.obj 0) hx
  have he (i : Fin X.n) : (ρ i).edge = (entryEdge X i).edge := eq_entryEdge (ρ i).src_eq (hρ i).1
  obtain rfl : Y = fun i => lmVertex (LM.ofColor (X.col i)) := funext fun i =>
    (ρ i).tgt_eq.symm.trans ((congrArg _ (he i)).trans (entryEdge X i).tgt_eq)
  obtain rfl : ρ = entryEdge X := funext fun i => Edge.ext (he i)
  exact h X

end InfinityCat.LMLinear
