/-
The exchanges of the free BP Hopf algebra have the standard maps.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Doubling
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Exchange
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.StdStates

/-!
# The standard maps of the free category

* `HandleCalculus.FreeBP.RibbonData.exch_separate`: separate chords exchange by the braiding.
* `HandleCalculus.FreeBP.RibbonData.comul_exch_nested`: the doubled chord with its inner copy
  raised and set beside the outer one carries the coproduct.
* `HandleCalculus.FreeBP.stdMaps_of_generators`: chord operations given by the generators of the
  free category have the standard maps.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra PROB PROB.Presented FreeBPHopfCat
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

namespace RibbonData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (K : RibbonData X)

/-- Separate chords, the right one higher, exchange by the braiding. -/
theorem exch_separate : K.exch (2, 3) (0, 1) = (β_ X X).hom := by
  rw [exch, K.swap_of_lt ⟨by simp, by simp, by simp [ChordApart]⟩ (by simp),
    prefixAct_none (by simp), K.crossInv_trivial, Iso.hom_inv_id, Category.comp_id]

/-- The doubled chord with its inner copy raised and set beside the outer one. -/
theorem comul_exch_nested :
    (Δ[X] ≫ (β_ X X).inv) ≫ K.exch (0, 3) (1, 2) ≫ K.exch (2, 3) (0, 1) = Δ[X] := by
  rw [K.exch_separate, exch, K.swap_of_gt (by simp), prefixAct_both (by simp) (by simp)]
  simp [K.comul_cross_adjoint]

/-- Two separate neighbours, the left one higher, join by the product. -/
theorem mergeMap_separate : K.mergeMap 1 (0, 1) (2, 3) = μ[X] :=
  rfl

end RibbonData

/-- Chord operations given by the generators of the free category have the standard maps. -/
theorem stdMaps_of_generators (d : OpsData FreeBPHopfCat.gen)
    (hu : letI := FreeBPHopfCat.bpHopfObj.hopf; d.unit = η[FreeBPHopfCat.gen])
    (hL : d.integral = FreeBPHopfCat.bpHopfObj.cointegral)
    (hl : d.close = FreeBPHopfCat.bpHopfObj.integral)
    (he : letI := FreeBPHopfCat.bpHopfObj.hopf; d.counit = ε[FreeBPHopfCat.gen])
    (hm : letI := FreeBPHopfCat.bpHopfObj.hopf;
      ∀ i a b, d.merge i a b = (RibbonData.ofBP FreeBPHopfCat.bpHopfObj).mergeMap i a b)
    (hf : letI := FreeBPHopfCat.bpHopfObj.hopf;
      ∀ o, d.flipMap o = (RibbonData.ofBP FreeBPHopfCat.bpHopfObj).flipMap o)
    (hc : letI := FreeBPHopfCat.bpHopfObj.hopf;
      d.comul = Δ[FreeBPHopfCat.gen] ≫ (β_ FreeBPHopfCat.gen FreeBPHopfCat.gen).inv)
    (hx : letI := FreeBPHopfCat.bpHopfObj.hopf;
      ∀ a b, d.exch a b = (RibbonData.ofBP FreeBPHopfCat.bpHopfObj).exch a b) :
    StdMaps d := by
  let := FreeBPHopfCat.bpHopfObj.hopf
  constructor
  · exact hu
  · exact hL
  · exact hl
  · exact he
  · rw [hm, RibbonData.mergeMap_separate]
    rfl
  · rw [hf]
    exact (Presented.homMk_comp _ _).symm
  · rw [hf]
    exact (Presented.homMk_comp _ _).symm
  · rw [hc, hx, hx, RibbonData.comul_exch_nested]
    rfl
  · rw [hx, RibbonData.exch_separate]

end HandleCalculus.FreeBP
