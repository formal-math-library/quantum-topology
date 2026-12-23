/-
The pull back of a double cover to the cover by logarithms.
-/
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.LocallyContractible
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainModel
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The pull back of a double cover to the cover by logarithms

The points with a logarithm of the value of a continuous function form a local homeomorphism, and
the pull back of a double cover to it is a double cover.

## Main results

* `FurtherTheory.LagrangianFloer.isLocalHomeomorph_expProjection`
* `FurtherTheory.LagrangianFloer.isDoubleCovering_logSheets`
-/

open CategoryTheory Topology Set

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Base

variable {U : TopCat.{0}} {f : U → ℂ}

/-- The projection of the cover by logarithms is a local homeomorphism. -/
theorem isLocalHomeomorph_expProjection (hf : Continuous f) :
    IsLocalHomeomorph (expProjection f) := by
  let g : {u : U // f u ≠ 0} → {z : ℂ // z ≠ 0} := fun u => ⟨f u.1, u.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  let e : expCover f ≃ₜ
      {z : {u : U // f u ≠ 0} × ℂ // g z.1 = ⟨Complex.exp z.2, z.2.exp_ne_zero⟩} :=
    { toFun := fun p => ⟨(⟨p.1.1, p.2 ▸ p.1.2.exp_ne_zero⟩, p.1.2), Subtype.ext p.2.symm⟩
      invFun := fun z => ⟨(z.1.1.1, z.1.2), (congrArg Subtype.val z.2).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h : IsOpen {u : U | f u ≠ 0} := isOpen_ne_fun hf continuous_const
  exact h.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    ((Complex.isCoveringMap_exp.pullback_fst hg).isLocalHomeomorph.comp e.isLocalHomeomorph)

/-- Charts of the base give charts of the cover by logarithms. -/
theorem exists_chart_expCover {E : Type*} [TopologicalSpace E] (hf : Continuous f)
    (h : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) (y : expCover f) :
    ∃ e : OpenPartialHomeomorph (expCover f) E, y ∈ e.source := by
  obtain ⟨a, ha, h'⟩ := isLocalHomeomorph_expProjection hf y
  obtain ⟨e, he⟩ := h (expProjection f y)
  exact ⟨a.trans e, by simpa [ha, ← h'] using he⟩

end Base

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}

/-- The projection of the pull back of a double cover to the cover by logarithms. -/
def logSheets (p : Q → U) (f : U → ℂ) (y : {y : Q × ℂ // Complex.exp y.2 = f (p y.1)}) :
    expCover (U := TopCat.of U) f :=
  ⟨(p y.1.1, y.1.2), y.2⟩

/-- The pull back of a double cover to the cover by logarithms is a double cover. -/
theorem isDoubleCovering_logSheets (hp : IsDoubleCovering p) (f : U → ℂ) :
    IsDoubleCovering (logSheets p f) := by
  let e : {y : Q × ℂ // Complex.exp y.2 = f (p y.1)} ≃ₜ
      {z : expCover (U := TopCat.of U) f × Q // expProjection (U := TopCat.of U) f z.1 = p z.2} :=
    { toFun := fun y => ⟨(logSheets p f y, y.1.1), rfl⟩
      invFun := fun z => ⟨(z.1.2, z.1.1.1.2), z.1.1.2.trans (congrArg f z.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext z.2.symm rfl)) rfl)
      continuous_toFun := by
        have := hp.1.continuous
        unfold logSheets
        fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop }
  refine ⟨(hp.1.pullback_fst (expProjection (U := TopCat.of U) f).hom.continuous).comp_homeomorph e,
    fun b => ?_⟩
  refine (ncard_congr (fun y _ => y.1.1) (fun y hy => ?_) (fun y z hy hz h => ?_)
    fun y hy => ?_).trans (hp.2 b.1.1)
  · exact congrArg (fun b => b.1.1) hy
  · exact Subtype.ext (Prod.ext h ((congrArg (fun b => b.1.2) hy).trans
      (congrArg (fun b => b.1.2) hz).symm))
  · have hy : p y = b.1.1 := hy
    exact ⟨⟨(y, b.1.2), b.2.trans (congrArg f hy.symm)⟩, Subtype.ext (Prod.ext hy rfl), rfl⟩

end FurtherTheory.LagrangianFloer

end
