/-
A piece in a disc passes traces that keep its colours.
-/
import Canon.Lemmas.FloerLinks.Interchange.Euler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite
import Canon.Lemmas.FurtherProofs.OuterPassing.Moves

/-!
# A piece passes traces

The piece followed by a trace and a trace followed by the piece give one map of state spaces:
colourings correspond by the pigments on twins, the traces add neither dots nor Euler
characteristic, and moves exchange the circles.

## Main results

* `FloerLinks.OuterPassing.existsUnique_passed`: the colourings correspond.
* `FloerLinks.OuterPassing.foamMap_comp_passage`: **a piece passes traces**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality FloerLinks.Interchange
  FloerLinks.TraceMatching FloerLinks.Trace

noncomputable section

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {ω ω' : PlaneIsotopy}
  {P : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} {T : FoamBetween Γ Δ}
  {T' : FoamBetween Γ' Δ'} (h : IsPassage N U ω ω' T T') (hW : P.IsRealizedBy U W)
  (hV : P.IsRealizedBy U V)

include h hW hV

/-- **One colouring after the traces.** -/
theorem existsUnique_passed (c : Colouring N (W.toSlab.stack T'.toSlab).toFoam) :
    ∃! c' : Colouring N (T.toSlab.stack V.toSlab).toFoam, IsPassed U W T' T V c c' := by
  have PT := polyhedron_of_isTraceFoam ω h.firstTrace
  set y := W.toSlab.lowerColouring T'.toSlab c
  set x' := W.toSlab.upperColouring T'.toSlab c
  set x := spreadColouring PT (W.isColouring_bottomPigments y)
  have hx : T.bottomPigments x = W.bottomPigments y := bottomPigments_spreadColouring PT _
  have C := h.isContext hW y x x' hx (W.toSlab.topPigments_lowerColouring T'.toSlab c).symm
  obtain ⟨z, ⟨hz, hzb, hzt⟩, -⟩ := C.existsUnique_twinColouring hW hV (y := y) rfl rfl
  obtain ⟨ha, hb⟩ := SlabFoam.restrict_glueColouring T.toSlab V.toSlab x z hzb.symm
  refine ⟨T.toSlab.glueColouring V.toSlab x z hzb.symm, ⟨?_, ?_, ?_⟩, fun d hd => ?_⟩
  · rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack, ha]
    exact hx
  · rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack, hb]
    exact hzt
  · rw [hb]
    exact hz
  · obtain ⟨e₁, -, -, e₄⟩ := hd.ends
    have ex : T.toSlab.lowerColouring V.toSlab d = x :=
      eq_of_bottomPigments_eq PT (e₁.trans hx.symm)
    exact (T.toSlab.stackColouringEquiv V.toSlab).injective (Subtype.ext (Prod.ext
      (ex.trans ha.symm)
      ((eq_of_isTwinColouring (C.looksAlike hW hV) hd.twin hz
        (e₄.symm.trans ((congrArg T.topPigments ex).trans hzb.symm))).trans hb.symm)))

/-- **One colouring before the traces.** -/
theorem existsUnique_passed' (d : Colouring N (T.toSlab.stack V.toSlab).toFoam) :
    ∃! c : Colouring N (W.toSlab.stack T'.toSlab).toFoam, IsPassed U W T' T V c d := by
  have PT' := polyhedron_of_isTraceFoam ω' h.secondTrace
  set x := T.toSlab.lowerColouring V.toSlab d
  set z := T.toSlab.upperColouring V.toSlab d
  have L : LooksAlike U W V :=
    { strict := h.strict
      walls := RootValue.hasWalls_of_isRealizedBy h.strict h.closed hW
      walls' := RootValue.hasWalls_of_isRealizedBy h.strict h.closed hV
      arcs := h.arcs Γ (by simp)
      arcs' := h.arcs Δ (by simp)
      inner := h.inner
      pieces := hW.1.symm.trans hV.1 }
  have e : T.topPigments x = V.bottomPigments z := T.toSlab.topPigments_lowerColouring V.toSlab d
  obtain ⟨y, hy, hyb⟩ := exists_twinColouring_of_bottom L.symm (T.isColouring_bottomPigments x) z
    (fun a b ha hb ht hh => e ▸ (h.colours x b a (ht ▸ ha) (hh ▸ hb) ht.symm hh.symm).symm)
  set x' := spreadColouring PT' (W.isColouring_topPigments y)
  have hx' : T'.bottomPigments x' = W.topPigments y := bottomPigments_spreadColouring PT' _
  have C := h.isContext hW y x x' hyb.symm hx'
  obtain ⟨z₀, ⟨-, hzt⟩, hu⟩ :
      ∃ z₀, (V.bottomPigments z₀ = T.topPigments x ∧ V.topPigments z₀ = T'.topPigments x') ∧
        z₀ = z := by
    obtain ⟨z₀, ⟨ht, hb, hz⟩, -⟩ := C.existsUnique_twinColouring hW hV (y := y) rfl rfl
    exact ⟨z₀, ⟨hb, hz⟩, eq_of_isTwinColouring L ht hy.symm (hb.trans e)⟩
  subst hu
  obtain ⟨ha, hb⟩ := SlabFoam.restrict_glueColouring W.toSlab T'.toSlab y x' hx'.symm
  refine ⟨W.toSlab.glueColouring T'.toSlab y x' hx'.symm, ⟨?_, ?_, ?_⟩, fun c hc => ?_⟩
  · rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack, ha]
    exact hyb.symm
  · rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack, hb]
    exact hzt
  · rw [ha]
    exact hy.symm
  · obtain ⟨e₁, -, e₃, -⟩ := hc.ends
    have ey : W.toSlab.lowerColouring T'.toSlab c = y :=
      eq_of_isTwinColouring L.symm hc.twin.symm hy (e₁.symm.trans hyb.symm)
    exact (W.toSlab.stackColouringEquiv T'.toSlab).injective (Subtype.ext (Prod.ext
      (ey.trans ha.symm)
      ((eq_of_bottomPigments_eq PT'
        (e₃.symm.trans ((congrArg W.topPigments ey).trans hx'.symm))).trans hb.symm)))

omit h hW hV in
/-- A trace has one as numerator. -/
private theorem numerator_trace {A B : PlaneWeb} {X : FoamBetween A B} {ψ : PlaneIsotopy}
    (hX : IsTraceFoam ψ X) (c : Colouring N X.toFoam) : X.toSlab.numerator c = 1 :=
  Finset.prod_eq_one fun F _ => by
    show MvPolynomial.rename _ (X.decoration F).1 = 1
    rw [hX.1 F]
    exact map_one _

/-- Corresponding colourings have one numerator. -/
theorem IsPassed.numerator_eq {c : Colouring N (W.toSlab.stack T'.toSlab).toFoam}
    {c' : Colouring N (T.toSlab.stack V.toSlab).toFoam} (E : IsPassed U W T' T V c c') :
    (T.toSlab.stack V.toSlab).numerator c' = (W.toSlab.stack T'.toSlab).numerator c := by
  rw [SlabFoam.numerator_stack, SlabFoam.numerator_stack, numerator_trace h.firstTrace,
    numerator_trace h.secondTrace, one_mul, mul_one]
  exact numerator_eq_of_isTwinColouring hW hV E.twin

open Classical in
/-- Corresponding colourings have one Euler characteristic on surfaces over closed curves. -/
theorem IsPassed.eulerChar_eq {c : Colouring N (W.toSlab.stack T'.toSlab).toFoam}
    {c' : Colouring N (T.toSlab.stack V.toSlab).toFoam} (E : IsPassed U W T' T V c c')
    {S : Finset (Fin N) → Prop} (hS : IsCurveSelection S) :
    eulerChar (T.toSlab.stack V.toSlab).vertex (Finset.univ.filter fun t => S (c'.pigments t)) =
      eulerChar (W.toSlab.stack T'.toSlab).vertex
        (Finset.univ.filter fun t => S (c.pigments t)) := by
  have C := E.context h hW
  have k := eulerChar_eq_of_closed C hW hV rfl rfl E.twin
    (hS.2 _ _ (W.isColouring_bottomPigments _)) (hS.2 _ _ (V.isColouring_bottomPigments _))
  rw [SlabFoam.eulerChar_stack, SlabFoam.eulerChar_stack,
    hS.2 _ _ (T.toSlab.isColouring_topPigments _), hS.2 _ _ (W.toSlab.isColouring_topPigments _),
    sub_zero, sub_zero]
  refine (congrArg₂ (· + ·) (eulerChar_trace_eq_zero h.firstTrace _ hS) k).trans ?_
  rw [zero_add]
  exact (add_zero _).symm.trans
    (congrArg _ (eulerChar_trace_eq_zero h.secondTrace (W.toSlab.upperColouring T'.toSlab c) hS).symm)

/-- The colour matrices of the two orders are one. -/
theorem colourMatrix_stack_passage :
    SlabFoam.colourMatrix N (W.toSlab.stack T'.toSlab) =
      SlabFoam.colourMatrix N (T.toSlab.stack V.toSlab) := by
  classical
  choose f hf hfu using existsUnique_passed h hW hV
  choose g hg hgu using existsUnique_passed' h hW hV
  refine colourMatrix_eq_of_exchange
    ⟨f, g, fun c => (hgu _ c (hf c)).symm, fun d => (hfu _ d (hg d)).symm⟩
    (fun c => (hf c).bottom) (fun c => (hf c).top) (fun c => (hf c).numerator_eq h hW hV)
    (fun c i => ?_) (fun c i k => ?_)
    (fun c _ _ i k => ⟨_, _, (hf c).isCircleExchange h hW hV i k⟩)
  · convert (hf c).eulerChar_eq h hW hV (isCurveSelection_monochrome i) using 3 <;>
      (ext t; simp [Colouring.monochrome])
  · convert (hf c).eulerChar_eq h hW hV (isCurveSelection_bichrome i k) using 3 <;>
      (ext t; simp [Colouring.bichrome])

/-- **A piece passes traces.**  Before or after them it gives one map of state spaces. -/
theorem foamMap_comp_passage :
    (StateSpace.foamMap N ℤ T').comp (StateSpace.foamMap N ℤ W) =
      (StateSpace.foamMap N ℤ V).comp (StateSpace.foamMap N ℤ T) := by
  refine StateSpace.foamMap_comp_eq_of_colourMatrix W T' T V ?_
  have hΓ := h.fillable Γ (by simp)
  have h₁ := h.fillable Γ' (by simp)
  have h₂ := h.fillable Δ (by simp)
  have h' := h.fillable Δ' (by simp)
  have k := colourMatrix_stack_passage h hW hV
  rwa [SlabFoam.colourMatrix_stack _ _ h₁, SlabFoam.colourMatrix_stack _ _ h₂,
    SlabFoam.colourMatrix_toSlab W hΓ h₁, SlabFoam.colourMatrix_toSlab T' h₁ h',
    SlabFoam.colourMatrix_toSlab T hΓ h₂, SlabFoam.colourMatrix_toSlab V h₂ h'] at k

end FloerLinks.OuterPassing

end
