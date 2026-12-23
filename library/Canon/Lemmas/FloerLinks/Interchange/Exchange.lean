/-
Pieces in disjoint discs commute.
-/
import Canon.Lemmas.FloerLinks.Interchange.Euler
import Canon.Lemmas.FloerLinks.Interchange.Moves
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite

/-!
# Interchange

Two pieces in disjoint discs realised in either order give one map of state spaces: colourings
correspond by the pigments on twins, with the same numerators and Euler characteristics, and
moves exchange their circles.

## Main results

* `FloerLinks.Interchange.foamMap_comp_exchange`: **interchange**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality

noncomputable section

namespace FloerLinks.Interchange

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {U U' : Set (ℝ × ℝ)} {T S : LocalTerm N}
  {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'} {V' : FoamBetween Γ Γ₂} {V : FoamBetween Γ₂ Γ'}
  (h : IsSquare N U U' Γ Γ₁ Γ₂ Γ') (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V)
  (hW' : S.IsRealizedBy U' W') (hV' : S.IsRealizedBy U' V')

include h hW hV hW' hV'

/-- **One colouring of the other order** has the same ends and pigments on twins. -/
theorem existsUnique_exchanged (c : Colouring N (W.toSlab.stack W'.toSlab).toFoam) :
    ∃! c' : Colouring N (V'.toSlab.stack V.toSlab).toFoam, IsExchanged U U' W W' V' V c c' := by
  obtain ⟨γ₂, C, C', huniq⟩ := h.exists_contexts hW hV hW' hV' _ _
    (W.toSlab.topPigments_lowerColouring W'.toSlab c)
  obtain ⟨z, ⟨hz, hzb, hzt⟩, hzu⟩ := C.existsUnique_twinColouring hW hV
    (y := W.toSlab.lowerColouring W'.toSlab c) rfl rfl
  obtain ⟨z', ⟨hz', hzb', hzt'⟩, hzu'⟩ := C'.existsUnique_twinColouring hW' hV'
    (y := W.toSlab.upperColouring W'.toSlab c) rfl rfl
  have e : V'.toSlab.topPigments z' = V.toSlab.bottomPigments z := hzt'.trans hzb.symm
  obtain ⟨ha, hb⟩ := SlabFoam.restrict_glueColouring V'.toSlab V.toSlab z' z e
  refine ⟨V'.toSlab.glueColouring V.toSlab z' z e, ⟨?_, ?_, ?_, ?_⟩, fun d hd => ?_⟩
  · rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack, ha]
    exact hzb'
  · rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack, hb]
    exact hzt
  · rw [hb]
    exact hz
  · rw [ha]
    exact hz'
  · obtain ⟨e₁, e₂, -, e₄⟩ := hd.ends
    have em := huniq _ _ e₁ e₄ e₂
    exact (V'.toSlab.stackColouringEquiv V.toSlab).injective (Subtype.ext (Prod.ext
      ((hzu' _ ⟨hd.twin', e₁, e₄.trans em⟩).trans ha.symm)
      ((hzu _ ⟨hd.twin, em, e₂⟩).trans hb.symm)))

variable {c : Colouring N (W.toSlab.stack W'.toSlab).toFoam}
  {c' : Colouring N (V'.toSlab.stack V.toSlab).toFoam}

omit h in
/-- Exchanged colourings have one numerator. -/
theorem IsExchanged.numerator_eq (E : IsExchanged U U' W W' V' V c c') :
    (V'.toSlab.stack V.toSlab).numerator c' = (W.toSlab.stack W'.toSlab).numerator c := by
  rw [SlabFoam.numerator_stack, SlabFoam.numerator_stack]
  exact (congrArg₂ (· * ·) (numerator_eq_of_isTwinColouring hW' hV' E.twin')
    (numerator_eq_of_isTwinColouring hW hV E.twin)).trans (mul_comm _ _)

open Classical in
/-- Exchanged colourings have one Euler characteristic on surfaces over closed curves. -/
theorem IsExchanged.eulerChar_eq (E : IsExchanged U U' W W' V' V c c')
    {P : Finset (Fin N) → Prop}
    (hP : ∀ (A : PlaneWeb) (α : Fin A.numEdges → Finset (Fin N)), A.IsColouring α →
      A.eulerOf (Finset.univ.filter fun e => P (α e)) = 0) :
    eulerChar (V'.toSlab.stack V.toSlab).vertex (Finset.univ.filter fun t => P (c'.pigments t)) =
      eulerChar (W.toSlab.stack W'.toSlab).vertex
        (Finset.univ.filter fun t => P (c.pigments t)) := by
  obtain ⟨C, C'⟩ := E.contexts h hW hV hW' hV'
  have k₁ := eulerChar_eq_of_closed C hW hV rfl rfl E.twin
    (hP _ _ (W.isColouring_bottomPigments _)) (hP _ _ (V.isColouring_bottomPigments _))
  have k₂ := eulerChar_eq_of_closed C' hW' hV' rfl rfl E.twin'
    (hP _ _ (W'.isColouring_bottomPigments _)) (hP _ _ (V'.isColouring_bottomPigments _))
  rw [SlabFoam.eulerChar_stack, SlabFoam.eulerChar_stack,
    hP _ _ (V'.toSlab.isColouring_topPigments _), hP _ _ (W.toSlab.isColouring_topPigments _),
    sub_zero, sub_zero]
  exact (congrArg₂ (· + ·) k₂ k₁).trans (add_comm _ _)

omit c c'

/-- The colour matrices of the two orders are one. -/
theorem colourMatrix_stack_exchange :
    SlabFoam.colourMatrix N (W.toSlab.stack W'.toSlab) =
      SlabFoam.colourMatrix N (V'.toSlab.stack V.toSlab) := by
  classical
  choose f hf hfu using existsUnique_exchanged h hW hV hW' hV'
  choose g hg hgu using existsUnique_exchanged h.symm hV' hW' hV hW
  refine colourMatrix_eq_of_exchange
    ⟨f, g, fun c => (hgu _ c (hf c).symm).symm, fun d => (hfu _ d (hg d).symm).symm⟩
    (fun c => (hf c).bottom) (fun c => (hf c).top) (fun c => (hf c).numerator_eq hW hV hW' hV')
    (fun c i => ?_) (fun c i k => ?_)
    (fun c _ _ i k => ⟨_, _, (hf c).isCircleExchange h hW hV hW' hV' i k⟩)
  · convert (hf c).eulerChar_eq h hW hV hW' hV' (P := fun s => i ∈ s)
      (fun A α hα => by convert hα.eulerOf_monochrome i) using 3 <;>
      (ext t; simp [Colouring.monochrome])
  · convert (hf c).eulerChar_eq h hW hV hW' hV' (P := fun s => ¬ (i ∈ s ↔ k ∈ s))
      (fun A α hα => by convert PlaneWeb.eulerOf_bichrome hα i k) using 3 <;>
      (ext t; simp [Colouring.bichrome])

/-- **Interchange.**  Pieces in disjoint discs realised in either order give one map. -/
theorem foamMap_comp_exchange :
    (StateSpace.foamMap N ℤ W').comp (StateSpace.foamMap N ℤ W) =
      (StateSpace.foamMap N ℤ V).comp (StateSpace.foamMap N ℤ V') := by
  refine StateSpace.foamMap_comp_eq_of_colourMatrix W W' V' V ?_
  have hΓ := h.fillable Γ (by simp)
  have h₁ := h.fillable Γ₁ (by simp)
  have h₂ := h.fillable Γ₂ (by simp)
  have h' := h.fillable Γ' (by simp)
  have k := colourMatrix_stack_exchange h hW hV hW' hV'
  rwa [SlabFoam.colourMatrix_stack _ _ h₁, SlabFoam.colourMatrix_stack _ _ h₂,
    SlabFoam.colourMatrix_toSlab W hΓ h₁, SlabFoam.colourMatrix_toSlab W' h₁ h',
    SlabFoam.colourMatrix_toSlab V' hΓ h₂, SlabFoam.colourMatrix_toSlab V h₂ h'] at k

end FloerLinks.Interchange

end
