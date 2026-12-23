/-
The marked points of a surface that is cut along circles.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces

/-!
# The marked points of a surface that is cut along circles

A cut surface keeps the marked points of the old one and has one marked point more at the pole of
each hemisphere.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.IsMarked`: these are the marked points.
* `FurtherTheory.FRSGluing.SurfaceCut.toPieces`: the pieces of a cut surface.

## Main results

* `FurtherTheory.FRSGluing.SurfaceCut.proj_rim`: the rims on top are the circles.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier}
  {ε : ℝ}

/-- The marked points of the cut surface `Γ` are those of `E` and one at the pole of each
hemisphere, framed by the image of `(0, 1, 0)`, with these signs and colours. -/
structure CutPieces.IsMarked (K : CutPieces (M := E.surface) f ε Γ.surface)
    (positive : Bool → Bool) (colour : ι → Bool → C) : Prop where
  notMem : ∀ m ∈ E.marks, m.pt ∉ equators f
  old : ∀ m ∈ E.marks,
    HasMark Γ (K.rest m.pt) m.positive (mfderiv (𝓡 2) (𝓡 2) K.rest m.pt m.vec) m.colour
  new : ∀ i b, HasMark Γ (K.cap i b (ofSpace (pole b))) (positive b)
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (K.cap i b ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (colour i b)
  only : ∀ m ∈ Γ.marks, (∃ m' ∈ E.marks, m.pt = K.rest m'.pt) ∨
    ∃ i b, m.pt = K.cap i b (ofSpace (pole b))

theorem pole_mem_polarCap (hε : 0 < ε) (b : Bool) : ofSpace (pole b) ∈ polarCap ε b := by
  refine mem_polarCap_of_nonneg hε ?_
  rw [height, spacePoint_ofSpace_of_sqLength (by cases b <;> simp [sqLength, pole])]
  cases b <;> simp [side, pole]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : ι → C}

namespace SurfaceCut

variable (K : SurfaceCut E f ε U Γ)

/-- The pieces of a cut surface.  There are finitely many, as the poles are marked. -/
@[simps rest cap]
def toPieces : CutPieces (M := E.surface) f ε Γ.surface where
  __ := K
  finite_index := by
    have h : ∀ i, ∃ m ∈ Γ.marks, m.pt = K.cap i true (ofSpace (pole true)) := fun i => by
      obtain ⟨m, hm, h, -⟩ := K.marks_new i true
      exact ⟨m, hm, h⟩
    choose m hm hmp using h
    have : Finite Γ.marks := Γ.finite_marks
    have hp := pole_mem_polarCap K.width.1 true
    refine Finite.of_injective (fun i => (⟨m i, hm i⟩ : Γ.marks)) fun i j h => ?_
    have h' : m i = m j := congrArg Subtype.val h
    exact (K.cap_injective i j true true _ hp _ hp (by rw [← hmp i, ← hmp j, h'])).1

theorem isMarked : K.toPieces.IsMarked (! ·) fun i _ => U i where
  notMem := K.marks_notMem
  old := K.marks_old
  new := K.marks_new
  only := K.marks_only

/-- **The rims of the identified discs are the circles**: on top of the cylinder the rim of a
hemisphere goes to the circle along which it is glued. -/
theorem proj_rim (i : ι) (b : Bool) {u : S2} (hu : height u = 0) :
    K.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i b u) =
      K.cobordism.toBordismB.outEnd (f i u) := by
  obtain ⟨w, hw, hs⟩ := exists_tendsto_of_height_eq_zero hu b
  have hu' : |height u| < ε := by rw [hu, abs_zero]; exact K.width.1
  have hcap : Filter.Tendsto (fun n => K.cap i b (w n)) Filter.atTop (𝓝 (K.cap i b u)) :=
    (K.cap_oriented i b u (mem_polarCap_of_abs hu')).1.continuousAt.tendsto.comp hw
  have hf : Filter.Tendsto (fun n => f i (w n)) Filter.atTop (𝓝 (f i u)) :=
    (K.collar_oriented i u hu').1.continuousAt.tendsto.comp hw
  have h1 : Filter.Tendsto (fun n => K.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i b (w n)))
      Filter.atTop (𝓝 (K.proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i b u))) :=
    (K.proj_continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hcap)
  refine tendsto_nhds_unique h1 (Filter.Tendsto.congr' ?_
    ((K.cobordism.toBordismB.outEnd.continuous.tendsto _).comp hf))
  filter_upwards [hw.eventually ((isOpen_lt continuous_height.abs continuous_const).mem_nhds hu')]
    with n hn
  rw [Function.comp_apply, ← K.proj_top _ (K.toPieces.collar_notMem hn fun h0 => by
    have := hs n
    simp [h0] at this)]
  congr 2
  exact (K.toPieces.cap_eq_rest (mem_polarCap_of_abs hn) (hs n)).symm

end SurfaceCut

end FurtherTheory.FRSGluing

end
