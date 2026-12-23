/-
Logarithms of maps to the circle on the carried sheet of the knot end.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.KnotEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Lemmas.Surface.InteriorNull

/-!
# Logarithms on the carried sheet

When the sheet has genus `g` and one rim, and `2 g` loops below the carried open sheet and as
many maps of the diagram have degrees with non-zero determinant, a map of the diagram with degree
zero along the loops has a logarithm on the carried open sheet.

## Main results

* `Canon.Sutured.KnotEnd.exists_log_sheet`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {K : Knot} {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}

namespace KnotEnd

variable (C : KnotEnd K E φ τ)
  {G : FilledFlow (M := { carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 })
    C.link C.exteriorFlow}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- **A logarithm on the carried open sheet.** -/
theorem exists_log_sheet (hφ : E.IsSheet φ) {g : ℕ}
    (hS : _root_.Surface.IsOfType (E.sheet φ) g 1 0) {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 2 * g) (p : n → C(Circle, D.Surface))
    (hp : ∀ j t, p j t ∈ R.back '' (C.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}))
    (W : n → C(D.Surface, Circle))
    (hdet : (Matrix.of fun i j => Circle.degree ((W i).comp (p j))).det ≠ 0)
    (f : C(D.Surface, Circle)) (hf : ∀ j, Circle.degree (f.comp (p j)) = 0) :
    ∃ ℓ : C(↥(C.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}), ℝ),
      ∀ x : ↥(C.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}),
        Circle.exp (ℓ x) = f (R.back x) := by
  obtain ⟨_, hsurf⟩ := hφ.exists_isSheetSurface
  have := hsurf.isManifold
  have : CompactSpace (E.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  set S := C.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}
  have hint : ∀ x : E.sheet φ, x ∈ (𝓡∂ 2).interior (E.sheet φ) ↔ 0 < E.height x := fun x => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hsurf.mem_boundary]
    exact ⟨fun h => x.2.1.lt_of_ne (Ne.symm h), fun h => h.ne'⟩
  let e : C((𝓡∂ 2).interior (E.sheet φ), S) :=
    ⟨fun x => ⟨C.motion 1 x.1.1, x.1.1, ⟨(hint _).1 x.2, x.1.2.2⟩, rfl⟩,
      ((C.motion 1).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have hback : ∀ y : S, 0 < E.height ((C.motion 1).symm y) ∧ φ ((C.motion 1).symm y) = 1 := by
    rintro ⟨_, x, hx, rfl⟩
    simpa [(C.motion 1).symm_apply_apply] using hx
  let e₀ : C(S, E.sheet φ) := ⟨fun y => ⟨(C.motion 1).symm y, (hback y).1.le, (hback y).2⟩,
    ((C.motion 1).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let e' : C(S, (𝓡∂ 2).interior (E.sheet φ)) :=
    ⟨fun y => ⟨e₀ y, (hint _).2 (hback y).1⟩, e₀.continuous.subtype_mk _⟩
  have hι := R.isOpenEmbedding_sheetFoot C.isExteriorSide.contMDiff_height.continuous
    (C.isSection hφ)
  set ι : C(S, D.Surface) :=
    R.sheetFoot C.isExteriorSide.contMDiff_height.continuous (C.isSection hφ)
  have hlift : ∀ j t, ∃ x : S, ι x = p j t := fun j t => by
    obtain ⟨x, hx, e⟩ := hp j t
    exact ⟨⟨x, hx⟩, e⟩
  choose c hc using hlift
  have hcc : ∀ j, Continuous (c j) := fun j => hι.isInducing.continuous_iff.2 (by
    rw [show ⇑ι ∘ c j = p j from funext (hc j)]
    exact (p j).continuous)
  have hee : ∀ y, e (e' y) = y := fun y => Subtype.ext ((C.motion 1).apply_symm_apply _)
  have hcomp : ∀ (w : C(D.Surface, Circle)) j,
      (w.comp (ι.comp e)).comp (e'.comp ⟨c j, hcc j⟩) = w.comp (p j) := fun w j =>
    ContinuousMap.ext fun t => by
      show w (ι (e (e' (c j t)))) = _
      rw [hee, hc]
      rfl
  obtain ⟨L, hL⟩ := _root_.Surface.exists_log_interior hS hn
    (fun j => e'.comp ⟨c j, hcc j⟩) (fun i => (W i).comp (ι.comp e))
    (by simpa only [hcomp] using hdet) (f.comp (ι.comp e))
    (fun j => by rw [hcomp]; exact hf j)
  exact ⟨L.comp e', fun x => by
    rw [ContinuousMap.comp_apply, hL]
    show f (ι (e (e' x))) = _
    rw [hee]
    rfl⟩

end KnotEnd

end FurtherProofs.RationalSurgery.Canon.Sutured

end
