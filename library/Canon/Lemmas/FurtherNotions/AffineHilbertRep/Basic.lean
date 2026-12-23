/-
Hilbert representations of the affine Temperley-Lieb category: composites, irreducibility and
the representations in which whole turns act trivially.
-/
import Canon.FurtherNotions.AffineHilbertRep
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep

/-!
# Hilbert representations of the affine Temperley–Lieb category

The morphisms are handled as pairs of a scalar and a shaded diagram, as for the annular category.

## Main results

* `FurtherNotions.AffineHilbertRep.IsIrreducible.dense_span_range_map`: in an irreducible representation
  the images of a nonzero vector span a dense subspace of each space.
* `FurtherNotions.AffineHilbertRep.IsIrreducible.unitarilyEquivalent_of_inner_eq`: two irreducible
  representations with vectors of the same state are unitarily equivalent.
* `FurtherNotions.AffineHilbertRep.toAnnular`: a representation in which diagrams that differ by whole
  turns act alike is one of the annular category.
-/

universe u v

open scoped InnerProductSpace
open AnnularTL AnnularTL.HilbertRep

namespace FurtherNotions.AffineHilbertRep

variable {δ : ℝ}

/-- The operators of two diagrams that compose to a third without erased circles compose to its
operator. -/
theorem map_comp_map (V : AffineHilbertRep.{u} δ) {x y z : ShadedObj} {E : ShadedDiagram y z}
    {D : ShadedDiagram x y} {F : ShadedDiagram x z} (h : E.1.comp D.1 = F.1)
    (hc : E.1.circles D.1 = 0) : (V.map E).comp (V.map D) = V.map F := by
  rw [V.map_comp E D, hc, pow_zero, one_smul]
  exact congrArg V.map (Subtype.ext h)

/-- The operator of a scalar multiple of a diagram. -/
noncomputable def act (V : AffineHilbertRep.{u} δ) (x y : ShadedObj) (f : ScaledDiagram x y) :
    V.space x →L[ℂ] V.space y :=
  f.1 • V.map f.2

/-- The radial diagram acts as the identity. -/
theorem act_scaledId (V : AffineHilbertRep.{u} δ) (x : ShadedObj) (v : V.space x) :
    V.act x x (scaledId x) v = v := by
  simp [act, scaledId, V.map_id]

/-- The composite of two multiples of diagrams at the loop value `δ`. -/
noncomputable abbrev scaledComp (δ : ℝ) {x y z : ShadedObj} (g : ScaledDiagram y z)
    (f : ScaledDiagram x y) : ScaledDiagram x z :=
  HilbertRep.scaledComp δ (fun E D => E.2.comp D.2) g f

/-- The reflection of a multiple of a diagram. -/
noncomputable abbrev scaledAdjoint {x y : ShadedObj} (f : ScaledDiagram x y) : ScaledDiagram y x :=
  HilbertRep.scaledAdjoint (fun D => D.2.adjoint) f

/-- The operators respect composites. -/
theorem act_scaledComp (V : AffineHilbertRep.{u} δ) {x y z : ShadedObj} (g : ScaledDiagram y z)
    (f : ScaledDiagram x y) (v : V.space x) :
    V.act x z (scaledComp δ g f) v = V.act y z g (V.act x y f v) := by
  have h := congr($(V.map_comp g.2 f.2) v)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at h
  simp only [act, scaledComp, HilbertRep.scaledComp, smul_apply, map_smul, h, smul_smul]
  congr 1
  ring

/-- The operators respect reflection. -/
theorem inner_act (V : AffineHilbertRep.{u} δ) {x y : ShadedObj} (f : ScaledDiagram x y)
    (v : V.space x) (w : V.space y) :
    ⟪V.act x y f v, w⟫_ℂ = ⟪v, V.act y x (scaledAdjoint f) w⟫_ℂ := by
  simp only [act, scaledAdjoint, HilbertRep.scaledAdjoint, smul_apply, inner_smul_left,
    inner_smul_right]
  rw [V.inner_map f.2]

/-- Irreducibility in the form used by the general lemmas. -/
theorem IsIrreducible.closedIrreducible {V : AffineHilbertRep.{u} δ} (hV : V.IsIrreducible) :
    StarFamily.ClosedIrreducible V.act := by
  intro W hW hinv
  have hD : ∀ x y (D : ShadedDiagram x y), ∀ v ∈ W x, V.map D v ∈ W y := fun x y D v hv => by
    simpa [act] using hinv ((1, D) : ScaledDiagram x y) v hv
  exact (hV.2 W hW hD).imp funext funext

/-- In an irreducible representation the images of a nonzero vector under the diagrams to one
boundary span a dense subspace. -/
theorem IsIrreducible.dense_span_range_map {V : AffineHilbertRep.{u} δ} (hV : V.IsIrreducible)
    {x : ShadedObj} {v : V.space x} (hv : v ≠ 0) (y : ShadedObj) :
    Dense (Submodule.span ℂ (Set.range fun D : ShadedDiagram x y => V.map D v) :
      Set (V.space y)) := by
  have h := StarFamily.span_range_act_topologicalClosure_eq_top (H := ScaledDiagram) (V := V.space)
    (act := V.act) (scaledComp δ) V.act_scaledComp scaledId V.act_scaledId hV.closedIrreducible hv y
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2 h).mono (Submodule.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  exact Submodule.smul_mem _ f.1 (Submodule.subset_span ⟨f.2, rfl⟩)

/-- Two irreducible representations are unitarily equivalent if a nonzero vector of the one and a
vector of the other, at the same boundary, have the same inner products with their images. -/
theorem IsIrreducible.unitarilyEquivalent_of_inner_eq {V : AffineHilbertRep.{u} δ}
    {W : AffineHilbertRep.{v} δ} (hV : V.IsIrreducible) (hW : W.IsIrreducible) {x : ShadedObj}
    {v : V.space x} (hv : v ≠ 0) {w : W.space x}
    (h : ∀ D : ShadedDiagram x x, ⟪v, V.map D v⟫_ℂ = ⟪w, W.map D w⟫_ℂ) :
    V.UnitarilyEquivalent W := by
  obtain ⟨U, hU, -⟩ := StarFamily.exists_intertwiner_of_state_eq (H := ScaledDiagram)
    (V := V.space) (W := W.space) (act := V.act) (act' := W.act) (scaledComp δ) V.act_scaledComp
    W.act_scaledComp scaledId V.act_scaledId W.act_scaledId scaledAdjoint V.inner_act W.inner_act
    hV.closedIrreducible hW.closedIrreducible hv (w := w) fun f => by
      simp only [act, smul_apply, inner_smul_right, h f.2]
  refine ⟨U, fun x y D a => ?_⟩
  simpa [act] using hU x y (1, D) a

/-- A representation of the affine category in which diagrams that differ by whole turns act alike,
as a representation of the annular category. -/
noncomputable def toAnnular (V : AffineHilbertRep.{u} δ)
    (h : ∀ (x y : ShadedObj) (D D' : ShadedDiagram x y), D.1.LooselyEquivalent D'.1 →
      V.map D = V.map D') : ShadedRep.{u} δ where
  space := V.space
  normedAddCommGroup := V.normedAddCommGroup
  innerProductSpace := V.innerProductSpace
  completeSpace := V.completeSpace
  map := V.map
  map_eq_of_looselyEquivalent := h _ _
  map_id x _ := V.map_id x
  map_comp E D _ := V.map_comp E D
  inner_map D _ v w := V.inner_map D v w

end FurtherNotions.AffineHilbertRep
