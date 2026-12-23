/-
Isomorphisms of slices which keep or reverse the orientation.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Oriented
import Canon.Lemmas.FurtherProofs.SurgeryFrame.OrientedFrame

/-!
# The signs of isomorphisms of slices

Isomorphisms of slices over diffeomorphisms which keep the orientation have the sign one, and those
over diffeomorphisms which reverse it the sign minus one.

## Main definitions

* `FurtherProofs.InstantonKnot.FloerSlice.ofData`: the slice of given data.
* `FurtherProofs.InstantonKnot.Marked.reversed`: the other orientation.

## Main results

* `FurtherProofs.InstantonKnot.SliceIso.hasSign_true`,
  `FurtherProofs.InstantonKnot.SliceIso.hasSign_false`: the signs.
* `FurtherProofs.InstantonKnot.exists_hasSign_false`: slices with the other orientation.
-/

open scoped Manifold ContDiff
open Set Manifold Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The matrix of a map which reverses orientations has a negative determinant. -/
theorem MetricFrame.IsOriented.exists_matrix_of_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : MetricFrame I M n} {T' : MetricFrame I' N n} {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' N} (hT' : T'.IsOriented o') (hT : T.IsOriented o) {f : N → M}
    {x : N} (h : o'.PreservesAt (-o) f x) : ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det < 0 ∧
      ∀ i, mfderiv I' I f x (T'.frame i x) = ∑ l, B i l • T.frame l (f x) := by
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨hn', h1'⟩ := hT'
  subst hn
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_frameSign_eq_one
    ((frameSign_mfderiv_of_preservesAt h hn'.symm _).trans (h1' x))
  obtain ⟨e, he, heo⟩ := exists_basis_of_frameSign_eq_one (h1 (f x))
  refine ⟨(e.toMatrix b).transpose, ?_, fun i => ?_⟩
  · rw [Matrix.det_transpose, ← Basis.det_apply]
    refine lt_of_le_of_ne (not_lt.1 fun h0 => ?_) (e.isUnit_det b).ne_zero
    have h2 := (Basis.orientation_eq_iff_det_pos e b).2 h0
    rw [heo, hbo] at h2
    exact Module.Ray.ne_neg_self _ h2
  · exact (congrFun hb i).symm.trans ((e.sum_repr (b i)).symm.trans
      (Finset.sum_congr rfl fun l _ => congrArg (_ • ·) (congrFun he l)))

/-- The frames of a slice are positive. -/
theorem FloerSlice.isOriented (N : FloerSlice) : N.frame.IsOriented N.marked.orientation :=
  Official.isOriented_frameCover N.data.isPositive _ _ _

/-- The slice of given data of instanton homology. -/
def FloerSlice.ofData {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε)
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) : FloerSlice where
  marked := A
  data := a
  orientation := d
  parity := ε
  isParity := hε
  reference := (Official.nonempty_markedConnection A.orientation A.isTransverseCurve
    fun i => (a.isPositive i).1).some
  nonempty_orientedFrame := hA

namespace SliceIso

variable {K N : FloerSlice} (e : SliceIso K N)

/-- The sign over a diffeomorphism which keeps the orientation. -/
theorem hasSign_true (h : K.marked.orientation.Preserves N.marked.orientation e.map) :
    e.HasSign true := fun y => by
  obtain ⟨B, hB, hB'⟩ := (K.isOriented.isPositive N.isOriented
    (j := e.map.toHomeomorph.toOpenPartialHomeomorph) e.map.contMDiff.contMDiffOn
      e.map.symm.contMDiff.contMDiffOn fun x _ => h x).exists_matrix y trivial
  exact ⟨B, by simpa [sideSign] using hB, hB'⟩

/-- The sign over a diffeomorphism which reverses the orientation. -/
theorem hasSign_false (h : K.marked.orientation.Reverses N.marked.orientation e.map) :
    e.HasSign false := fun y => by
  obtain ⟨B, hB, hB'⟩ := K.isOriented.exists_matrix_of_neg N.isOriented (h y)
  exact ⟨B, by simpa [sideSign] using hB, hB'⟩

end SliceIso

/-- Marked manifolds with the other orientation. -/
def Marked.reversed (A : Marked) : Marked := { A with orientation := -A.orientation }

/-- The other orientation has frames, too. -/
theorem Marked.nonempty_orientedFrame_reversed {A : Marked}
    (hA : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation)) :
    Nonempty (InstantonFloer.Closed.OrientedFrame A.reversed.orientation) :=
  let ⟨f⟩ := hA
  SurgeryFrame.nonempty_orientedFrame_of_isLocalFrameOn _ f.isFrame

/-- **The reversed slice**: data for the other orientation give a slice whose bundle is the same. -/
theorem exists_hasSign_false (N : FloerSlice)
    {a : FloerData N.marked.reversed.orientation N.marked.reversed.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) :
    ∃ e : SliceIso (.ofData d hε (Marked.nonempty_orientedFrame_reversed N.nonempty_orientedFrame))
      N, e.HasSign false := by
  have h : BoundsModTwo (symmDiff (Diffeomorph.refl (𝓡 3) N.Space ∞ '' N.marked.curve)
      N.marked.curve) := by
    rw [Diffeomorph.coe_refl, image_id, symmDiff_self]
    exact boundsModTwo_empty
  obtain ⟨e, he⟩ := exists_sliceIso (K := .ofData d hε _) (N := N) (.refl (𝓡 3) N.Space ∞) h
  refine ⟨e, e.hasSign_false ?_⟩
  rw [he]
  exact (-N.marked.orientation).preservesAt_id

end FurtherProofs.InstantonKnot
