/-
The surface and the curve of a slice with a handle.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.CappedFun
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.SliceNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# Instanton homology and a handle

A slice gets a handle in a ball away from its surface and its curve.  These stay as they are, and
the slice with the handle separates the ends of the cylinder over the slice.  So its instanton
homology contains that of the slice.

## Main definition

* `FurtherProofs.InstantonKnot.Handle.marked`: the surface and the curve after the handle.

## Main results

* `FurtherProofs.InstantonKnot.Handle.isTransverseCurve_preimage`: the curve.
* `FurtherProofs.InstantonKnot.Handle.exists_injective`: the instanton homologies.
-/

open Function InstantonFloer.Admissible Manifold Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

section Ball

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Ball Y}

/-- A transverse curve away from the handle stays one. -/
theorem isTransverseCurve_preimage {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {w : Set Y}
    (hw : ∀ y ∈ w, y ∉ e.core) (hθw : IsTransverseCurve (𝓡 3) θ w) :
    IsTransverseCurve (𝓡 3) (fun y : e.slice => θ y.1.2) ((fun y => y.1.2) ⁻¹' w) := by
  obtain ⟨n, c, hc, hc', rfl, hcd⟩ := hθw
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : e.slice => y.1.2) := contMDiff_snd.comp e.contMDiff_val
  have hcw (k z) : c k z ∉ e.core := hw _ (mem_iUnion.2 ⟨k, z, rfl⟩)
  let c' (k : Fin n) : C^∞⟮𝓡 1, Circle; 𝓡 3, e.slice⟯ :=
    ⟨fun z => ⟨(0, c k z), (Ball.mem_slice_iff_of_notMem_core (hcw k z)).2 rfl⟩, contMDiffOn_univ.1
      (Ball.contMDiffOn_of_comp_val (contMDiff_const.prodMk (c k).contMDiff).contMDiffOn)⟩
  refine ⟨n, c', fun k => .of_comp (c' k).contMDiff.continuous hp.continuous (hc k),
    fun k l h => .of_image (f := fun y : e.slice => y.1.2) ?_, ?_, fun k t => ?_⟩
  · rw [← range_comp, ← range_comp]
    exact hc' h
  · ext y
    simp only [mem_preimage, mem_iUnion]
    refine exists_congr fun k => ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext (Prod.ext
        ((Ball.mem_slice_iff_of_notMem_core (hz ▸ hcw k z)).1 y.2).symm hz)⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c' k (Circle.exp s)) t :=
      ((c' k).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t
    have h2 := mfderiv_comp_apply t (hp.mdifferentiable (by simp) (c' k (Circle.exp t))) h1 (1 : ℝ)
    obtain ⟨h3, h4⟩ := hcd k t
    refine ⟨fun h5 => h3 (h2.trans ?_), fun h5 => ?_⟩
    · rw [h5]
      exact map_zero _
    · exact (GaugeAnalysis.KnotClosure.angularForm_comp (hθ.mdifferentiable (by simp) _)
        (hp.mdifferentiable (by simp) _) _).trans_ne ((congrArg (fun v =>
          Manifold.angularForm (𝓡 3) θ (c k (Circle.exp t)) fun _ => v) h2).symm.trans_ne (h4 h5))

end Ball

variable {A : Marked} {e : Ball A.Y}

/-- The slice with a handle, with the surface and the curve of the manifold. -/
def marked (he : ∀ y ∈ e.core, y ∉ A.curve ∧ A.surface y ≠ 1) [ConnectedSpace e.slice]
    {oK : Manifold.Orientation (𝓡 3) e.slice}
    (hK : ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt A.orientation (fun y => y.1.2) y) :
    Marked where
  Y := e.slice
  orientation := oK
  surface y := A.surface y.1.2
  contMDiff_surface := A.contMDiff_surface.comp (contMDiff_snd.comp e.contMDiff_val)
  norm_surface _ := A.norm_surface _
  regular_surface y hy := by
    obtain ⟨B, hB, -⟩ := hK y fun h1 => (he _ h1).2 hy
    exact GaugeAnalysis.KnotClosure.angularForm_comp_ne_zero
      (A.contMDiff_surface.mdifferentiable (by simp) _)
      ((contMDiff_snd.comp e.contMDiff_val).mdifferentiable (by simp) y)
      ((funext hB : ⇑B = _) ▸ B.surjective) (A.regular_surface _ hy)
  grading y := A.grading y.1.2
  contMDiff_grading := A.contMDiff_grading.comp (contMDiff_snd.comp e.contMDiff_val)
  norm_grading _ := A.norm_grading _
  curve := (fun y => y.1.2) ⁻¹' A.curve
  isTransverseCurve := isTransverseCurve_preimage A.contMDiff_surface (fun y hy h => (he y h).1 hy)
    A.isTransverseCurve
  odd_ncard := by
    have h := A.odd_ncard
    rwa [← Nat.card_coe_set_eq, Nat.card_congr (Ball.preimageHomeomorph (e := e)
      fun y hy h => (he y h).1 hy.1).toEquiv, Nat.card_coe_set_eq] at h
  genus := A.genus

/-- **The instanton homology of a slice with a handle** contains that of the slice. -/
theorem exists_injective (F : Values) {N : FloerSlice} {e : Ball N.Space}
    (he : ∀ y ∈ e.core, y ∉ N.marked.curve ∧ N.marked.surface y ≠ 1) [ConnectedSpace e.slice]
    {oK : Manifold.Orientation (𝓡 3) e.slice}
    (hK : ∀ y : e.slice, y.1.2 ∉ e.core → oK.PreservesAt N.marked.orientation (fun y => y.1.2) y)
    (hc : ∃ c t b, IsCrossNeck oK N.marked.orientation c t b ∧ ∀ y, c (0, y) = y)
    {a : FloerData (marked he hK).orientation (marked he hK).curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε)
    (hF : Nonempty (InstantonFloer.Closed.OrientedFrame oK)) :
    ∃ f : N.homology →ₗ[ℂ] d.homology, Injective f ∧
      ∀ x, f (N.orientation.muPoint x) = d.muPoint (f x) := by
  obtain ⟨c, t, b, hc, hc0⟩ := hc
  let K : FloerSlice := .ofData d hε hF
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  have hPK : IsLineOf (𝓡 3) ((fun y : e.slice => y.1.2) ⁻¹' N.marked.curve) fun y => P y.1.2 :=
    hP.comp (contMDiff_snd.comp e.contMDiff_val) fun y hy => by
      obtain ⟨B, hB, -⟩ := hK y fun h1 => (he _ h1).1 hy
      exact (funext hB : ⇑B = _) ▸ B.surjective
  obtain ⟨f, hf, -, hfp⟩ := exists_injective_of_isCrossNeck (N := N) (K := K) F hc
    (N.isOfLine hP) (by
      have h2 : (fun y : e.slice => P (c (0, y)).2) = fun y => P y.1.2 :=
        funext fun y => by rw [hc0]
      exact h2 ▸ K.isOfLine hPK)
  exact ⟨f, hf, hfp⟩

end FurtherProofs.InstantonKnot.Handle
