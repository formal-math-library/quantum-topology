/-
Slices over twisted surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MappedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.GivenMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.CircleReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceCurve

/-!
# Slices over twisted surfaces

The product of a twisted surface and a circle has data of instanton homology over each product
metric.  The reflection of the circle reverses its orientation and keeps its bundle.

## Main result

* `FurtherProofs.InstantonKnot.IsTwistedSurface.exists_slice`: the data.
-/

open scoped Manifold ContDiff
open Set Manifold Module

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] [BoundarylessManifold I B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B] {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {z₀ : FlatTorus 2}
  {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2} {g' : ℕ}

/-- **The slice over a twisted surface**, with a small perturbation.  The reflection of the circle
is an isomorphism which reverses the orientation. -/
theorem IsTwistedSurface.exists_slice (h : IsTwistedSurface I Q f g')
    (hQ : IsLineField I Q) (hf : ContMDiff I (𝓡 2) ∞ f)
    (hg : IsLineOf (𝓡 2) {z₀} g) (hE : finrank ℝ E = 2) (T₂ : MetricFrame I B 2)
    (T₁ : MetricFrame (𝓡 1) (FlatTorus 1) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : FloerSlice) (Φ : (B × FlatTorus 1) ≃ₘ^∞⟮I.prod (𝓡 1), 𝓡 3⟯ N.Space) (b : Circle)
      (t : AddCircle (1 : ℝ)) (e : SliceIso N N),
      N.marked.IsTwistedProduct g' ∧ N.datum.term.IsSmall ε ∧
      (T₂.prod T₁).IsIsometry N.frame Φ.toHomeomorph.toOpenPartialHomeomorph ∧
      (∀ p, N.marked.surface (Φ p) = (b * circlePoint p.2 : Circle)) ∧
      (N.bundle.IsOfLine fun x => slicedLine g Q f t (Φ.symm x)) ∧ e.HasSign false ∧
      ∀ p, e.map (Φ p) = Φ (p.1, fun _ => 2 • z₀ 0 - p.2 0) := by
  obtain ⟨o, ho⟩ := (T₂.prod T₁).exists_orientation
    (by rw [finrank_prod, hE, finrank_euclideanSpace_fin])
  obtain ⟨A, Φ, b, t, P, R, hA, hΦ, hs, hc, hP, hR, hR'⟩ := h.exists_marked hQ hg o hE
  have hF := hA.isProductOf.nonempty_orientedFrame
  obtain ⟨a, d, q, hq, c, hN, hNε⟩ := A.exists_slice hF
    (ho.pull Φ.symm.isLocalDiffeomorph hΦ.diffeomorph_symm finrank_euclideanSpace_fin) hε
  let N : FloerSlice := ⟨A, a, d, q, hq, c, hF⟩
  let r := (Diffeomorph.refl I B ∞).prodCongr (circleReflection fun _ => z₀ 0)
  let r' : N.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Space := Φ.symm.trans (r.trans Φ)
  have hr (p) : r' (Φ p) = Φ (p.1, fun _ => 2 • z₀ 0 - p.2 0) := by
    show Φ (r (Φ.symm (Φ p))) = _
    rw [Φ.symm_apply_apply]
    exact congrArg Φ (Prod.ext rfl (circleReflection_apply _ _))
  have hrc : r' '' N.marked.curve = N.marked.curve := by
    have h1 (p) (hp : Φ p ∈ A.curve) : r' (Φ p) ∈ A.curve := hr p ▸ hc p hp
    have h2 (p) : r' (r' (Φ p)) = Φ p := by
      rw [hr, hr]
      exact congrArg Φ (Prod.ext rfl (funext fun i => by simp [Subsingleton.elim i 0]))
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_ <;>
      obtain ⟨p, rfl⟩ : ∃ p, Φ p = x := ⟨_, Φ.apply_symm_apply x⟩
    exacts [h1 p hx, ⟨_, h1 p hx, h2 p⟩]
  obtain ⟨e, he⟩ := exists_sliceIso (K := N) (N := N) r' (by
    rw [hrc, symmDiff_self]
    exact boundsModTwo_empty)
  refine ⟨N, Φ, b, t, e, hA, hNε, ?_, hs, (N.isOfLine hP).of_mapsLine
    ((hQ.sliced hg.toIsLineField hf t).comp Φ.symm.contMDiff) hR hR', e.hasSign_false ?_,
    fun p => by rw [he, hr]⟩
  · have h1 := (MetricFrame.isIdentification_pull (T := T₂.prod T₁) Φ.symm.isLocalDiffeomorph
      (e := Φ.symm.toHomeomorph.toOpenPartialHomeomorph) fun _ _ => rfl).isIsometry
    simpa using h1.symm.trans hN.symm
  · rw [he]
    have h1 (p) : o.PreservesAt (-A.orientation) (r.trans Φ) p :=
      (hΦ (r p)).neg_neg.comp (reverses_circleReflection o _ p) (Φ.mdifferentiable (by simp) _)
        (r.mdifferentiable (by simp) _)
    exact fun x => (h1 (Φ.symm x)).comp (hΦ.diffeomorph_symm x)
      ((r.trans Φ).mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) _)

end FurtherProofs.InstantonKnot
