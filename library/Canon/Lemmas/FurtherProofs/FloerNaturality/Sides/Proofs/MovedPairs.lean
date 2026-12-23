/-
The pairs of handlebodies of diagrams that are carried along.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# Diffeomorphisms between the surfaces of diagrams

A based diffeomorphism of a three-manifold that carries the lower handlebody of one diagram to that
of another is, on the surfaces, a diffeomorphism of the based surfaces on which the diagrams are
read, and carries the pair of handlebodies of the first diagram to that of the second.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsReadOn.exists_diffeo`: two readings of a surface;
* `FurtherProofs.FloerNaturality.IsDiagramPair.exists_diffeo`: the diffeomorphism of the surfaces;
* `FurtherProofs.FloerNaturality.IsDiagramPair.move_eq`: it carries the pairs along.
-/

noncomputable section

open Set Function Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- **Two readings of one surface** differ by a based diffeomorphism. -/
theorem BasedSurface.IsReadOn.exists_diffeo {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {w : S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
    (hd : F.IsReadOn w d) (hd' : F'.IsReadOn w d') :
    ∃ g : Diffeo F F', ∀ x, g (d x) = d' x := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  obtain ⟨o, ho, h⟩ := hd.exists_preserves
  obtain ⟨o', ho', h'⟩ := hd'.exists_preserves
  obtain rfl : o' = o := Manifold.Orientation.ext fun x => (ho' x).trans (ho x).symm
  have h₀ : PreservesOrientationAt o'.toOther F'.surface.orientation d' w :=
    (o'.preserves_toOther_iff (.ofOther F'.surface.orientation) d').2 h' w
  have hp : d.symm.trans d' F.point = F'.point := by
    rw [← hd.map_point, ← hd'.map_point]
    exact congrArg d' (d.symm_apply_apply w)
  obtain ⟨g, hg⟩ := BasedSurface.exists_diffeo (d.symm.trans d') hp
    (PreservesOrientationAt.of_comp_right (f := d)
      ((o'.preserves_toOther_iff (.ofOther F.surface.orientation) d).2 h w)
      (h₀.congr (.of_forall fun x => congrArg d' (d.symm_apply_apply x)))
      ((d.symm.trans d').mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _))
  refine ⟨g, fun x => ?_⟩
  rw [hg]
  exact congrArg d' (d.symm_apply_apply x)

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {P : BodyPair F}
  {P' : BodyPair F'}

namespace IsDiagramPair

/-- **Another diagram on one embedded surface** can be read on the same based surface. -/
theorem exists_reading (h : IsDiagramPair s D d P) (hD : D'.lowerBody = D.lowerBody) :
    ∃ d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, D'.inclusion ∘ d'.symm = D.inclusion ∘ d.symm := by
  obtain ⟨φ, -, hφ⟩ := exists_marking (B := D) (D := D') (by have := h.genus_pos; omega) hD
    (upperBody_eq_of_lowerBody_eq hD)
  refine ⟨φ.symm.trans d, funext fun x => (congrFun hφ (d.symm x))⟩

/-- **A diffeomorphism from one side to another** is one of the based surfaces. -/
theorem exists_diffeo (h : IsDiagramPair s D d P) (h' : IsDiagramPair s D' d' P')
    {δ : BasedDiffeomorphism X X} (hδ : δ.toDiffeomorph '' D.lowerBody = D'.lowerBody)
    (hb : D'.inclusion D'.basepoint = δ (D.inclusion D.basepoint)) :
    ∃ g : Diffeo F F', ∀ x, D'.inclusion (d'.symm (g x)) = δ (D.inclusion (d.symm x)) := by
  obtain ⟨φ, hφ, hι⟩ := exists_marking (B := carriedDiagram δ D) (D := D')
    (by have := h.genus_pos; exact this) hδ.symm (upperBody_eq_of_lowerBody_eq hδ.symm)
  have hι' : ∀ x, D'.inclusion (φ x) = δ (D.inclusion x) := congrFun hι
  have hw : φ D.basepoint = D'.basepoint :=
    D'.isDiagram.complexStructure.isEmbedding.injective ((hι' _).trans hb.symm)
  obtain ⟨g, hg⟩ := h.isReadOn.exists_diffeo ((hw.symm ▸ h'.isReadOn).comp hφ)
  refine ⟨g, fun x => ?_⟩
  have h1 := hg (d.symm x)
  rw [d.apply_symm_apply] at h1
  rw [h1]
  exact (congrArg D'.inclusion (d'.symm_apply_apply _)).trans (hι' _)

/-- **The pair of a side is carried along** by diffeomorphisms. -/
theorem move_eq (h : IsDiagramPair s D d P) (h' : IsDiagramPair s D' d' P')
    (hs : (D.spinGenerators s).Nonempty) (hs' : (D'.spinGenerators s).Nonempty)
    {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s)
    (hl : δ.toDiffeomorph '' D.lowerBody = D'.lowerBody)
    (hb : D'.inclusion D'.basepoint = δ (D.inclusion D.basepoint)) {g : Diffeo F F'}
    (hg : ∀ x, D'.inclusion (d'.symm (g x)) = δ (D.inclusion (d.symm x))) :
    BodyPair.move g P = P' := by
  refine (((h.map g).carried hδ).of_lowerBody_eq ?_ hl.symm hb (funext fun y => ?_)).unique h' hs'
  · exact spinGenerators_pushforwardDiagram D δ.toDiffeomorph δ.preserves hδ ▸ hs
  · have h1 := hg (g.symm y)
    rwa [show g (g.symm y) = y from g.toDiffeomorph.apply_symm_apply y] at h1

end IsDiagramPair

end FurtherProofs.FloerNaturality

end
