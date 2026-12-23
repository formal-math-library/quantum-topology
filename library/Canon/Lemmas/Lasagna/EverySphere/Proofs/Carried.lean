/-
Values of the readings of a lasagna diagram.
-/
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.EverySphere.Proofs.BallExtension
import Canon.Lemmas.Lasagna.EverySphere.Diagram
import Canon.Lemmas.Lasagna.Transport.MappedLink
import Canon.Lemmas.Lasagna.Transport.SkeinModule

/-!
# Values of readings

In a lasagna algebra for links in `S³` the values of two readings of a diagram correspond to each
other, and so do the values of readings of two diagrams with a diffeomorphism between them.

## Main results

* `Lasagna.BallDiagram.IsReading.isCarriedTo`: diffeomorphic diagrams have diffeomorphic readings.
* `Lasagna.BallDiagram.IsReading.of_evaluate_eq`: the values of these readings.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Homogeneous elements that are equal have equal images under maps of all degrees. -/
theorem of_apply_eq_of_eq {ι : Type*} [DecidableEq ι] {V W F : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, AddCommMonoid (W i)] [∀ i, FunLike (F i) (V i) (W i)]
    [∀ i, AddMonoidHomClass (F i) (V i) (W i)] (f : ∀ i, F i) {i j : ι} {x : V i} {y : V j}
    (h : DirectSum.of V i x = DirectSum.of V j y) :
    DirectSum.of W i (f i x) = DirectSum.of W j (f j y) := by
  simpa only [DirectSum.map_of, AddMonoidHom.coe_coe] using
    congrArg (DirectSum.map fun i => (f i : V i →+ W i)) h

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- Diffeomorphisms with equal composites give isomorphisms with equal composites. -/
theorem transport_transport_eq {K K₁ K₂ K' : SphereLink} {g₁ h₁ g₂ h₂ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {hg₁ hK₁ hh₁ hK₁' hg₂ hK₂ hh₂ hK₂'} (h : ∀ x, h₁ (g₁ x) = h₂ (g₂ x)) (p : ℤ × ℤ)
    (x : A.space K p) :
    A.transport h₁ hh₁ K₁ K' hK₁' p (A.transport g₁ hg₁ K K₁ hK₁ p x) =
      A.transport h₂ hh₂ K₂ K' hK₂' p (A.transport g₂ hg₂ K K₂ hK₂ p x) := by
  have e : g₁.trans h₁ = g₂.trans h₂ := Diffeomorph.ext h
  have hK : K.IsMappedTo (g₁.trans h₁) K' := hK₁.diffeomorph_trans hK₁'
  rw [← A.transport_trans' g₁ h₁ hg₁ hh₁ (hg₁.diffeomorph_trans hh₁) K K₁ K' hK₁ hK₁' hK,
    ← A.transport_trans' g₂ h₂ hg₂ hh₂ (hg₂.diffeomorph_trans hh₂) K K₂ K' hK₂ hK₂' (e ▸ hK)]
  simp only [e]

end Theory

namespace BallDiagram

variable {ι ι' : Type} {B B' : FourBall} {X : ι → LinkInSphere} {X' : ι' → LinkInSphere}
  {Y Y' : LinkInSphere} {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
  {j' : B'.carrier → EuclideanSpace ℝ (Fin 4)}
  {k : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {k' : ∀ i, (X' i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {k₀' : Y'.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink}

/-- **Diffeomorphic diagrams have diffeomorphic readings.** -/
theorem IsReading.isCarriedTo [Finite ι] [Finite ι'] {D : BallDiagram B X Y}
    {D' : BallDiagram B' X' Y'} {D₀ : Diagram L T} {D₀' : Diagram L' T'}
    (h : D.IsReading j k k₀ D₀) (h' : D'.IsReading j' k' k₀' D₀')
    {f : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B'.carrier} {e : ι ≃ ι'}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (X' (e i)).sphere.carrier}
    {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.sphere.carrier}
    (hf : D.IsCarriedTo f e (fun i => g i) g₀ D')
    (hg : ∀ i, (X i).sphere.orientation.Preserves (X' (e i)).sphere.orientation (g i))
    (hX : ∀ i, (X i).link.IsMappedTo (g i) (X' (e i)).link)
    {F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}
    (hF : ∀ x, F (j x) = j' (f x)) :
    Lasagna.IsCarriedTo F e (fun i => (k i).symm.trans ((g i).trans (k' (e i)))) D₀.ball L
      D₀.surface D₀'.ball L' D₀'.surface := by
  have hFj : F ∘ j = j' ∘ f := funext hF
  have ht : tangentMap (𝓡 4) (𝓡 4) F ∘ tangentMap (𝓡∂ 4) (𝓡 4) j =
      tangentMap (𝓡∂ 4) (𝓡 4) j' ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) f := by
    rw [← tangentMap_comp (F.mdifferentiable (by simp)) (h.isUnitBall.contMDiff.mdifferentiable
      (by simp)), ← tangentMap_comp (h'.isUnitBall.contMDiff.mdifferentiable (by simp))
      (f.mdifferentiable (by simp)), hFj]
  obtain ⟨hr, hc, hfr, hn, hi, -⟩ := hf
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← h.surface.1, ← h'.surface.1, ← hc, ← image_comp, hFj, image_comp]
  · rw [← h.surface.2.1, ← h'.surface.2.1, ← hfr, ← image_comp, ← image_comp, Prod.map_comp_map,
      Prod.map_comp_map, ht]
  · rw [← h.surface.2.2, ← h'.surface.2.2, ← hn, ← image_comp, ht, image_comp]
  · rw [← h.removed, ← h'.removed, ← hr, ← image_comp, hFj, image_comp]
  · obtain ⟨x, rfl⟩ := EquivLike.surjective (k i) p
    rw [← (h.inner i).2.2, hF, hi, (h'.inner (e i)).2.2]
    simp
  · exact (h.inner i).1.diffeomorph_symm.diffeomorph_trans
      ((hg i).diffeomorph_trans (h'.inner (e i)).1)
  · exact (h.inner i).2.1.symm.diffeomorph_trans ((hX i).diffeomorph_trans (h'.inner (e i)).2.1)

/-- **Values of readings.**  A lasagna algebra for links in `S³` has corresponding values at
readings of diffeomorphic diagrams, up to the sign of renumbering. -/
theorem IsReading.of_evaluate_eq {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) [Fintype ι]
    [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {D : BallDiagram B X Y}
    {D' : BallDiagram B' X' Y'} {D₀ : Diagram L T} {D₀' : Diagram L' T'}
    (h : D.IsReading j k k₀ D₀) (h' : D'.IsReading j' k' k₀' D₀')
    {f : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B'.carrier} {e : ι ≃ ι'}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (X' (e i)).sphere.carrier}
    {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.sphere.carrier}
    (hf : D.IsCarriedTo f e (fun i => g i) g₀ D') (hfo : B.orientation.Preserves B'.orientation f)
    (hg : ∀ i, (X i).sphere.orientation.Preserves (X' (e i)).sphere.orientation (g i))
    (hX : ∀ i, (X i).link.IsMappedTo (g i) (X' (e i)).link)
    {l : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hl : ∀ i x, l i (k i x) = k' (e i) (g i x))
    {hlo : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (l i)}
    {hlL : ∀ i, (L i).IsMappedTo (l i) (L' (e i))}
    {l₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hl₀ : ∀ x, l₀ (k₀ x) = k₀' (g₀ x)) {hlo₀ hlT}
    {d : ι → ℤ × ℤ} {d' : ι' → ℤ × ℤ} {v : ∀ i, A.space (L i) (d i)}
    {v' : ∀ i, A.space (L' i) (d' i)}
    (hv : ∀ i, DirectSum.of (fun p => A.space (L' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => A.space (L' (e i)) p) (d i)
        (A.transport (l i) (hlo i) (L i) (L' (e i)) (hlL i) (d i) (v i))) :
    DirectSum.of (fun p => A.space T' p) (D₀'.surface.degree N d') (A.evaluate D₀' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => A.space T' p) (D₀.surface.degree N d)
        (A.transport l₀ hlo₀ T T' hlT _ (A.evaluate D₀ d v)) := by
  obtain ⟨F, hF, hFb, hFo⟩ := h.isUnitBall.exists_diffeomorph_comp_eq h'.isUnitBall f hfo
  obtain rfl : l = fun i => (k i).symm.trans ((g i).trans (k' (e i))) :=
    funext fun i => Diffeomorph.ext fun p => by
      obtain ⟨x, rfl⟩ := EquivLike.surjective (k i) p
      simp [hl]
  refine A.evaluate_natural' D₀ D₀' F e _ l₀ (h.isCarriedTo h' hf hg hX hF) hFo hFb (fun p => ?_)
    hlo₀ hlT d d' v v' hv
  obtain ⟨x, rfl⟩ := EquivLike.surjective k₀ p
  rw [← h.outer.2.2, hF, hf.2.2.2.2.2, h'.outer.2.2, hl₀]

end BallDiagram

end Lasagna

end
