/-
The pairs of handlebodies of the diagrams in a based manifold.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ComplexReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.OfficialBodies

/-!
# The pair of handlebodies of a diagram

A diagram in a based manifold whose surface is read on a based surface has one pair of handlebodies
there. It consists of the loops that die in the two parts of the manifold and of the values of the
Chern class of a `Spin^c` structure, so diagrams on one embedded surface have the same pair.

## Main results

* `FurtherProofs.FloerNaturality.exists_isDiagramPair`: the pair exists;
* `FurtherProofs.FloerNaturality.IsDiagramPair.unique`: it is unique;
* `FurtherProofs.FloerNaturality.IsDiagramPair.map`,
  `FurtherProofs.FloerNaturality.IsDiagramPair.carried`: diffeomorphisms of the surface and of the
  manifold;
* `FurtherProofs.FloerNaturality.IsDiagramPair.of_lowerBody_eq`: other diagrams on the surface.
-/

noncomputable section

open Set Function Canon FloerAnalysis HeegaardFloer Bruschlinsky
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {X : BasedThreeManifold} {s : X.SpinClass}
  {D D' : AnalyticDiagram X.orientation} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {V W : Body F}

/-- The values of a Chern class are determined by the label of one generator. -/
theorem chernLabel_eq_of_hasLabel (hV : V.IsReadBy d D.lower) (hW : W.IsReadBy d D.upper)
    {κ κ' : H1 F} {x : D.Generator}
    (h : HasLabel (pullback (d.toHomeomorph : C(D.Surface, F)) κ) D.lower D.upper D.basepoint x.1)
    (h' : HasLabel (pullback (d.toHomeomorph : C(D.Surface, F)) κ') D.lower D.upper D.basepoint
      x.1) : chernLabel V W κ = chernLabel V W κ' := by
  have hg : 0 < D.genus + 1 - 1 := by
    obtain ⟨a, ha, -⟩ := hV
    exact ha.pos
  let E := AnalyticBridge.pointed D hg
  have key : ∀ L ∈ V.windings ⊓ W.windings, L κ = L κ' := fun L hL => by
    have h1 := HasLabel.eqOn (S := D.Surface) E.isOfType
      (isAttachingFamily_of_isDiagramFamily (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1))
      (isAttachingFamily_of_isDiagramFamily (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1))
      E.crosses x.2 h h' ⟨hV.comp_pullback_mem hL.1, hW.comp_pullback_mem hL.2⟩
    have h2 : ∀ κ, pullback (d.symm.toHomeomorph : C(F, D.Surface))
        (pullback (d.toHomeomorph : C(D.Surface, F)) κ) = κ := fun κ =>
      (pullbackEquiv d.toHomeomorph).symm_apply_apply κ
    simpa only [LinearMap.comp_apply, h2] using h1
  ext ⟨L, k⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (key L h1).symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (key L h1).trans h2⟩⟩

namespace IsDiagramPair

variable {P P' : BodyPair F}

/-- The diagram has circles. -/
theorem genus_pos (h : IsDiagramPair s D d P) : 0 < D.genus := by
  obtain ⟨a, ha, -⟩ := h.lower
  have := ha.pos
  omega

/-- **The pair of a diagram is unique** when the structure has generators. -/
theorem unique (h : IsDiagramPair s D d P) (h' : IsDiagramPair s D d P')
    (hs : (D.spinGenerators s).Nonempty) : P = P' := by
  obtain ⟨κ, hκ, hx⟩ := h.exists_label
  obtain ⟨κ', hκ', hx'⟩ := h'.exists_label
  obtain ⟨x, hxs⟩ := hs
  have hl := h.lower.unique h'.lower
  have hu := h.upper.unique h'.upper
  refine BodyPair.ext hl hu ?_
  rw [hκ, hκ', ← hl, ← hu]
  exact chernLabel_eq_of_hasLabel h.lower h.upper (hx x hxs) (hx' x hxs)

/-- Diffeomorphisms carry the pair of a diagram along. -/
theorem map (h : IsDiagramPair s D d P) (g : Diffeo F F') :
    IsDiagramPair s D (d.trans g.toDiffeomorph) (BodyPair.move g P) where
  isReadOn := h.isReadOn.trans g
  lower := h.lower.map g
  upper := h.upper.map g
  exists_label := by
    obtain ⟨κ, hκ, hx⟩ := h.exists_label
    obtain ⟨κ', rfl⟩ := g.pullback_surjective κ
    refine ⟨κ', (congrArg g.label hκ).trans (g.label_chernLabel _ _ _), fun x hxs => ?_⟩
    have e : pullback ((d.trans g.toDiffeomorph).toHomeomorph : C(D.Surface, F')) κ' =
        pullback (d.toHomeomorph : C(D.Surface, F)) (g.pullback κ') :=
      Bruschlinsky.pullback_comp (d.toHomeomorph : C(D.Surface, F))
        (⟨g, g.toDiffeomorph.continuous⟩ : C(F, F')) κ'
    rw [e]
    exact hx x hxs

/-- The pair of a diagram that is carried along. -/
theorem carried {δ : BasedDiffeomorphism X X} {s' : X.SpinClass} (h : IsDiagramPair s D d P)
    (hs : δ.PushesForward s s') : IsDiagramPair s' (carriedDiagram δ D) d P where
  isReadOn := h.isReadOn
  lower := h.lower
  upper := h.upper
  exists_label := by
    obtain ⟨κ, hκ, hx⟩ := h.exists_label
    exact ⟨κ, hκ, fun x hxs => hx x
      (spinGenerators_pushforwardDiagram D δ.toDiffeomorph δ.preserves hs ▸ hxs)⟩

section Surface

variable {i : C(F, X.carrier)} (hi : ∀ x, i (d x) = D.inclusion x)
include hi

/-- The first handlebody of the pair of a diagram. -/
theorem lower_eq (h : IsDiagramPair s D d P) (hl : ∀ x, i x ∈ D.lowerBody) :
    P.lower = dyingLoops i hl :=
  h.lower.unique (isReadBy_lower h.genus_pos h.isReadOn.map_point hi hl)

/-- The second handlebody of the pair of a diagram. -/
theorem upper_eq (h : IsDiagramPair s D d P) (hu : ∀ x, i x ∈ D.upperBody) :
    P.upper = dyingLoops i hu :=
  h.upper.unique (isReadBy_upper h.genus_pos h.isReadOn.map_point hi hu)

end Surface

end IsDiagramPair

/-- **The pair of a diagram** exists. -/
theorem exists_isDiagramPair (hg : 0 < D.genus) (hd : F.IsReadOn D.basepoint d)
    (hs : (D.spinGenerators s).Nonempty) : ∃ P, IsDiagramPair s D d P := by
  obtain ⟨κ, hκ⟩ := exists_spinLabel hg hs
  have hc := D.isDiagram.complexStructure
  let i : C(F, X.carrier) :=
    ⟨D.inclusion ∘ d.symm, hc.isEmbedding.continuous.comp d.symm.continuous⟩
  have hi : ∀ x, i (d x) = D.inclusion x := fun x => congrArg D.inclusion (d.symm_apply_apply x)
  have hr : ∀ x, i x ∈ D.lowerBody ∩ D.upperBody := fun x => hc.range_eq ▸ mem_range_self _
  have hl := isReadBy_lower hg hd.map_point hi fun x => (hr x).1
  have hu := isReadBy_upper hg hd.map_point hi fun x => (hr x).2
  refine ⟨⟨_, _, chernLabel _ _ (pullback (d.symm.toHomeomorph : C(F, D.Surface)) κ),
    let ⟨a, ha, _⟩ := hl; ⟨_, a, ha⟩, let ⟨a, ha, _⟩ := hu; ⟨_, a, ha⟩, _, rfl⟩, hd, hl, hu, _, rfl,
    fun x hx => ?_⟩
  have e : pullback (d.toHomeomorph : C(D.Surface, F))
      (pullback (d.symm.toHomeomorph : C(F, D.Surface)) κ) = κ :=
    (pullbackEquiv d.toHomeomorph).apply_symm_apply κ
  rw [e]
  exact Bruschlinsky.pullback_id κ ▸ hκ D (.id _) (fun _ => rfl) rfl x hx

/-- **Diagrams on one embedded surface** have one pair. -/
theorem IsDiagramPair.of_lowerBody_eq {P : BodyPair F} (h : IsDiagramPair s D d P)
    (hs : (D.spinGenerators s).Nonempty) (hD : D'.lowerBody = D.lowerBody)
    (hb : D'.inclusion D'.basepoint = D.inclusion D.basepoint)
    {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : D'.inclusion ∘ d'.symm = D.inclusion ∘ d.symm) :
    IsDiagramPair s D' d' P := by
  have hU := upperBody_eq_of_lowerBody_eq hD
  have hc := D.isDiagram.complexStructure
  have hg : 0 < D'.genus := genus_eq_of_lowerBody_eq hD ▸ h.genus_pos
  obtain ⟨φ, hφ, hι⟩ := exists_marking (B := D') (D := D) (by omega) hD.symm hU.symm
  have hinj := hc.isEmbedding.injective
  have hw : φ D'.basepoint = D.basepoint := hinj ((congrFun hι _).trans hb)
  have hdφ : ∀ x, d (φ x) = d' x := fun x => by
    have h1 := congrFun hd (d' x)
    simp only [comp_apply, d'.symm_apply_apply] at h1
    rw [hinj ((congrFun hι x).trans h1), d.apply_symm_apply]
  obtain rfl : φ.trans d = d' := Diffeomorph.ext hdφ
  have hread : F.IsReadOn D'.basepoint (φ.trans d) := (hw ▸ h.isReadOn).comp hφ
  let i : C(F, X.carrier) :=
    ⟨D.inclusion ∘ d.symm, hc.isEmbedding.continuous.comp d.symm.continuous⟩
  have hi : ∀ x, i (d x) = D.inclusion x := fun x => congrArg D.inclusion (d.symm_apply_apply x)
  have hi' : ∀ x, i (φ.trans d x) = D'.inclusion x := fun x => (hi _).trans (congrFun hι x)
  have hr : ∀ x, i x ∈ D.lowerBody ∩ D.upperBody := fun x => hc.range_eq ▸ mem_range_self _
  obtain ⟨κ, hκ, hx⟩ := h.exists_label
  obtain ⟨κ₀, hκ₀⟩ := exists_spinLabel h.genus_pos hs
  refine ⟨hread, ?_, ?_, pullback (d.symm.toHomeomorph : C(F, D.Surface)) κ₀, ?_, fun x hx => ?_⟩
  · rw [h.lower_eq hi fun x => (hr x).1]
    simp only [← hD]
    exact isReadBy_lower hg hread.map_point hi' fun x => hD ▸ (hr x).1
  · rw [h.upper_eq hi fun x => (hr x).2]
    simp only [← hU]
    exact isReadBy_upper hg hread.map_point hi' fun x => hU ▸ (hr x).2
  · obtain ⟨x, hxs⟩ := hs
    rw [hκ]
    refine chernLabel_eq_of_hasLabel h.lower h.upper (hx x hxs) ?_
    have e : pullback (d.toHomeomorph : C(D.Surface, F))
        (pullback (d.symm.toHomeomorph : C(F, D.Surface)) κ₀) = κ₀ :=
      (pullbackEquiv d.toHomeomorph).apply_symm_apply κ₀
    rw [e]
    exact Bruschlinsky.pullback_id κ₀ ▸ hκ₀ D (.id _) (fun _ => rfl) rfl x hxs
  · have e : pullback ((φ.trans d).toHomeomorph : C(D'.Surface, F))
        (pullback (d.symm.toHomeomorph : C(F, D.Surface)) κ₀) =
          pullback (φ.toHomeomorph : C(D'.Surface, D.Surface)) κ₀ := by
      rw [← Bruschlinsky.pullback_comp]
      exact congrArg (pullback · κ₀) (ContinuousMap.ext fun y => d.symm_apply_apply (φ y))
    rw [e]
    exact hκ₀ D' (φ.toHomeomorph : C(D'.Surface, D.Surface)) (fun y => congrFun hι y) hD x hx

end FurtherProofs.FloerNaturality

end
