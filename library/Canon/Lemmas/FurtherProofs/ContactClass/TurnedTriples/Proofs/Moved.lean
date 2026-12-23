/-
Triples of a surgered manifold are carried along by isotopies.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.HeegaardFloer.SpinClassIsotopy
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Basic

/-!
# Moved triples

A diffeomorphism of the surgered manifold that fixes the tube of the dual knot is one of the
manifold of the knot.  So an isotopy that fixes this tube carries a triple placed at a side to one
placed at the moved side, and it keeps the classes of the generators.

## Main results

* `FurtherProofs.ContactClass.IsTurnedTriple.move`.
-/

open Set Function Topology HeegaardFloer FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- A smooth family of injective maps of the surgered manifold that fix the dual tube, seen in the
manifold of the knot. -/
theorem contMDiff_toBase_comp {G : ℝ × X₀.carrier → X₀.carrier}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ G) (hi : ∀ t, Injective fun y => G (t, y))
    (hT : ∀ t, ∀ y ∈ E.tube.closedTube, G (t, y) = y) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun a : ℝ × X.carrier => E.toBase (G (a.1, E.toBase.symm a.2)) := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range (K 0)
  · have h1 : T.closedTube ∈ 𝓝 x := by
      obtain ⟨s, rfl⟩ := hx
      rw [← T.core 0 s, ← mem_interior_iff_mem_nhds, T.interior_closedTube,
        T.apply_mem_openTube_iff]
      simp
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds h1] with a ha
    have h2 : E.toBase.symm a.2 ∈ E.tube.closedTube :=
      (E.toBase_mem_closedTube_iff _).1 (by rwa [E.toBase.apply_symm_apply])
    rw [hT _ _ h2, E.toBase.apply_symm_apply]
  · have h1 : E.toBase.symm x ∉ range (E.knot 0) := by
      rwa [← E.toBase_mem_core_iff, E.toBase.apply_symm_apply]
    have h2 : G (t, E.toBase.symm x) ∉ range (E.knot 0) := fun hc => by
      have h3 : G (t, E.toBase.symm x) ∈ E.tube.closedTube := by
        obtain ⟨s, hs⟩ := hc
        refine interior_subset ?_
        rw [← hs, ← E.tube.core 0 s, E.tube.interior_closedTube, E.tube.apply_mem_openTube_iff]
        simp
      exact h1 (hi t (hT t _ h3) ▸ hc)
    have h3 := DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (E.isLocalDiffeomorphAt_toBase h1)
    exact (E.contMDiffAt_toBase _ h2).comp (t, x) (hG.contMDiffAt.comp (t, x)
      (contMDiffAt_fst.prodMk (h3.comp (t, x) contMDiffAt_snd)))

/-- A diffeomorphism of the surgered manifold that fixes the dual tube, seen in the manifold of the
knot. -/
def baseDiffeo (E : DualTube X X₀ T) (Φ : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier)
    (hΦ : ∀ y ∈ E.tube.closedTube, Φ y = y) : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier where
  toEquiv := E.toBase.symm.trans (Φ.toEquiv.trans E.toBase)
  contMDiff_toFun := (contMDiff_toBase_comp (E := E) (G := fun a => Φ a.2)
    (Φ.contMDiff.comp contMDiff_snd) (fun _ => Φ.injective) fun _ => hΦ).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_toBase_comp (E := E) (G := fun a => Φ.symm a.2)
    (Φ.symm.contMDiff.comp contMDiff_snd) (fun _ => Φ.symm.injective) fun _ y hy =>
      Φ.symm_apply_eq.2 (hΦ y hy).symm).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

/-- **An isotopy off the tube carries a triple along.** -/
theorem IsTurnedTriple.move (h : IsTurnedTriple E D U e)
    {H : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun a : ℝ × X₀.carrier => H a.1 a.2)
    (h0 : ∀ y, H 0 y = y) (hT : ∀ t, ∀ y ∈ E.tube.closedTube, H t y = y) :
    IsTurnedTriple E D (H 1 '' U) (H 1 ∘ e) ∧
      ∀ s, placedGenerators (H 1 '' U) (H 1 ∘ e) s = placedGenerators U e s := by
  have hcl : closure (H 1 '' U) = H 1 '' closure U := ((H 1).toHomeomorph.image_closure U).symm
  have hbase (y : X₀.carrier) : baseDiffeo E (H 1) (hT 1) (E.toBase y) = E.toBase (H 1 y) :=
    congrArg (fun z => E.toBase (H 1 z)) (E.toBase.symm_apply_apply y)
  refine ⟨⟨h.one, h.isAdmissible, ?_, ?_, ?_⟩, fun s => ?_⟩
  · have h1 : H 1 '' E.tube.closedTube = E.tube.closedTube :=
      (image_congr (hT 1)).trans (image_id' _)
    rw [hcl, ← h1]
    exact (disjoint_image_iff (H 1).injective).2 h.disjoint
  · have h1 := h.placed.map (M := (reversed X₀).toClosed) (H 1)
      (MOV.isOrientationPreserving_of_family (M := (reversed X₀).toClosed) hH h0)
    rwa [image_empty] at h1
  · have h1 := h.placed_base.map (M := (reversed X).toClosed) (baseDiffeo E (H 1) (hT 1))
      (MOV.isOrientationPreserving_of_family (M := (reversed X).toClosed)
        (φ := fun t => baseDiffeo E (H t) (hT t))
        (contMDiff_toBase_comp hH (fun t => (H t).injective) hT) fun x =>
          (congrArg E.toBase (h0 _)).trans (E.toBase.apply_symm_apply x))
    rw [image_empty] at h1
    convert h1 using 1
    · rw [image_image, image_image]
      exact image_congr fun y _ => (hbase y).symm
    · exact funext fun x => (hbase (e x)).symm
  · have hs : IsCarriedBy (H 1) s s := isCarriedBy_of_family hH (isCarriedBy_self_of_forall_eq h0 s)
    ext x
    refine exists_congr fun m => exists_congr fun p => and_congr_right fun _ => ?_
    have h1 := isGeneratorSpinClass_image_iff (H 1) (H₁ := closure U) (H₂ := Uᶜ)
      (α := fun i => e ∘ D.curve 0 i) (β := fun i => e ∘ D.curve 1 i) (z := e (D.w m))
      (x := e ∘ p) hs
    rwa [← hcl, show H 1 '' Uᶜ = (H 1 '' U)ᶜ from image_compl_eq (H 1).bijective] at h1

end FurtherProofs.ContactClass

end
