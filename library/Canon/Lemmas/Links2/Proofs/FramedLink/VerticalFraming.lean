/-
Vertically framed links and the annuli that thicken them.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Stack
import Canon.Lemmas.Links3.Proofs.Skein.VerticalFraming

/-!
# The vertical framing of the two notions of a framed link

In the proofs a framed link of `F × (0, 1)`, given by closed curves with a vector field, is
vertically framed when the vectors point upwards along the interval.  For a framed link of annuli in
`F × ℝ` the vertical framing is `Export.IsFibreFramedOver`: the annuli leave their central curves
along the factor `ℝ`.  Annuli that thicken a vertically framed link have the vertical framing.

## Main results

* `Published2.Links.FramedLink.ThickensOverLine.exists_isFibreFramedOver`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Vertical framings.**  Let the framed link `K` of annuli thicken a vertically framed link `L`
over the line.  Then `K` has the vertical framing along the curves of `L`. -/
theorem ThickensOverLine.exists_isFibreFramedOver
    {K : _root_.Skein.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
    {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (h : ThickensOverLine K L)
    (hL : L.IsVerticallyFramed) : ∃ b : Fin L.numComponents → ℝ × ℝ → F × ℝ,
      Export.IsFibreFramedOver I Prod.fst K b ∧ ∀ i t, (b i (t, 0)).1 = (L.curve i t).1 := by
  obtain ⟨b, hb, hK, hw⟩ := h
  have hc : ∀ i t, (b i (t, 0)).1 = (L.curve i t).1 := fun i t =>
    congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × ℝ) => p.proj.1) (hw i t)
  refine ⟨b, ⟨contMDiff_fst, hb, hK, fun i t => ?_, fun i t => ?_⟩, hc⟩
  · have hne := hL.curveVelocity_fst_ne_zero i t
    rw [show (fun u => (L.curve i u).1) = fun u => (b i (u, 0)).1 from
      funext fun u => (hc i u).symm] at hne
    have key : ∀ D : ℝ →L[ℝ] E, D 1 ≠ 0 → Function.Injective D := fun D hD =>
      (injective_iff_map_eq_zero D).2 fun x hx => (smul_eq_zero.1
        (by rw [← map_smul, smul_eq_mul, mul_one, hx] : x • D 1 = 0)).resolve_right hD
    exact key _ hne
  · -- the horizontal part of the framing vector
    have h0 : ((tangentMap (I.prod 𝓘(ℝ)) I Prod.fst (tangentMap 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (b i)
        ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩)).2 : E) = 0 := by
      obtain ⟨c, -, hv⟩ := hL i t
      have h3 := mfderiv_comp (I := I.prod 𝓘(ℝ)) (I' := I.prod 𝓘(ℝ)) (I'' := I)
        (g := (Prod.fst : F × ℝ → F)) (f := fromThickening) (L.band i t).proj
        mdifferentiableAt_fst (contMDiff_fromThickening.mdifferentiableAt (by simp))
      rw [show (Prod.fst : F × ℝ → F) ∘ fromThickening = Prod.fst from rfl, mfderiv_fst] at h3
      exact (congrArg (fun q : TangentBundle (I.prod 𝓘(ℝ)) (F × ℝ) =>
        ((tangentMap (I.prod 𝓘(ℝ)) I Prod.fst q).2 : E)) (hw i t)).trans
          ((DFunLike.congr_fun h3 (L.band i t).2).symm.trans (congrArg Prod.fst hv))
    have h1 : HasFDerivAt (fun u : ℝ => ((t, u) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
    have h2 := ((mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ)) (x := b i (t, 0))).hasMFDerivAt.comp
      (0 : ℝ) (((hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        h1.hasMFDerivAt)).mfderiv
    exact ContinuousLinearMap.ext_ring ((DFunLike.congr_fun h2 (1 : ℝ)).trans h0)

end Published2.Links.FramedLink
