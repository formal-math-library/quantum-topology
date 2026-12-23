/-
The pairing of polar parts with the regular differentials is continuous.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FrameCoordinates
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.Hodge.DiscCoefficient

/-!
# Continuity of the pairing of polar parts with the regular differentials

Over a model family the residues of regular differentials divided by powers of the coordinates at
the marks are continuous.  So is the map from the polar bundle to the dual of the Hodge bundle.

## Main results

* `GromovWitten.IsMarkCoordinates.continuousOn_residueAt`: the residues.
* `GromovWitten.IsMarkCoordinates.continuousOn_polarForm`: the map of bundles.
-/

open Set Filter Topology
open StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n N : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- The coordinate of the disc at a mark gives the points of the disc. -/
theorem discCoord_symm_apply (a : Fin F.paramDim → ℂ) (i : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    (discCoord F hN a i).symm ζ = discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ :=
  (F.corePatch_apply _ _ (symm_mem_core hζ)).trans (discPoint_eq _ hζ).symm

/-- The mark in its disc. -/
theorem norm_familyParam_mark_lt (F : CoverDiscs C) (a : Fin F.paramDim → ℂ) (i : Fin n) :
    ‖(F.familyParam a).2.2 i‖ < 2 :=
  (Param.norm_mark_lt (F.norm_familyParam_lt a) i).trans (by norm_num)

/-- The coordinates at the marks in the discs. -/
theorem frameCoordinate_comp_discCoord (a : Fin F.paramDim → ℂ) (i : Fin n) :
    frameCoordinate F hN z a i ∘ (discCoord F hN a i).symm =ᶠ[𝓝 ((F.familyParam a).2.2 i)]
      fun ζ => frameCoordinate F hN z a i
        (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ) := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
    (norm_familyParam_mark_lt F a i)] with ζ hζ
  exact congrArg _ (discCoord_symm_apply a i hζ.le)

namespace IsMarkCoordinates

variable (hz : IsMarkCoordinates N z) (i : Fin n)

include hz

/-- The coordinates at the marks are coordinates in the discs. -/
theorem analyticAt_discCoord (a : Fin F.paramDim → ℂ) :
    AnalyticAt ℂ (frameCoordinate F hN z a i ∘ (discCoord F hN a i).symm)
      ((F.familyParam a).2.2 i) ∧ frameCoordinate F hN z a i ((F.curveFamily hN a).mark i) = 0 ∧
      deriv (frameCoordinate F hN z a i ∘ (discCoord F hN a i).symm)
        ((F.familyParam a).2.2 i) ≠ 0 := by
  have h := hz.mdifferentiableAt_frameCoordinate (F := F) (hN := hN) a i
  have hw := norm_familyParam_mark_lt F a i
  refine ⟨AnalyticAt.congr (Complex.analyticAt_iff_eventually_differentiableAt.2 ?_)
    (frameCoordinate_comp_discCoord a i).symm, hz.frameCoordinate_mark a i, ?_⟩
  · have hd := fun ζ (h : ‖ζ‖ < 2) =>
      mdifferentiableAt_discPoint (F := F) (i := i) (F.norm_familyParam_lt a) h
    filter_upwards [(hd _ hw).continuousAt.eventually
      (p := fun P => MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (frameCoordinate F hN z a i) P)
      (by rwa [discPoint_mark]), continuous_norm.continuousAt.eventually_lt continuousAt_const hw]
      with ζ h1 h2
    exact mdifferentiableAt_iff_differentiableAt.1 (h1.comp ζ (hd ζ h2))
  · rw [(frameCoordinate_comp_discCoord a i).deriv_eq]
    exact deriv_comp_discPoint_ne_zero _ h.self_of_nhds (hz.curveDeriv_frameCoordinate_ne_zero a i)

/-- The Taylor coefficients in the discs are continuous. -/
theorem continuousOn_discCoord {j : ℕ} (hj : j ≤ N) :
    ContinuousOn (fun a => iteratedDeriv j
      (frameCoordinate F hN z a i ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i))
        (frameDomain F hN) :=
  ((hz.continuousOn_frameCoordinate i hj).mono fun _ ha => ha.1).congr fun a _ =>
    (frameCoordinate_comp_discCoord a i).iteratedDeriv_eq j

/-- **The residues** at the marks of regular differentials with given coordinates, divided by powers
of the coordinates at the marks, are continuous. -/
theorem continuousOn_residueAt (y : Fin g → ℂ) {j : ℕ} (hj : j ≤ N) :
    ContinuousOn (fun a => residueAt (fun e v => (frameCoordinate F hN z a i (e.1.symm v) ^ j)⁻¹ *
      ((hodgeFrame F hN a).symm y : atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ) e v)
        ((F.curveFamily hN a).mark i)) (frameDomain F hN) :=
  continuousOn_residueAt_mark hN (U := frameDomain F hN) (fun _ ha => ha.1)
    (θ := fun a => (hodgeFrame F hN a).symm y) (fun _ _ => Subtype.prop _)
    (continuousOn_coefficient_hodgeFrame i y) (z := fun a => frameCoordinate F hN z a i) j
    (fun a _ => hz.analyticAt_discCoord i a) fun _ hm => hz.continuousOn_discCoord i (hm.trans hj)

omit i

/-- **Continuity of the pairing** of polar parts with the regular differentials, in frames. -/
theorem continuousOn_polarForm {μ k : Fin n → ℕ} (hμ : ∀ i, μ i ≤ N) (m : ℕ) {κ : Type}
    (e : κ ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) :
    ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (κ → ℂ) =>
      ((hodgeBundle g n).dual.power m).frame F hN q.1
        (polarForm hz _ ((((polarBundle g μ k).reindex e).frame F hN q.1).symm q.2)))
      ((((polarBundle g μ k).reindex e).base F hN ∩ ((hodgeBundle g n).dual.power m).base F hN) ×ˢ
        univ) := by
  refine continuousOn_pi.2 fun l => (continuousOn_polarPairing hN (U := frameDomain F hN)
    (fun a ha => ha.1) (θ := fun a => (hodgeFrame F hN a).symm (Pi.basisFun ℂ (Fin g) l))
    (fun a _ => Subtype.prop _) (fun i => continuousOn_coefficient_hodgeFrame i _)
    (z := frameCoordinate F hN z) (d := μ) (fun i a _ => hz.analyticAt_discCoord i a)
    (fun i j hj => hz.continuousOn_discCoord i (hj.trans (hμ i)))
    (T := (Fin F.paramDim → ℂ) × (κ → ℂ)) (p := Prod.fst) continuousOn_fst (fun q hq => hq.1.2.1)
    (Q := fun q i => polarPolynomial (μ i) fun j => q.2 (e.symm ⟨i, .inr j⟩))
    (fun q _ i => (natDegree_polarPolynomial _).le) (fun i j => ?_)
    (u := fun q i => q.2 (e.symm ⟨i, .inl ()⟩)) (by fun_prop)).congr fun q hq => ?_
  · simp only [coeff_polarPolynomial]
    split_ifs <;> fun_prop
  · let x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ) := fun i =>
      (q.2 (e.symm ⟨i, .inl ()⟩), fun j => q.2 (e.symm ⟨i, .inr j⟩))
    have h1 : ((hodgeBundle g n).dual.power m).frame F hN q.1 (polarForm hz _
        ((((polarBundle g μ k).reindex e).frame F hN q.1).symm q.2)) l =
          polarPairing (F.curveFamily hN q.1) (polarParts
            (fun i => ((markFrame F hN i q.1).symm (x i).1, (x i).2)) (z (F.curveFamily hN q.1)))
              ((hodgeFrame F hN q.1).symm (Pi.basisFun ℂ (Fin g) l)) := rfl
    rw [h1, polarParts_frame]
    rfl

end IsMarkCoordinates

end GromovWitten
