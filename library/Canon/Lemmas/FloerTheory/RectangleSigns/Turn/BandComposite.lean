/-
The expression of rectangles of a map read at moved points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Transition
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandChange

/-!
# The expression of rectangles at moved points

At the height `h + δ` the expression of a section is, through the fibre derivative, that of
`dV(1, 0)` times the speed of the band plus the structure at `dV(0, 1)`, for the map `V` of the
section.  So for a map read at the points `θ z`, where `θ` is conformal up to the two speeds with
the complex derivative `c`, the expression is multiplied by the fibre derivative of the change of
charts, the action of `c` and the quotient of the speeds.

## Main definitions

* `FloerTheory.RectangleSigns.IsBandMove`: a differential conformal up to the two speeds.
* `FloerTheory.RectangleSigns.classicalJet`: the jet of a map.

## Main results

* `FloerTheory.RectangleSigns.fibreDeriv_bandExpr`: the expression through the fibre derivative.
* `FloerTheory.RectangleSigns.bandExpr_composite`: the expression at moved points.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The linear map `M` of the plane is the multiplication by `c` between coordinates whose heights
are stretched by `s'` and `s`. -/
def IsBandMove (s' s : ℝ) (c : ℂ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) : Prop :=
  M (1, 0) = (c.re, s⁻¹ * c.im) ∧ M (0, 1) = (s' * -c.im, s' * (s⁻¹ * c.re))

/-- The value and the two derivatives of a map. -/
def classicalJet (ζ : ℝ × ℝ → Fin d → ℂ) (y : ℝ × ℝ) : TR.Jet d :=
  (ζ y, fderiv ℝ ζ y (1, 0), fderiv ℝ ζ y (0, 1))

variable {P : Type} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {h h' : ℝ}
  {J J' : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

/-- **The expression through the fibre derivative.** -/
theorem fibreDeriv_bandExpr (hf : GLUA.IsChartFamily Φ Ψ V W) (c : P) (δ : ℝ)
    {ζ : ℝ × ℝ → Fin d → ℂ} {y : ℝ × ℝ} (hζ : DifferentiableAt ℝ ζ y) (hV : (y, ζ y) ∈ V) :
    GLUB.fibreDeriv Φ (y, ζ y) (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
        (rectangleZero h Φ J) y ((c, δ), classicalJet ζ y)) =
      bandSpeed h δ y.2 • GLUB.flatDeriv (fun z => Φ (z, ζ z)) y (1, 0) +
        GLUB.flatPath (fun _ => J c (rectanglePoint h δ y)) y.1 (Φ (y, ζ y))
          (GLUB.flatDeriv (fun z => Φ (z, ζ z)) y (0, 1)) := by
  have hΦ := (hf.contMDiffOn.contMDiffAt (hf.isOpen_source.mem_nhds hV)).mdifferentiableAt
    (by simp)
  have hi := hf.isInvertible _ hV
  have h0 : GLUB.flatPath (E := Fin d → ℂ) (X := X) (fun _ _ => 0) y.1 (Φ (y, ζ y)) = 0 := rfl
  rw [GLUB.mfderiv_chart_section hΦ hζ, GLUB.mfderiv_chart_section hΦ hζ]
  simp only [bandExpr, TR.jetExpr, classicalJet, rectangleLead, rectangleZero, GLUB.chartA,
    GLUB.chartB, ContinuousLinearMap.comp_apply, map_add, map_smul, hi.self_apply_inverse, h0,
    zero_apply, add_zero, bandSpeed, smul_add, add_smul, one_smul]
  abel

/-- **The expression at moved points.** -/
theorem bandExpr_composite (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {p p' : P} {δ δ' : ℝ} {x : ℝ × ℝ}
    {θ : ℝ × ℝ → ℝ × ℝ} {M : ℝ × ℝ →L[ℝ] ℝ × ℝ} {c : ℂ} {ζ ζ' : ℝ × ℝ → Fin d → ℂ}
    (hθ : HasFDerivAt θ M x) (hs : bandSpeed h δ (θ x).2 ≠ 0)
    (hM : IsBandMove (bandSpeed h' δ' x.2) (bandSpeed h δ (θ x).2) c M)
    (hJ : J' p' (rectanglePoint h' δ' x) = J p (rectanglePoint h δ (θ x)))
    (hsq : ∀ w, GLUB.flatPath (fun _ => J p (rectanglePoint h δ (θ x))) (θ x).1 (Φ (θ x, ζ (θ x)))
        (GLUB.flatPath (fun _ => J p (rectanglePoint h δ (θ x))) (θ x).1 (Φ (θ x, ζ (θ x))) w) =
      -w)
    (hζ : DifferentiableAt ℝ ζ (θ x)) (hζ' : DifferentiableAt ℝ ζ' x)
    (hm : ((x, θ x), ζ (θ x)) ∈ turnDomain Φ V W')
    (he : ζ' =ᶠ[𝓝 x] fun z => turnTransition Φ Ψ' ((z, θ z), ζ (θ z))) :
    bandExpr (deriv (rectangleBandWeight h')) (rectangleLead h' Φ' J') (rectangleZero h' Φ' J') x
        ((p', δ'), classicalJet ζ' x) =
      (bandSpeed h' δ' x.2 / bandSpeed h δ (θ x).2) • turnField Φ Ψ' ((x, θ x), ζ (θ x))
        (conjAction (rectangleLead h Φ J (θ x) ((p, δ), ζ (θ x))) c
          (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (rectangleZero h Φ J)
            (θ x) ((p, δ), classicalJet ζ (θ x)))) := by
  set y := θ x
  set s := bandSpeed h δ y.2
  set s' := bandSpeed h' δ' x.2
  have hV' : (x, ζ' x) ∈ V' := by
    rw [he.eq_of_nhds]
    exact (hf'.right_inv _ hm.2).1
  have hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (y, ζ y) :=
    (hf.contMDiffOn.contMDiffAt (hf.isOpen_source.mem_nhds hm.1)).mdifferentiableAt (by simp)
  have hV₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun z => Φ (z, ζ z)) y :=
    hΦ.comp y (differentiableAt_id.prodMk hζ).mdifferentiableAt
  have hev : (fun z => Φ' (z, ζ' z)) =ᶠ[𝓝 x] (fun z => Φ (z, ζ z)) ∘ θ := by
    have hc : ContinuousAt (fun z => ((z, θ z), ζ (θ z))) x :=
      (continuousAt_id.prodMk hθ.continuousAt).prodMk (hζ.continuousAt.comp hθ.continuousAt)
    filter_upwards [he, hc.preimage_mem_nhds ((contDiffOn_pairChange hf hf').1.mem_nhds hm)]
      with z hz hzm
    rw [hz]
    exact (hf'.right_inv _ hzm.2).2
  have hch : ∀ w, GLUB.flatDeriv (fun z => Φ' (z, ζ' z)) x w =
      GLUB.flatDeriv (fun z => Φ (z, ζ z)) y (M w) := fun w => by
    have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) x
      hV₀ hθ.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hθ.fderiv] at h
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => L w)
      (show GLUB.flatDeriv (fun z => Φ' (z, ζ' z)) x = _ from hev.mfderiv_eq)).trans
        (ContinuousLinearMap.ext_iff.1 h w)
  have hpt : Φ' (x, ζ' x) = Φ (y, ζ y) := hev.eq_of_nhds
  set D := GLUB.flatDeriv (E := Fin d → ℂ) (fun z => Φ (z, ζ z)) y
  have hsplit : ∀ r t : ℝ, D (r, t) = r • D (1, 0) + t • D (0, 1) := fun r t => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  set L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    GLUB.flatPath (fun _ => J p (rectanglePoint h δ y)) y.1 (Φ (y, ζ y)) with hL
  have hL' : GLUB.flatPath (fun _ => J' p' (rectanglePoint h' δ' x)) x.1 (Φ' (x, ζ' x)) = L := by
    rw [hL, hJ, hpt]
    rfl
  have hA : ∀ v, GLUB.fibreDeriv Φ (y, ζ y) (rectangleLead h Φ J y ((p, δ), ζ y) v) =
      L (GLUB.fibreDeriv Φ (y, ζ y) v) := fun v => by
    simp only [rectangleLead, GLUB.chartA, ContinuousLinearMap.comp_apply,
      (hf.isInvertible _ hm.1).self_apply_inverse]
    rfl
  have hK : ∀ v, GLUB.fibreDeriv Φ' (x, ζ' x) (turnField Φ Ψ' ((x, y), ζ y) v) =
      GLUB.fibreDeriv Φ (y, ζ y) v := fun v => by
    rw [he.eq_of_nhds]
    exact (congrArg (fun T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => T v)
      (fibreDeriv_pairChange hf hf' hm)).symm
  refine (hf'.isInvertible _ hV').bijective.1 ?_
  rw [fibreDeriv_bandExpr hf' p' δ' hζ' hV', hL', hch, hch, hM.1, hM.2, map_smul, hK,
    conjAction_apply, map_sub, map_smul, map_smul, hA, fibreDeriv_bandExpr hf p δ hζ hm.1, ← hL,
    hsplit c.re, hsplit (s' * -c.im)]
  simp only [map_add, map_smul, hsq, smul_sub, smul_add, smul_smul, smul_neg]
  clear_value L
  simp only [s, s', D] at hs ⊢
  match_scalars <;> field_simp

end FloerTheory.RectangleSigns

end
