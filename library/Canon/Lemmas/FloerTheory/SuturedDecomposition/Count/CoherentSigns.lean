/-
One system of signs for the coherent orientations of all framed tori.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty

/-!
# One system of signs for all framed tori

The coherent orientations of framed tori can be taken with the transported signs of one system of
signs of the normal forms, whatever the manifold.  Orientations on two manifolds are then compared
through the system.

## Main results

* `FarFloer.Sutured.exists_coherentOrientation_sign_eq`: the orientations of one system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Sutured

/-- For framed tori whose frames extend locally, the transported signs of one system of signs of
the normal forms are coherent for every set of tamed paths. -/
theorem exists_coherentOrientation_sign_eq {d : ℕ} :
    ∃ sgn : (Fin d → ℝ) → (Fin d → ℝ) →
        (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ,
      IsModelSigns sgn ∧ ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
        [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [T2Space Y]
        {Sα Sβ : Set Y} (G : FramedTori (d := d) Sα Sβ), G.ExtendsLocally →
        ∀ {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Y)},
          (∀ J ∈ P, IsTamedPath Sα Sβ J) → ∃ o : CoherentOrientation P Sα Sβ,
            ∀ (x y : ↥(Sα ∩ Sβ)) (φ : WhitneyClass Sα Sβ (x : Y) y)
              (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Y) (r : StripRep d Y) (b : StripBorder d),
              o.sign (x := x) (y := y) φ J r b = orientationSign sgn G (x : Y) y J r b := by
  obtain ⟨sgn, hsys, hins⟩ := exists_isSignSystem_insertion d
  refine ⟨sgn, hsys.isModelSign, fun {Y} _ _ _ _ _ {Sα Sβ} F hF {P} hT => ?_⟩
  exact
  ⟨{  sign := fun x y _ J r b => orientationSign sgn F (x : Y) y J r b
      sign_eq_one_or := fun _ _ _ J _ _ hJ hr hb =>
        orientationSign_eq_one_or (hT J hJ) hF hr hsys.isModelSign hb
      sign_mul_relSign := fun _ _ _ J _ _ _ hJ hr hb hb' =>
        orientationSign_mul_relSign (hT J hJ) hF hr hsys.isModelSign hb hb'
      sign_transport := fun _ _ _ _ _ _ _ _ hJr hJc hc hb hb' hσ =>
        orientationSign_transport hF hsys.isModelSign (fun τ hτ => ⟨hT _ (hJr τ hτ).1, (hJr τ hτ).2⟩)
          hJc hc (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs =>
            gaugeSign_transport (hT _ (hJr 0 (left_mem_Icc.2 zero_le_one)).1).complex hF
              hsys.isModelSign (fun τ hτ => (hJr τ hτ).2) hc h₀ h₁ hf hg hs) hb hb' hσ
      sign_reframe := fun _ _ _ J _ _ _ hJ hr hq hmap hop hb =>
        orientationSign_reframe (hT J hJ) hF hr hq hmap hop hsys.isModelSign hsys.translate hb
      sign_glue := fun _ _ _ _ _ J _ _ _ _ _ hJ hr hr' hst hst' hseam hb hb' =>
        exists_orientationSign_glue (hT J hJ) hF hsys hr hr' hst hst' hseam hb hb'
      sign_sphereSum := fun _ _ _ _ J _ _ _ _ _ _ _ _ hJ hr hr' hsum hQ hb hb' =>
        orientationSign_sphereSum (hT J hJ) hr hr' hsum hF hsys.isModelSign
          (fun a b ha hb => hins a b ha hb _) hQ hb hb' }, fun _ _ _ _ _ _ => rfl⟩

end FarFloer.Sutured
