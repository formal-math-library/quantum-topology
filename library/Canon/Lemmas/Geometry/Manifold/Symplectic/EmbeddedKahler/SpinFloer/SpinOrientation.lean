/-
The coherent orientation that spin structures of two submanifolds give.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.FamilyTransport
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Reframe
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SphereSum
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinGlue
import Canon.Lemmas.Links5.CoherentOrientationExists

/-!
# The orientation from spin structures

The signs of framings in spin frames are a coherent orientation for the complex structure.  So two
submanifolds with spin structures have coherent orientations.

## Main results

* `SpinFloer.exists_spinOrientation`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open SeidelSmith (IsStraightPair)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}

/-- **The spin structures orient the operators.**  The signs of framings read in spin frames are a
coherent orientation for the complex structure. -/
theorem exists_spinOrientation (hd : 2 ≤ d) (hT : IsStraightPair (d := d) T₀ T₁)
    (hI : IsTamedPath T₀ T₁ (complexPath d M)) (c : Caps A₀ A₁)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : Published5.IsCoherentOrientation (Links5.diagonalEnds d) sgn) :
    ∃ o : CoherentOrientation {complexPath d M} T₀ T₁, ∀ ⦃x y : ↥(T₀ ∩ T₁)⦄
      (φ : WhitneyClass T₀ T₁ (x : M) y) (r : StripRep d M) (k : ℤ)
      (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d), r.IsOver φ →
      IsSpinFrame c r x y k G →
      f.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
        (stripForms d) →
      o.sign φ (complexPath d M) r f =
        sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) f) := by
  obtain ⟨hs, -, hsph⟩ := Links5.isSignSystem_of_isCoherentOrientation hsgn
  refine ⟨{
    sign := fun x y _ _ r b => spinSign c sgn x y r b
    sign_eq_one_or := ?_
    sign_mul_relSign := ?_
    sign_transport := ?_
    sign_reframe := ?_
    sign_glue := ?_
    sign_sphereSum := ?_ }, fun x y φ r k G f hr hG hf => spinSign_eq hI hr hs hG hf⟩
  · rintro x y φ _ r b rfl hr hb
    exact spinSign_eq_one_or hI hr hs hd hb
  · rintro x y φ _ r b b' rfl hr hb hb'
    exact spinSign_mul_relSign hI hr hs hd hb hb'
  · intro x y φ K r b b' σ hr _ hc hb hb' hσ
    have hK : ∀ τ ∈ Icc (0 : ℝ) 1, K τ = complexPath d M := fun τ hτ => (hr τ hτ).1
    rw [hK 0 (left_mem_Icc.2 zero_le_one)] at hb
    rw [hK 1 (right_mem_Icc.2 zero_le_one)] at hb'
    exact spinSign_transport hd hT hI hs (fun τ hτ => (hr τ hτ).2) hc hb hb'
      (transportSign_congr (fun τ hτ u _ => by rw [hK τ hτ]) hσ)
  · rintro x y φ _ r q b rfl hr hq hm hop hb
    exact spinSign_reframe hr hq hm hd hT hI hs hop hb
  · rintro x y z φ φ' _ r r' b b' R rfl hr hr' hst hst' hseam hb hb'
    exact exists_spinSign_glue hT hI hs hd hr hr' hst hst' hseam hb hb'
  · rintro x y φ φ' _ r r' b n N p v Q rfl hr hr' hS hQ hb hb'
    exact spinSign_sphereSum hr' hS hI hr hs hsph hd hQ hb hb'

end SpinFloer
