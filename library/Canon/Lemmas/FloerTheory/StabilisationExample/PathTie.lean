/-
No biholomorphism intertwines a complex structure with the opposite one.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.HeegaardFloer.Conjugation.Paths

/-!
# Biholomorphisms keep the complex structure

The map of symmetric products of a biholomorphism of surfaces is biholomorphic, so it does not
intertwine the complex structure with its negative.  So a stretched stabilisation is tied to the
path of its datum.

## Main results

* `FloerTheory.StabilisationExample.not_intertwinesPaths_neg`: the opposite structure is not
  intertwined.
* `FloerTheory.StabilisationExample.not_isStretchedStabilisation_neg`: when the path of a datum is
  the complex structure, no placing gives the opposite one.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.StabilisationExample

/-- No biholomorphism of surfaces intertwines the complex structure of a symmetric product of
positive dimension with the opposite one. -/
theorem not_intertwinesPaths_neg {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {n n' : ℕ} (hn : 0 < n) (e : n' = n) {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) :
    ¬ IntertwinesPaths h (fun _ => complexStructure (SymmetricProductSpace S n))
        (fun _ x => -complexStructure (SymmetricProductSpace S' n') x) := by
  subst e
  rintro ⟨G, hG, hJ⟩
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  let F := Transport.symMap (d := n') σ
  obtain rfl : G = F := funext fun x =>
    Carries.unique (hG x) ((Conjugation.carries_iff_eq h x _).2 rfl)
  let x : SymmetricProductSpace S n' := SymmetricProductSpace.mk fun _ => Classical.arbitrary S
  have hd := Conjugation.hasMFDerivAt_real (F.mdifferentiable (by simp) x)
  let L := F.mfderivToContinuousLinearEquiv (by simp) x
  let v : TangentSpace 𝓘(ℂ, Fin n' → ℂ) x := fun _ : Fin n' => (1 : ℂ)
  have key := hJ 0 (by simp) x v
  rw [hd.mfderiv] at key
  have hI : L (Complex.I • v) = -(Complex.I • L v) := key
  have hI' : (2 * Complex.I) • L v = 0 := by
    rw [mul_smul, two_smul]
    exact eq_neg_iff_add_eq_zero.1 ((L.map_smul Complex.I v).symm.trans hI)
  have hv : L v = 0 :=
    (smul_eq_zero.1 hI').resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have h0 : (1 : ℂ) = 0 :=
    congrFun (L.injective (hv.trans (map_zero L).symm)) (⟨0, hn⟩ : Fin n')
  exact one_ne_zero (α := ℂ) h0

/-- A stretched stabilisation is tied to the path of its datum: where that path is the complex
structure, no placing gives the opposite structure on the new diagram. -/
theorem not_isStretchedStabilisation_neg {X : BasedThreeManifold}
    {D : AnalyticDiagram X.orientation}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
    (K : StabilisationDatum D J) {ε : ℝ}
    (hpath : ∀ δ, K.path δ = fun _ =>
      complexStructure (SymmetricProductSpace (K.ConnectedSum δ) (D.genus + 1)))
    (D' : AnalyticDiagram X.orientation) :
    ¬ IsStretchedStabilisation K ε D'
      (fun _ x => -complexStructure (SymmetricProductSpace D'.Surface (D'.genus + 1 - 1)) x) := by
  rintro ⟨hg, hε, h, h1, h2, hJ, -⟩
  rw [hpath] at hJ
  exact not_intertwinesPaths_neg (Nat.succ_pos _) (by omega) h1 h2 hJ

end FloerTheory.StabilisationExample

end
