/-
Data of instanton homology over the orbifold of a link with an arc.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.IrreducibleSlice
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Slight
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentField
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism

/-!
# Instanton homology of the bundle of a link with an arc

A link in the 3-sphere with an arc determines a bundle over an orbifold, up to isomorphism.  For
each metric and each connection of this bundle there are data of instanton homology.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.exists_isIdentification`
-/

open scoped Manifold Quaternion
open Set SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The bundle of a link with an arc has a metric and a connection such that the orbifold has a
one-form without zeros, and flat connections have no parallel sections. -/
private theorem exists_presents {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
    (hA : IsSingularModel Γ A) :
    ∃ (ζ : SimpleFunction) (T : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F : QuaternionBundle T)
      (w : ConeSphere ζ → PiLp 2 fun _ : Fin 3 => ℝ), F.Presents Γ ∧
        (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧ (∀ x, w x ≠ 0) ∧
          ∀ a, F.IsConnection a → (∀ i m x, F.curvature a i m x = 0) → ∀ f, F.IsSmooth f →
            (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0 := by
  obtain ⟨G, hG⟩ := GaugeAnalysis.exists_isOrbifoldMetric Γ
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  have : CompactSpace (Cover (𝓡 3) (ConeSphere ζ)) := inferInstanceAs (CompactSpace (DoubleCover ζ))
  obtain ⟨w, hw, hw1, -⟩ := exists_isSmooth_inner_readField_ge (j := .refl (ConeSphere ζ)) hζ
    (fun x => ⟨_, isLift_refl x⟩) h J
  let _ := borel (ConeSphere ζ)
  have : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  refine ⟨ζ, T, F, w, h.presents hζ hA, hw, fun x hx => ?_,
    fun a ha _ f hf hr hp => h.eq_zero_of_covForm hG hA ha hf hr hp⟩
  simpa [hx] using hw1 x

/-- **Data of instanton homology** exist for each metric and each connection of the bundle of a link
with an arc. -/
theorem FloerSlice.exists_isIdentification {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    [T2Space X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T} {X' : Type}
    [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}
    {F' : QuaternionBundle T'} {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hF' : F'.Presents Γ)
    {j : OpenPartialHomeomorph X X'} (hs : j.source = univ) (ht : j.target = univ)
    (hj : T.IsPositive T' j) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F.toMetricBundle.IsCovered F'.toMetricBundle j U) :
    ∃ (K : FloerSlice) (q : K.Space ≃ₜ X),
      K.bundle.toMetricBundle.IsIdentification F.toMetricBundle q.toOpenPartialHomeomorph := by
  obtain ⟨-, -, -, A, -, -, -, -, -, hA, -⟩ := id hF'
  obtain ⟨ζ, T₀, F₀, w, hF₀, hw, hw0, h0⟩ := exists_presents hA
  obtain ⟨i, V, his, hit, hi, hV, hi'⟩ := hF'.exists_isCovered hF₀
  -- the bundle is carried to the sphere
  set g := j.trans i
  have hgs : g.source = univ := by simp [g, hs, his]
  have hgt : g.target = univ := by simp [g, ht, hit]
  have hmul (x : X) (p q : ℍ[ℝ]) : ((U x).trans (V (j x))) (p * q) =
      ((U x).trans (V (j x))) p * ((U x).trans (V (j x))) q := by simp [hU, hV]
  obtain ⟨T₁, F₁, h₁⟩ := QuaternionBundle.exists_isIdentification_univ hgs hgt
    (hj.trans hi) hmul (hF.trans hi')
  -- the two bundles over the sphere
  have hp := h₁.symm.toIsIdentification.isPositive.trans (hj.trans hi)
  obtain ⟨B, b, h₂, -⟩ := QuaternionBundle.exists_isBundleMap hp (fun x => hmul (g.symm x))
    (h₁.symm.isCovered.trans (hF.trans hi'))
  have hps : (g.symm.trans g).source = univ := by simp [hgs, hgt]
  have hpt : (g.symm.trans g).target = univ := by simp [hgs, hgt]
  have hw1 (y : ConeSphere ζ) :
      WithLp.toLp 2 (Matrix.mulVec (B y) (w ((g.symm.trans g) y))) ≠ 0 := fun h =>
    hw0 _ (WithLp.ofLp_injective 2 (Matrix.eq_zero_of_mulVec_eq_zero
      (h₂.det_pos hp (hps.ge (mem_univ y))).ne' (congrArg WithLp.ofLp h)))
  obtain ⟨K, q, hq⟩ := exists_isIdentification_of_irreducible
    IsInvolutive.isLocallyDouble F₁ DoubleCover.isSlight_compl_regular
    (h₂.isSmooth_mulVec hps hw) hw1 fun a ha h1 f hf hr h2 =>
      (h₂.symm hp).eq_zero_of_covForm hpt hps h0 ha h1 hf hr h2
  have hg : (g.toHomeomorphOfSourceEqUnivTargetEqUniv hgs hgt).toOpenPartialHomeomorph = g :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) hgs.symm
  refine ⟨K, q.trans (g.toHomeomorphOfSourceEqUnivTargetEqUniv hgs hgt).symm, ?_⟩
  rw [Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_toOpenPartialHomeomorph, hg]
  exact hq.trans h₁.symm

end FurtherProofs.Orbifold
