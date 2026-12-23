import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.RegularLevelTube.Tube
import Canon.Manifold.Morse

/-!
# The bicollar of a regular level

A level without critical points of a smooth function on a bordism, between values taken only in
the interior, is a closed oriented manifold with a bicollar on which the function is the level
plus the first coordinate.

## Main results

* `FurtherProofs.DInvariant.BordismB.exists_bicollar_of_regular`
-/

open scoped Manifold ContDiff Topology

open Set Function Filter Module

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The bicollar of a regular level.**  A level without critical points of a smooth function,
strictly between values taken only in the interior, is a closed oriented manifold with a
bicollar on which the function is the level plus the first coordinate. -/
theorem exists_bicollar_of_regular (W : BordismB M N) {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {a b c : ℝ}
    (hint₀ : ∀ x, f x ∈ Ioo a b → (𝓡∂ (m + 1)).IsInteriorPoint x) (hac : a < c) (hcb : c < b)
    (hreg : ∀ x, f x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (β : ℝ × L.carrier → W.carrier),
      0 < δ ∧ a + δ < c ∧ c + δ < b ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p) ∧
      InjOn β {p | |p.1| < δ} ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation β p) ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1) ∧
      ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ} := by
  let g : Fin 1 → W.carrier → ℝ := fun _ x => f x - c
  have hgs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => f x - c :=
    hf.sub contMDiff_const
  have hz : ∀ x, x ∈ Manifold.zeroSet g → f x = c := fun x hx => sub_eq_zero.1 (hx 0)
  obtain ⟨δ₀, hδ₀, ha', hb'⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ a + δ₀ < c ∧ c + δ₀ < b :=
    ⟨min ((c - a) / 2) ((b - c) / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left ((c - a) / 2) ((b - c) / 2)],
      by linarith [min_le_right ((c - a) / 2) ((b - c) / 2)]⟩
  have hint : ∀ x, (∀ l, |g l x| ≤ δ₀) → (𝓡∂ (m + 1)).IsInteriorPoint x := fun x hx => by
    have h1 := abs_le.1 (hx 0)
    exact hint₀ x ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hsurj : ∀ x, f x = c → ∀ r : ℝ, ∃ v : TangentSpace (𝓡∂ (m + 1)) x,
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun x => f x - c) x v = r := by
    intro x hx r
    have hd := (hf x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have h2 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun x => f x - c) x =
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x := by
      refine ((hd.hasMFDerivAt.sub (hasMFDerivAt_const c x)).congr_mfderiv ?_).mfderiv
      exact sub_zero _
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x
    have hD : D ≠ 0 := fun h0 => hreg x hx ⟨hd, h0⟩
    obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := not_forall.1 fun hall => hD (ContinuousLinearMap.ext hall)
    refine ⟨(r / D u) • u, ?_⟩
    rw [h2]
    show D ((r / D u) • u) = r
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hu]
  have hreg' : Manifold.IsRegularZeroSet (𝓡∂ (m + 1)) m g := by
    refine ⟨fun _ => hgs, fun x hx => hint x fun l => by rw [hx l, abs_zero]; exact hδ₀.le,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hsurj x (hz x hx) (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  have hK : IsCompact {x | ∀ l, |g l x| ≤ δ₀} := by
    refine IsClosed.isCompact ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le hgs.continuous.abs continuous_const
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, hηδ₀, -, -, hTd, hTi, hTim, hTg⟩ := hreg'.exists_tube hδ₀ hK hint
  have : CompactSpace (Manifold.zeroSet g) :=
    isCompact_iff_compactSpace.1 hreg'.isClosed.isCompact
  have : LocallyConnectedSpace (Manifold.zeroSet g) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) (Manifold.zeroSet g)
  have : IsManifold (𝓡∂ (m + 1)) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  -- the line as the cube of dimension one, with the orientation of the line
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod W.orientation w₁ hη hTd
  let L : ClosedOrientedManifold m := { carrier := Manifold.zeroSet g, orientation := R }
  let Φ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 m)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < η → ∀ l, |(Φ p).1 l| < η := fun p hp l => hp
  have hΦo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Φ p := fun p =>
    (hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
      ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
  refine ⟨L, η, fun p => T (Φ p), hη, by linarith, by linarith, fun p hp => ?_,
    fun p hp q hq hpq => Φ.injective (hTi (hcube p hp) (hcube q hq) hpq), fun p hp => ?_,
    fun p hp => ?_, fun x hx => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (Φ.isLocalDiffeomorph p)
      (hTd _ (hcube p hp))
  · exact Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube p hp)) (hΦo p)
      ((hTd _ (hcube p hp)).mdifferentiableAt (by simp))
      ((Φ.mdifferentiable (by simp)) p)
  · have h1 : f (T (Φ p)) - c = p.1 := hTg (Φ p) (hcube p hp) 0
    linarith
  · have h1 : x ∈ {x | ∀ l, |g l x| < η} := fun _ => hx
    rw [← hTim] at h1
    obtain ⟨q, hq, hqx⟩ := h1
    exact ⟨Φ.symm q, hq 0, (congrArg T (Φ.apply_symm_apply q)).trans hqx⟩

end FurtherProofs.DInvariant.BordismB

end
