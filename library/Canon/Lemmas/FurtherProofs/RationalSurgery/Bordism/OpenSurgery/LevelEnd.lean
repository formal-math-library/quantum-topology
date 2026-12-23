/-
A region between a bicollar and a regular level set is a bordism to the level set.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.BicollarRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.RegularLevelTube.Tube

/-!
# Bordisms which end in a regular level set

Let `P₀` be a subset of an oriented manifold `X` whose frontier is the level `0` of a
bicollar of `N`, and let `g` be a function with regular level `0` inside `P₀`, positive near the
bicollar.  If `P₀ ∩ {0 ≤ g}` is compact, it is a bordism from `N` to the level set `g = 0`, and
every map of `X` restricts to bordant maps of the two ends.

## Main results

* `BordismB.exists_isBordantMap_levelSet`: the bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open FurtherProofs.RationalSurgery

/-- **The bordism from a bicollar to a regular level set.** -/
theorem exists_isBordantMap_levelSet {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (m + 1)) X] [SigmaCompactSpace X]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (N : ClosedOrientedManifold m) (β : ℝ × N.carrier → X) (P₀ : Set X) (g : X → ℝ) {δ δ₀ : ℝ}
    (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hP : IsCompact (P₀ ∩ {x | 0 ≤ g x}))
    (hβ : ∀ p : ℝ × N.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hinj : InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : ℝ × N.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod N.orientation).PreservesAt o β p)
    (hβP₀ : ∀ p : ℝ × N.carrier, |p.1| < δ → (β p ∈ P₀ ↔ 0 ≤ p.1))
    (hfr : frontier P₀ ⊆ β '' {p | p.1 = 0})
    (hgβ : ∀ p : ℝ × N.carrier, |p.1| < δ → δ₀ < g (β p))
    (hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ g) (hK : IsCompact {x | |g x| ≤ δ₀})
    (hKint : {x | |g x| ≤ δ₀} ⊆ interior P₀)
    (hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) g x)) :
    ∃ (L : ClosedOrientedManifold m) (ι : C(L.carrier, X)),
      ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ ι ∧ (∀ y, g (ι y) = 0) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (F : C(X, Y)) (f₀ : C(N.carrier, Y)),
        (∀ x, F (β (0, x)) = f₀ x) → IsBordantMap f₀ (F.comp ι) := by
  let f : Fin 1 → X → ℝ := fun _ => g
  have hreg' : Manifold.IsRegularZeroSet (𝓡∂ (m + 1)) m f := by
    refine ⟨fun _ => hg, fun x _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x (hx 0) (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  have hsets : ∀ t : ℝ, {x | ∀ l, |f l x| ≤ t} = {x | |g x| ≤ t} := fun t => by
    ext x
    exact ⟨fun h => h 0, fun h _ => h⟩
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, hηδ₀, hTs, hT0, hTd, hTi, -, hTg⟩ :=
    hreg'.exists_tube hδ₀ (by rw [hsets]; exact hK)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hZc : IsCompact (Manifold.zeroSet f) :=
    hK.of_isClosed_subset hreg'.isClosed fun x hx => by
      show |g x| ≤ δ₀
      rw [show g x = 0 from hx 0, abs_zero]
      exact hδ₀.le
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) (Manifold.zeroSet f)
  have : IsManifold (𝓡∂ (m + 1)) 1 X := IsManifold.of_le (n := ∞) (by simp)
  -- the line as the cube of dimension one, with the orientation of the line
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod (-o) w₁ hη hTd
  let L : ClosedOrientedManifold m := { carrier := Manifold.zeroSet f, orientation := R }
  let β₂ : ℝ × L.carrier → X := fun p => T (e p.1, p.2)
  have he : ∀ (s : ℝ) (l : Fin 1), e s l = s := fun s l => rfl
  let Φ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 m)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < η → ∀ l, |(Φ p).1 l| < η := fun p hp l => hp
  have hβ₂d : ∀ p : ℝ × L.carrier, |p.1| < η →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β₂ p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) X (Φ.isLocalDiffeomorph p) (hTd _ (hcube p hp))
  have hgβ₂ : ∀ p : ℝ × L.carrier, |p.1| < η → g (β₂ p) = p.1 := fun p hp =>
    hTg (Φ p) (hcube p hp) 0
  have hΦo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Φ p := fun p =>
    (hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
      ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
  have hβ₂o : ∀ p : ℝ × L.carrier, |p.1| < η →
      (Manifold.lineOrientation.prod R).PreservesAt (-o) β₂ p := fun p hp =>
    Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube p hp)) (hΦo p)
      ((hTd _ (hcube p hp)).mdifferentiableAt (by simp))
      ((Φ.mdifferentiable (by simp)) p)
  have hβ₂int : ∀ p : ℝ × L.carrier, |p.1| < η → β₂ p ∈ interior P₀ := fun p hp =>
    hKint (show |g (β₂ p)| ≤ δ₀ by rw [hgβ₂ p hp]; exact (hp.trans hηδ₀).le)
  -- the region
  let δ' : ℝ := min δ η
  have hδ' : 0 < δ' := lt_min hδ hη
  have hl₁ : ∀ {t : ℝ}, |t| < δ' → |t| < δ := fun h => h.trans_le (min_le_left _ _)
  have hl₂ : ∀ {t : ℝ}, |t| < δ' → |t| < η := fun h => h.trans_le (min_le_right _ _)
  have habs : ∀ q : EuclideanHalfSpace 1, q.1 0 < δ' → |q.1 0| < δ' := fun q h => by
    rw [abs_of_nonneg q.2]
    exact h
  obtain ⟨W, j, hj, -, -, -, -, ε, hε, hjin, hjout⟩ :=
    BordismB.exists_of_bicollars o N L β β₂ (P₀ ∩ {x | 0 ≤ g x}) hδ' hP
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      (fun p hp => hβ p (hl₁ hp)) (fun p hp => hβ₂d p (hl₂ hp))
      (hinj.mono fun p hp => hl₁ hp)
      (fun p hp q hq h => by
        have h' : Φ p = Φ q := hTi (hcube p (hl₂ hp)) (hcube q (hl₂ hq)) h
        exact Φ.injective h')
      (disjoint_left.2 fun x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ => by
        have h1 := hgβ p (hl₁ hp)
        have h2 := hgβ₂ q (hl₂ hq)
        rw [hpx] at h1
        rw [hqx] at h2
        exact absurd (h1.trans_le (h2.le.trans (le_abs_self _)))
          (not_lt.2 ((hl₂ hq).trans hηδ₀).le))
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        (hβo _ (hl₁ (habs p.1 hp))) ((hβ _ (hl₁ (habs p.1 hp))).mdifferentiableAt (by simp)))
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        (hβ₂o _ (hl₂ (habs p.1 hp))) ((hβ₂d _ (hl₂ (habs p.1 hp))).mdifferentiableAt (by simp)))
      (fun p hp => ⟨fun h => (hβP₀ p (hl₁ hp)).1 h.1, fun h => ⟨(hβP₀ p (hl₁ hp)).2 h,
        (hδ₀.trans (hgβ p (hl₁ hp))).le⟩⟩)
      (fun p hp => ⟨fun h => by simpa [hgβ₂ p (hl₂ hp)] using h.2, fun h =>
        ⟨interior_subset (hβ₂int p (hl₂ hp)), by simpa [hgβ₂ p (hl₂ hp)] using h⟩⟩)
      (fun x hx => by
        rcases frontier_inter_subset _ _ hx with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl (hfr h)
        · have h0 : (0 : ℝ) = g x :=
            frontier_le_subset_eq continuous_const hg.continuous h
          exact Or.inr ⟨(0, ⟨x, fun _ => h0.symm⟩), rfl, hT0 _⟩)
  refine ⟨L, ⟨Subtype.val, continuous_subtype_val⟩, hreg'.contMDiff_val, fun y => y.2 0,
    fun {Y} _ F f₀ hf₀ => ⟨W, F.comp ⟨j, hj.continuous⟩, fun x => ?_, fun y => ?_⟩⟩
  · show F (j (W.inCollar (Manifold.halfLineMk 0, x))) = f₀ x
    rw [hjin _ (by simpa [Manifold.halfLineMk] using hε)]
    simpa [Manifold.halfLineMk] using hf₀ x
  · show F (j (W.outCollar (Manifold.halfLineMk 0, y))) = F y.1
    rw [hjout _ (by simpa [Manifold.halfLineMk] using hε)]
    congr 1
    show T (e _, y) = y.1
    rw [show e ((Manifold.halfLineMk 0).1 0) = 0 from funext fun l => by
      simp [he, Manifold.halfLineMk]]
    exact hT0 y

end FurtherProofs.RationalSurgery.BordismB
