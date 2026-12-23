/-
A superlevel set of a function on a closed three-manifold as a bordism.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopFlow
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube

/-!
# Superlevels of a closed three-manifold

The points where a smooth function on a closed oriented three-manifold is non-negative form a
bordism to the empty surface, if zero is a regular value.  The collar can be chosen so that the
function is its coordinate.

## Main definitions

* `FloerTheory.BorderedSides.IsSuperlevel`: the inclusion of such a bordism.

## Main results

* `FloerTheory.BorderedSides.exists_isSuperlevel`: it exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Canon

noncomputable section

namespace FloerTheory.BorderedSides

variable {M : Canon.ClosedOrientedManifold 3}

/-- The map `j` shows the bordism `W` as the superlevel `0 ≤ g`, the function being the
coordinate of the collar up to the width `ε`. -/
structure IsSuperlevel {L N : BordismB.ClosedOrientedManifold 2} (g : M.carrier → ℝ)
    (W : BordismB L N) (j : W.carrier → M.carrier) (ε : ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  /-- The map is injective. -/
  injective : Injective j
  /-- The image is the superlevel. -/
  range_eq : range j = {x | 0 ≤ g x}
  /-- Off the level the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ w, 0 < g (j w) → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ j w
  /-- Off the level the map keeps the orientation. -/
  preservesOrientation : ∀ w, 0 < g (j w) →
    PreservesOrientation (differential (𝓡∂ 3) (𝓡 3) j w).toLinearMap (W.orientation.toFun w)
      (M.orientation.orient (j w))
  /-- The interior is off the level. -/
  pos_iff : ∀ w, 0 < g (j w) ↔ (𝓡∂ 3).IsInteriorPoint w
  /-- The width is positive. -/
  width_pos : 0 < ε
  /-- On the collar the function is the coordinate. -/
  apply_inCollar : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
    g (j (W.inCollar p)) = p.1.1 0
  /-- The points of small value are on the collar. -/
  exists_inCollar : ∀ w, g (j w) < ε →
    ∃ p, p.1.1 0 = g (j w) ∧ W.inCollar p = w

/-- **A regular superlevel is a bordism.** -/
theorem exists_isSuperlevel {g : M.carrier → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → ¬IsCriticalPoint (𝓡 3) g x) :
    ∃ (L N : BordismB.ClosedOrientedManifold 2) (W : BordismB L N) (_ : IsEmpty N.carrier)
      (j : W.carrier → M.carrier) (ε : ℝ), IsSuperlevel g W j ε := by
  have : IsManifold (𝓡 3) 1 M.carrier := .of_le (n := ∞) (by simp)
  let f : Fin 1 → M.carrier → ℝ := fun _ => g
  have hreg' : Manifold.IsRegularZeroSet (𝓡 3) 2 f := by
    refine ⟨fun _ => hg, fun x _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
    obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra h
      exact hreg x (hx 0) ⟨hg.mdifferentiableAt (by simp),
        ContinuousLinearMap.ext fun v => not_not.1 fun hv => h ⟨v, hv⟩⟩
    refine ⟨(w 0 / D v) • v, fun l => ?_⟩
    rw [Subsingleton.elim l 0]
    show D ((w 0 / D v) • v) = w 0
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  have hK : IsCompact {x | ∀ l, |f l x| ≤ 1} := by
    simp only [ofPred_forall]
    exact (isClosed_iInter fun l => isClosed_le (hg.continuous.abs) continuous_const).isCompact
  obtain ⟨δ, T, hδ, -, -, hT0, hTd, hTi, hTim, hTg⟩ :=
    hreg'.exists_tube one_pos hK fun x _ => BoundarylessManifold.isInteriorPoint
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1
    hreg'.isClosed.isCompact
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Manifold.zeroSet f)
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  let oM : Manifold.Orientation (𝓡 3) M.carrier := Manifold.Orientation.ofOther M.orientation
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod oM w₁ hδ hTd
  let L : BordismB.ClosedOrientedManifold 2 := { carrier := Manifold.zeroSet f, orientation := R }
  let β₀ : ℝ × L.carrier → M.carrier := fun p => T (e p.1, p.2)
  let Φ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < δ → ∀ l, |(Φ p).1 l| < δ := fun p hp l => hp
  have hβ₀d : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β₀ p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (Φ.isLocalDiffeomorph p) (hTd _ (hcube p hp))
  have hgβ₀ : ∀ p : ℝ × L.carrier, |p.1| < δ → g (β₀ p) = p.1 := fun p hp =>
    hTg (Φ p) (hcube p hp) 0
  have hβ₀o : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod R).PreservesAt oM β₀ p := fun p hp =>
    Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube p hp))
      ((hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
        ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id)
      ((hTd _ (hcube p hp)).mdifferentiableAt (by simp)) ((Φ.mdifferentiable (by simp)) p)
  have hβ₀i : InjOn β₀ {p | |p.1| < δ} := fun p hp q hq h =>
    Φ.injective (hTi (hcube p hp) (hcube q hq) h)
  have hcover₀ : ∀ x, |g x| < δ → x ∈ β₀ '' {p | |p.1| < δ} := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := hTim.ge (show x ∈ {x | ∀ l, |f l x| < δ} from fun _ => hx)
    refine ⟨(q.1 0, q.2), hq 0, ?_⟩
    show T (e (q.1 0), q.2) = T q
    exact congrArg T (Prod.ext (funext fun l => by rw [Subsingleton.elim l 0]; rfl) rfl)
  -- over the half space
  let Y := Manifold.OverHalfSpace 3 M.carrier
  let Δ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ Y := Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
  have : IsManifold (𝓡∂ 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space Y := Δ.toHomeomorph.t2Space
  have : IsManifold (𝓡∂ (2 + 1)) ∞ Y := inferInstanceAs (IsManifold (𝓡∂ 3) ∞ Y)
  let oY : Manifold.Orientation (𝓡∂ 3) Y := Manifold.OverHalfSpace.orientation 3 oM
  let β : ℝ × L.carrier → Y := Δ ∘ β₀
  let g' : Y → ℝ := g ∘ Δ.symm
  have hg' : ∀ x, g' (Δ x) = g x := fun x => congrArg g (Δ.symm_apply_apply x)
  have habs : ∀ p : EuclideanHalfSpace 1, p.1 0 < δ → |p.1 0| < δ := fun p hp =>
    (abs_of_nonneg p.2).trans_lt hp
  have hβd : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β p := fun p hp =>
    (hβ₀d p hp).comp (𝓡∂ 3) Y (Δ.isLocalDiffeomorph _)
  obtain ⟨W, j₀, hj₀, hj₀i, hj₀r, hj₀d, hj₀int, ε, hε, hj₀in⟩ :=
    BordismB.exists_incoming_of_bicollar oY L (BordismB.ClosedOrientedManifold.empty 2) β g' hδ
      (hg.continuous.comp Δ.symm.continuous)
      ((isClosed_le continuous_const (hg.continuous.comp Δ.symm.continuous)).isCompact)
      (fun x _ => BoundarylessManifold.isInteriorPoint) hβd
      (fun p hp q hq h => hβ₀i hp hq (Δ.injective h))
      (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
        ((Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
          ((hβ₀d _ (habs p.1 hp)).mdifferentiableAt (by simp))).2 (hβ₀o _ (habs p.1 hp)))
        ((hβd _ (habs p.1 hp)).mdifferentiableAt (by simp)))
      (fun p hp => (hg' _).trans (hgβ₀ p hp))
      (fun x hx => by
        obtain ⟨p, hp, hpx⟩ := hcover₀ (Δ.symm x) hx
        exact ⟨p, hp, (congrArg Δ hpx).trans (Δ.apply_symm_apply x)⟩)
  let j : W.carrier → M.carrier := Δ.symm ∘ j₀
  have hin : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      j (W.inCollar p) = β₀ (p.1.1 0, p.2) := fun p hp =>
    (congrArg Δ.symm (hj₀in p hp)).trans (Δ.symm_apply_apply _)
  have hint : ∀ w, 0 < g (j w) → w ∉ W.inCollar '' {p | p.1.1 0 = 0} := fun w hw ⟨p, hp, hpw⟩ => by
    have hp' : p.1.1 0 = 0 := hp
    rw [← hpw, hin p (hp'.trans_lt hε), hgβ₀ _ (habs p.1 (hp'.trans_lt hδ)), hp'] at hw
    exact lt_irrefl _ hw
  refine ⟨L, _, W, inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier),
    j, min ε δ, Δ.symm.contMDiff.comp hj₀, Δ.symm.injective.comp hj₀i, ?_, fun w hw =>
      (hj₀d w (hint w hw)).1.comp (𝓡 3) M.carrier (Δ.symm.isLocalDiffeomorph _),
    fun w hw => ?_, hj₀int, lt_min hε hδ, fun p hp => ?_, fun w hw => ?_⟩
  · rw [range_comp, hj₀r]
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy,
      fun hx => ⟨Δ x, show 0 ≤ g' (Δ x) by rw [hg']; exact hx, Δ.symm_apply_apply x⟩⟩
  · obtain ⟨hd, ho⟩ := hj₀d w (hint w hw)
    exact (W.orientation.preservesAt_iff_other oM j w).1
      ((Manifold.ModelChange.preserves_equiv_symm _ _ oM (j₀ w)).comp ho
        ((Δ.symm.mdifferentiable (by simp)) _) (hd.mdifferentiableAt (by simp)))
  · rw [hin p (hp.trans_le (min_le_left _ _))]
    exact hgβ₀ _ (habs p.1 (hp.trans_le (min_le_right _ _)))
  · have h0 : 0 ≤ g (j w) := by
      have h : j₀ w ∈ {x | 0 ≤ g' x} := hj₀r ▸ mem_range_self w
      exact h
    obtain ⟨⟨t, y⟩, ht, hty⟩ := hcover₀ (j w)
      (by rw [abs_of_nonneg h0]; exact hw.trans_le (min_le_right _ _))
    have hts : t = g (j w) := by rw [← hty, hgβ₀ (t, y) ht]
    have hco : (Manifold.halfLineMk t).1 0 = t :=
      Manifold.halfLineCoord_mk_of_nonneg (hts ▸ h0)
    refine ⟨(Manifold.halfLineMk t, y), hco.trans hts, ?_⟩
    refine (Δ.symm.injective.comp hj₀i) (?_ : j (W.inCollar (Manifold.halfLineMk t, y)) = j w)
    rw [hin _ (show (Manifold.halfLineMk t).1 0 < ε by
      rw [hco, hts]; exact hw.trans_le (min_le_left _ _)), ← hty, hco]

end FloerTheory.BorderedSides

end
