/-
Oriented boundaries carried by maps which are local diffeomorphisms near them.
-/
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Images of oriented boundaries

Let `N` be the oriented boundary of `W` and let `ψ` be a map from `W` to `W'` which is, at the
points of the boundary, a local diffeomorphism preserving orientation.  If `ψ` embeds the boundary
of `W` onto that of `W'`, then `N` is the oriented boundary of `W'`.  So a change of `W` off the
boundary keeps the oriented boundary.

* `UniversalPairing.isBoundary_comp_of_isLocalDiffeomorphAt`.
-/

open Set Function Filter Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace UniversalPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W W' : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I 1 N] [IsManifold J 1 W]
  [IsManifold J 1 W']
  [FiniteDimensional ℝ E'] {oN : Orientation I N} {oW : Orientation J W}
  {oW' : Orientation J W'} {j : N → W} {ψ : W → W'}

/-- A map which is a local diffeomorphism at the boundary and preserves orientation there carries
an oriented boundary to one, if it is an embedding of it onto the boundary. -/
theorem isBoundary_comp_of_isLocalDiffeomorphAt (h : oN.IsBoundary j oW)
    (hψ : ∀ x, IsLocalDiffeomorphAt J J ∞ ψ (j x)) (ho : ∀ x, oW.PreservesAt oW' ψ (j x))
    (he : IsEmbedding (ψ ∘ j)) (hr : range (ψ ∘ j) = J.boundary W') :
    oN.IsBoundary (ψ ∘ j) oW' := by
  obtain ⟨hjc, hje, hrange, hinj, hd, hor⟩ := h
  have hc : ContMDiff I J 1 (ψ ∘ j) := fun x =>
    ((hψ x).contMDiffAt.of_le (by simp)).comp x (hjc x)
  have hchain : ∀ x w, mfderiv J J (hψ x).localInverse (ψ (j x)) (mfderiv I J (ψ ∘ j) x w) =
      mfderiv I J j x w := fun x w => by
    have heq : (hψ x).localInverse ∘ (ψ ∘ j) =ᶠ[𝓝 x] j :=
      (hjc x).continuousAt.eventually (hψ x).localInverse_eventuallyEq_left
    rw [← heq.mfderiv_eq, mfderiv_comp x (((hψ x).localInverse_contMDiffAt).mdifferentiableAt
      (by simp)) ((hc x).mdifferentiableAt one_ne_zero)]
    rfl
  refine ⟨hc, he, hr, fun x v w hvw => ?_, hd, fun x b c hc0 hci => ?_⟩
  · have h' := congrArg (mfderiv J J (hψ x).localInverse (ψ (j x))) hvw
    rw [hchain, hchain] at h'
    exact hinj x h'
  let Φ : W' → W := ⇑(hψ x).localInverse
  set p := ψ (j x) with hp
  have hΦl : IsLocalDiffeomorphAt J J ∞ Φ p := (hψ x).localInverse_isLocalDiffeomorphAt
  have hpj : Φ p = j x := (hψ x).localInverse_left_inv (hψ x).localInverse_mem_target
  obtain ⟨B, hB, hBo⟩ : oW'.PreservesAt oW Φ p :=
    (ho x).of_comp_right ((Orientation.preservesAt_id oW (j x)).congr_of_eventuallyEq
      (hψ x).localInverse_eventuallyEq_left.symm) (hΦl.mdifferentiableAt (by simp))
      ((hψ x).mdifferentiableAt (by simp))
  have hbij : Bijective (mfderiv J J Φ p) := (funext hB : ⇑B = ⇑(mfderiv J J Φ p)) ▸ B.bijective
  have hpb : J.IsBoundaryPoint (Φ p) := by
    show Φ p ∈ J.boundary W
    rw [hpj, ← hrange]
    exact mem_range_self x
  let d := (c.map B).reindex (finCongr B.finrank_eq)
  have hdc : ∀ i : Fin (finrank ℝ E + 1),
      d (Fin.cast hd i) = mfderiv J J Φ p (c (Fin.cast hd i)) := fun i => by
    rw [← hB]
    simp only [d, Basis.reindex_apply, Basis.map_apply]
    exact congrArg B (congrArg c (Fin.ext rfl))
  have key : b.orientation = oN.toFun x ↔ d.orientation = oW.toFun (Φ p) := by
    have hcast : ∀ (q : W) (hq : j x = q) (d' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J q)),
        IsOutwardPointing J q (d' (Fin.cast hd 0)) →
          (∀ i : Fin (finrank ℝ E), d' (Fin.cast hd i.succ) = mfderiv I J j x (b i)) →
            (b.orientation = oN.toFun x ↔ d'.orientation = oW.toFun q) := by
      rintro q rfl d' h0 hi
      exact hor x b d' h0 hi
    refine hcast (Φ p) hpj.symm d ?_ fun i => ?_
    · erw [hdc]
      exact hc0.map_mfderiv (hΦl.mdifferentiableAt (by simp)) hbij hpb
    · erw [hdc, hci, hchain]
  refine key.trans ?_
  rw [Basis.orientation_reindex, Basis.orientation_map, ← hBo]
  exact (_root_.Orientation.reindex ℝ _ _).injective.eq_iff.trans
    (_root_.Orientation.map _ B).injective.eq_iff

end UniversalPairing
