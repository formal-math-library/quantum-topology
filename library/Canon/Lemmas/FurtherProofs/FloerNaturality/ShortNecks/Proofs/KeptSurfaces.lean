/-
Marked surfaces that carry the disc of a neck to a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NecksOver

/-!
# Kept surfaces

A marking that is holomorphic on the disc of a neck carries the disc to a coordinate disc of the
marked surface.  The paths from the surface to such a marked surface consist of marked surfaces with
the same property.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.IsKeptBy.exists_isMatched`: the disc of the marked
  surface.
* `FurtherProofs.FloerNaturality.NeckPlace.IsKeptBy.cone`: the path to the marked surface.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Beltrami
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {Z : MarkedSurface D.Surface}

/-- The derivative of the marking has no conjugate linear part on the disc. -/
theorem NeckPlace.isKeptBy_iff :
    N.IsKeptBy Z ↔ ∀ x ∈ (N.coord.coord 0).source,
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x) = 0 := by
  refine forall₂_congr fun x _ => ?_
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x
  constructor
  · intro h
    have h1 : L Complex.I = Complex.I * L 1 :=
      (congrArg L (mul_one Complex.I)).symm.trans (h 1)
    rw [dbarMap, h1, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]
  · intro h u
    show L (Complex.I * u) = Complex.I * L u
    rw [map_eq_dz_add_dbar, map_eq_dz_add_dbar L u, h]
    ring

/-- The path from the surface to a marked surface that keeps the disc keeps the disc. -/
theorem NeckPlace.IsKeptBy.cone (h : N.IsKeptBy Z) (σ : ℝ) : N.IsKeptBy (Z.cone σ) :=
  isKeptBy_iff.2 fun x hx => by
    rw [Z.dbarMap_mfderiv_cone_map σ x, isKeptBy_iff.1 h x hx, zero_div, mul_zero, zero_mul]

/-- **A marking that is holomorphic on the disc** carries it to a coordinate disc. -/
theorem NeckPlace.IsKeptBy.exists_isMatched (h : N.IsKeptBy Z) :
    ∃ N' : NeckPlace (markedDiagram D Z), IsMatched N.coord N'.coord Z.map := by
  let φ := N.coord.coord 0
  let e : OpenPartialHomeomorph D.Surface Z.Carrier :=
    Z.map.toHomeomorph.toOpenPartialHomeomorph.restrOpen φ.source φ.open_source
  have hes : e.source = φ.source := univ_inter _
  obtain ⟨h1, h2⟩ := FloerTheory.StageEdges.contMDiffOn_omega_and_symm (e := e) fun x hx =>
    (mdifferentiableAt_of_dbarMap ((Z.map.contMDiff x).mdifferentiableAt (by simp))
      (isKeptBy_iff.1 h x (hes ▸ hx))).mdifferentiableWithinAt
  let ψ : OpenPartialHomeomorph Z.Carrier ℂ := e.symm ≫ₕ φ
  have hsrc : ∀ x ∈ φ.source, Z.map x ∈ ψ.source ∧ ψ (Z.map x) = φ x := fun x hx => by
    have hxe : x ∈ e.source := hes ▸ hx
    exact ⟨⟨e.map_source hxe, (congrArg (· ∈ φ.source) (e.left_inv hxe)).mpr hx⟩,
      congrArg φ (e.left_inv hxe)⟩
  have hsrc' : ∀ y ∈ ψ.source, ∃ x ∈ φ.source, Z.map x = y := fun y hy =>
    ⟨e.symm y, hy.2, e.right_inv hy.1⟩
  have htar : ψ.target = ball 0 4 := by
    refine Eq.trans (inter_eq_left.2 fun z hz => ?_) N.target
    exact (congrArg (φ.symm z ∈ ·) hes).mpr (φ.map_target hz)
  refine ⟨⟨⟨fun _ => Z.map (N.coord.point 0), fun _ => ψ, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_, Subsingleton.pairwise⟩, htar, ?_⟩, N.target, htar, fun x hx => (hsrc x hx).1,
      fun x hx => (hsrc x hx).2⟩
  · exact Stab.trans_chart_mem_maximalAtlas h2 h1 (N.coord.coord_mem 0)
  · exact (hsrc _ (N.coord.point_mem 0)).1
  · exact (hsrc _ (N.coord.point_mem 0)).2.trans (N.coord.coord_point 0)
  · exact htar ▸ closedBall_subset_ball (by norm_num)
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨x, hx, rfl⟩ := hsrc' y hy
    refine disjoint_left.1 N.disjoint hx ?_
    have hc : ∀ {n : ℕ} {c : Fin n → Circle → D.Surface},
        Z.map x ∈ Manifold3.circleSet (fun i => Z.map ∘ c i) → x ∈ Manifold3.circleSet c :=
      fun hm => by
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨i, t, Z.map.injective ht⟩
    rcases hy' with (hy' | hy') | ⟨m, hm⟩
    exacts [Or.inl (Or.inl (hc hy')), Or.inl (Or.inr (hc hy')), Or.inr ⟨m, Z.map.injective hm⟩]

end FurtherProofs.FloerNaturality

end
