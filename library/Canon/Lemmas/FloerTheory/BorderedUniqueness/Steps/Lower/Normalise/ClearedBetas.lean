/-
β-circles of the right piece moved off a segment and a path.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.CommonNode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Clearing

/-!
# β-circles clear of a segment and a path

An isotopy off the fixed side and a witness moves the β-circles of the right piece off a segment
of a band, whose later part already misses them, and off a path leaving the segment.  A small
translate of the moved circles crosses the lower circles, so it gives β-circles of a bordered
diagram with the same witness.  The left circles are on the fixed side, so the segment and the
path then miss all upper circles of the glued diagram.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_cleared_betas`: the moved circles.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsCircleWitness disjoint_of_isotopy isSmoothCircleIsotopy_mono)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue (fixedSide IsRightSystem IsRightNode CrossesLower)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The β-circles that a system of the right piece reads on it. -/
def rightBetas {c : Fin H.genus → Circle → GluedSurface L H} (h : IsRightSystem L H c) :
    BetaCurves H 1 where
  beta j := (right L H).symm ∘ c j
  circle_spec := ⟨fun j => ⟨h.isSmoothEmbedding_symm j, disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ hs
      exact (h.mem_target j s).2 (subset_closure (Glue.endDisc_one H ▸ hs)))⟩,
    fun i j hij => disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact disjoint_left.1 (h.disjoint hij) (mem_range_self s)
        ⟨t, (right L H).symm.injOn (h.mem_target j t).1 (h.mem_target i s).1 ht⟩)⟩
  connected := h.connected

/-- **β-circles clear of a segment and a path.** -/
theorem exists_cleared_betas {Q : Set (GluedSurface L H)} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (gluedBased L H).upper)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    {G : ℝ × ℝ → GluedSurface L H} (hG : IsBand G) {ψ : ℝ × ℝ → GluedSurface L H}
    {U : Set (ℝ × ℝ)} {u₀ u₁ u₂ δ : ℝ} (hU : IsOpen U) (hδ : 0 < δ)
    (hsub : Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 ⊆ U) (hinj : InjOn ψ U)
    (hψ : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ p)
    (hu₁ : u₀ + δ ≤ u₁) (hu₂ : u₁ ≤ u₂) (hper : u₂ - (u₀ - δ) < 2 * π)
    (hstart : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ → ψ (x, y) = G (u₀ + x, y))
    (hcore : ∀ x y : ℝ, |x| ≤ δ → 0 < y → y ≤ 1 → ψ (x, y) ∉ range fun u => G (u, 0))
    (hoff : ∀ u ∈ Icc (u₀ - δ) u₁, G (u, 0) ∉ fixedSide L H ∪ Q)
    (hψK : Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q))
    (hfree : ∀ u ∈ Icc u₁ u₂, G (u, 0) ∉ circleSet (gluedBased L H).upper) :
    ∃ (B : BetaCurves H 1) (hB : (AlphaCurves.self H).Crosses B) (δ' : ℝ), 0 < δ' ∧ δ' ≤ δ ∧
      (∀ j, Disjoint (range (B.beta j)) (closure H.endChart.source)) ∧
      IsSmoothCircleIsotopy (fixedSide L H ∪ Q) (fun j => right L H ∘ H.beta j)
        (fun j => right L H ∘ B.beta j) ∧
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
        (gluedBased L (Glue.curvesDiagram (AlphaCurves.self H) B hB)).upper ∧
      Disjoint (circleSet (gluedBased L (Glue.curvesDiagram (AlphaCurves.self H) B hB)).upper)
        ((fun u => G (u, 0)) '' Icc (u₀ - δ') u₂ ∪ pathRect ψ δ' 1) := by
  -- the node of the diagram
  set b : Fin H.genus → Circle → GluedSurface L H := fun j => right L H ∘ H.beta j
  have hup : (gluedBased L H).upper = Glue.upperWith L H b := rfl
  have u : IsRightNode L H Q b :=
    ⟨Glue.isRightSystem_self L H hβ, Glue.crossesLower_self L H, hup ▸ hwit⟩
  have hK : IsClosed (fixedSide L H ∪ Q) := (Glue.isClosed_fixedSide L H).union hQ.isClosed
  have hupc : IsClosed (circleSet (gluedBased L H).upper) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((gluedBased L H).upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  obtain ⟨Φ, δ', hδ', hle, hclear⟩ := exists_ambientIsotopy_clear hK hupc hG hU hδ hsub hinj hψ
    hu₁ hu₂ hper hstart hcore hoff hψK hfree
  -- the set to be cleared
  set T : Set (GluedSurface L H) := (fun u => G (u, 0)) '' Icc (u₀ - δ') u₂ ∪ pathRect ψ δ' 1
  have hsub' : Icc (-δ') δ' ×ˢ Icc (0 : ℝ) 1 ⊆ Icc (-δ) δ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_left (Icc_subset_Icc (neg_le_neg hle) hle)
  have hT : IsClosed T :=
    ((isCompact_Icc.image (hG.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).union
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp =>
        (hψ p (hsub (hsub' hp))).contMDiffAt.continuousAt.continuousWithinAt)).isClosed
  -- pushed and translated
  have hi₁ := Glue.isSmoothCircleIsotopy_of_ambient Φ u.system.isSmoothEmbedding u.system.disjoint
    (disjoint_union_left.2 ⟨u.system.notMem, u.disjoint_witness⟩)
  have hd : Disjoint (fixedSide L H ∪ Q ∪ T) (circleSet fun j => Φ.map 1 ∘ b j) := by
    refine disjoint_union_left.2 ⟨disjoint_of_isotopy hi₁, (hclear.mono_left ?_).symm⟩
    rintro _ hx
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    refine ⟨b j s, mem_iUnion.2 ⟨(upperIndex L H).symm (.inr j), s, ?_⟩, rfl⟩
    show Sum.elim (fun j => left L H ∘ L.beta j) b
      (upperIndex L H ((upperIndex L H).symm (.inr j))) s = b j s
    rw [Equiv.apply_symm_apply]
    rfl
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨c, hemb, hdis, hi₂, hcr, -⟩ := Glue.exists_translate_crossesLower
    (A := AlphaCurves.self H) (BetaCurves.self H) H.transverse
    (fun j => (u.system.isSmoothEmbedding j).diffeomorph_comp (Φ.map 1))
    (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (Φ.map 1).injective (u.system.disjoint hij))
    (hK.union hT) hd
  have hi : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) b c :=
    MOV.isSmoothCircleIsotopy_trans hi₁ (isSmoothCircleIsotopy_mono hi₂ subset_union_left)
  have v : IsRightNode L H Q c := u.move hQ hi hemb hdis hcr
  have hright : (fun j => right L H ∘ (rightBetas v.system).beta j) = c :=
    funext fun j => funext fun s => (right L H).right_inv (v.system.mem_target j s).1
  have hupper : (gluedBased L (Glue.curvesDiagram (AlphaCurves.self H) (rightBetas v.system)
      (v.system.crosses_alpha hcr))).upper = Glue.upperWith L H c :=
    Glue.upper_gluedBased v.system hcr
  refine ⟨rightBetas v.system, v.system.crosses_alpha hcr, δ', hδ', hle,
    fun j => disjoint_left.2 ?_, hright.symm ▸ hi, hupper ▸ v.witness, ?_⟩
  · rintro _ ⟨s, rfl⟩ hs
    exact (v.system.mem_target j s).2 hs
  rw [hupper]
  refine disjoint_right.2 fun x hx => Glue.notMem_upperWith (fun j hj => ?_)
    (disjoint_left.1 (disjoint_of_isotopy hi₂) (Or.inr hx))
  have hfix : x ∈ fixedSide L H := by
    obtain ⟨s, rfl⟩ := hj
    exact Glue.left_mem_fixedSide L H (beta_notMem L j s)
  rcases hx with ⟨w, hw, rfl⟩ | hx
  · rcases le_total w u₁ with hw₁ | hw₁
    · exact hoff w ⟨by linarith [hw.1], hw₁⟩ (Or.inl hfix)
    · refine hfree w ⟨hw₁, hw.2⟩ (mem_iUnion.2 ⟨(upperIndex L H).symm (.inl j), ?_⟩)
      show _ ∈ range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm (.inl j))))
      rwa [Equiv.apply_symm_apply]
  · exact disjoint_left.1 hψK (image_mono hsub' hx) (Or.inl hfix)

end FloerTheory.BorderedUniqueness.Lower

end
