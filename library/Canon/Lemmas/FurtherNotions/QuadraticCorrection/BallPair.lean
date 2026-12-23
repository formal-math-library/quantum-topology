/-
Chern numbers of discs in the ball of a 2-handlebody.
-/
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Discs
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SlicePair

/-!
# Discs in the ball and pairs on their rims

Along the radii of the ball of a 2-handlebody two independent fields of `ℝ³`, of which the first is
moved inwards by an almost complex structure, are independent over it.  On a disc in the ball a Chern
cocycle has the value of its primitive by pairs on the rim, if the fields on the rim can be moved
along the radii to fields that extend over a disc.

## Main definitions

* `FurtherNotions.QuadraticCorrection.RadialPoint`: the points of the radii that are no punctures.
* `FurtherNotions.QuadraticCorrection.RadialPair`: the pairs of vectors of space there.
* `FurtherNotions.QuadraticCorrection.radialSection`: the pairs of vectors of the handlebody.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_coneFamily`: cones on families of loops.
* `FurtherNotions.QuadraticCorrection.discValue_eq_of_homotopic`: the value.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Function Module AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery
  FurtherNotions.SpinSurface FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- **Cones on a family of loops.** -/
theorem exists_coneFamily {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : C(Y × Circle, E)) : ∃ D : C(Y × closedBall (0 : ℂ) 1, E),
      (∀ y z, D (y, discRim z) = P (y, z)) ∧ ∀ q, ∃ z, D q = ‖(q.2 : ℂ)‖ • P (q.1, z) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨⟨fun q => ‖(q.2 : ℂ)‖ • P (q.1, PlanarDomain.dir q.2),
    continuous_iff_continuousAt.2 fun q => ?_⟩, fun y z => ?_, fun q => ⟨_, rfl⟩⟩
  · have hn : Continuous fun q : Y × closedBall (0 : ℂ) 1 => ‖(q.2 : ℂ)‖ := by fun_prop
    by_cases hq : (q.2 : ℂ) = 0
    · have h0 : Tendsto (fun q : Y × closedBall (0 : ℂ) 1 => ‖(q.2 : ℂ)‖ * C) (𝓝 q) (𝓝 0) := by
        have h1 := hn.tendsto q
        simp only [hq, norm_zero] at h1
        simpa using h1.mul_const C
      rw [ContinuousAt, hq, norm_zero, zero_smul]
      refine squeeze_zero_norm (fun q => ?_) h0
      rw [norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (norm_nonneg _)
    · refine hn.continuousAt.smul (P.continuous.continuousAt.comp
        (f := fun q : Y × closedBall (0 : ℂ) 1 => (q.1, PlanarDomain.dir (q.2 : ℂ)))
        (continuousAt_fst.prodMk ?_))
      exact ContinuousAt.comp (g := PlanarDomain.dir)
        (f := fun q : Y × closedBall (0 : ℂ) 1 => (q.2 : ℂ))
        (PlanarDomain.contMDiffAt_dir hq).continuousAt (by fun_prop)
  · show ‖(z : ℂ)‖ • P (y, PlanarDomain.dir (z : ℂ)) = _
    have := PlanarDomain.dir_mul_coe one_pos z
    rw [Complex.ofReal_one, one_mul] at this
    rw [this, Circle.norm_coe, one_smul]

variable (R : Type*) [CommRing R] in
/-- Two discs in a contractible piece with the same rim have the same value. -/
theorem discValue_comp_eq {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [ContractibleSpace Z]
    {G : Type*} [AddCommGroup G] [Module R G] {y : singularCochain X G 2}
    (hy : singularCoboundary R X G 2 y = 0) (i : C(Z, X)) {D D' : C(closedBall (0 : ℂ) 1, Z)}
    (h : ∀ z, D (discRim z) = D' (discRim z)) :
    discValue y (i.comp D) = discValue y (i.comp D') := by
  obtain ⟨K, hK⟩ := exists_coboundary_eq R (y := singularCochainMap R G 2 i y)
    (by rw [← singularCochainMap_singularCoboundary, hy, map_zero])
  rw [← discValue_map R y i D, ← discValue_map R y i D', ← hK, discValue_coboundary R,
    discValue_coboundary R, show D.comp discRim = D'.comp discRim from ContinuousMap.ext h]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W} {F : E3 → sphere (0 : E4) 1}

/-- The points of the radii of the ball whose images are no punctures. -/
abbrev RadialPoint (T : Knot.Tube L) (b : E4 → W) (F : E3 → sphere (0 : E4) 1)
    (S : AlmostComplexPair oW) : Type :=
  {p : ℝ × E3 // p.1 • (F p.2 : E4) ∈ smoothBall T ∧ b (p.1 • (F p.2 : E4)) ∉ S.punctures}

/-- Two independent vectors of space at a point of a radius, the first moved inwards. -/
abbrev RadialPair (T : Knot.Tube L) (b : E4 → W) (F : E3 → sphere (0 : E4) 1)
    (S : AlmostComplexPair oW) : Type :=
  {q : RadialPoint T b F S × E3 × E3 //
    0 < upwards (ballFrame T b F q.1) (S.J (b (q.1.1.1 • (F q.1.1.2 : E4)))) q.2.1 ∧
      LinearIndependent ℝ ![q.2.1, q.2.2]}

section

variable (S : AlmostComplexPair oW) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
  (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
  (hFo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F)
include hW hF hFo

/-- The frames at the points of the radii, with two vectors. -/
theorem isTubeReading_radialPair : IsTubeReading oW
    (fun q : RadialPair T b F S => b (q.1.1.1.1 • (F q.1.1.1.2 : E4)))
    fun q => ballFrame T b F q.1.1 :=
  (isTubeReading_ballFrame hW hF hFo).comp
    (g := fun q : RadialPair T b F S => ⟨q.1.1.1, q.1.1.2.1⟩) (by fun_prop)

/-- The pairs of vectors of the handlebody at the points of the radii. -/
def radialSection : C(RadialPair T b F S, S.Pairs) :=
  slicePair S (isTubeReading_radialPair S hW hF hFo) (fun q => q.1.1.2.2)
    ⟨fun q => q.1.2.1, by fun_prop⟩ ⟨fun q => q.1.2.2, by fun_prop⟩

theorem radialSection_mem (q : RadialPair T b F S) :
    radialSection S hW hF hFo q ∈ S.independentPairs :=
  slicePair_mem _ _ q.2.1.ne' q.2.2

variable {S}

/-- **The value on a disc in the ball.**  A Chern cocycle has on it the value of its primitive on
pairs along the rim, if these are joined with pairs that extend over a disc. -/
theorem discValue_eq_of_homotopic {ψ : singularCochain W ℚ 2} {ζ : singularCochain S.Pairs ℚ 1}
    (hψ : singularCoboundary ℚ W ℚ 2 ψ = 0) (h : IsPairPrimitive S ψ ζ)
    {f : C(Circle, RadialPair T b F S)} {G : C(closedBall (0 : ℂ) 1, RadialPair T b F S)}
    (hG : (G.comp discRim).Homotopic f) {D : C(closedBall (0 : ℂ) 1, closedBall (0 : E4) 1)}
    (hD : ∀ z, (D (discRim z) : E4) = (f z).1.1.1.1 • (F (f z).1.1.1.2 : E4)) :
    discValue ψ ((ballMap φ).comp D) = loopValue ζ ((radialSection S hW hF hFo).comp f) := by
  obtain ⟨K⟩ := hG
  have hc : Continuous fun q : RadialPair T b F S => q.1.1.1 := by fun_prop
  let pt : C(RadialPair T b F S, closedBall (0 : E4) 1) :=
    ⟨fun q => ⟨q.1.1.1.1 • (F q.1.1.1.2 : E4), smoothBall_subset T q.1.1.2.1⟩, Continuous.subtype_mk
      ((continuous_fst.comp hc).smul (continuous_subtype_val.comp (hF.continuous.comp
        (continuous_snd.comp hc)))) _⟩
  have hpt : ∀ q, ballMap φ (pt q) = b (q.1.1.1.1 • (F q.1.1.1.2 : E4)) := fun q =>
    (hW.1 (pt q)).symm
  obtain ⟨D', hD', hn⟩ := exists_coneFamily
    (⟨fun p => (pt (K p) : E4), by fun_prop⟩ : C(unitInterval × Circle, E4))
  have hmem : ∀ q, D' q ∈ closedBall (0 : E4) 1 := fun q => by
    obtain ⟨z, hz⟩ := hn q
    rw [hz, mem_closedBall_zero_iff, norm_smul, norm_norm]
    exact mul_le_one₀ (mem_closedBall_zero_iff.1 q.2.2) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (pt (K (q.1, z))).2)
  let D₁ : C(unitInterval × closedBall (0 : ℂ) 1, closedBall (0 : E4) 1) :=
    ⟨fun q => ⟨D' q, hmem q⟩, D'.continuous.subtype_mk _⟩
  have hrim : ∀ r z, D₁ (r, discRim z) = pt (K (r, z)) := fun r z => Subtype.ext (hD' r z)
  have h1 : discValue ψ ((ballMap φ).comp (D₁.comp ⟨fun a => (0, a), by fun_prop⟩)) -
      loopValue ζ ((radialSection S hW hF hFo).comp (G.comp discRim)) =
    discValue ψ ((ballMap φ).comp (D₁.comp ⟨fun a => (1, a), by fun_prop⟩)) -
      loopValue ζ ((radialSection S hW hF hFo).comp f) := by
    have h2 := discValue_sub_loopValue_eq hψ h ((ballMap φ).comp D₁)
      ((radialSection S hW hF hFo).comp K.toContinuousMap)
      (fun p => radialSection_mem S hW hF hFo _) fun r z =>
        (congrArg (ballMap φ) (hrim r z)).trans (hpt _)
    simp only [ContinuousMap.comp_assoc] at h2
    rwa [show K.toContinuousMap.comp (SpinC.annulusRim 0) = G.comp discRim from
        ContinuousMap.ext K.map_zero_left,
      show K.toContinuousMap.comp (SpinC.annulusRim 1) = f from
        ContinuousMap.ext K.map_one_left] at h2
  have : ContractibleSpace (closedBall (0 : E4) 1) :=
    (convex_closedBall (0 : E4) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have h2 : discValue ψ ((ballMap φ).comp (D₁.comp ⟨fun a => (0, a), by fun_prop⟩)) =
      loopValue ζ ((radialSection S hW hF hFo).comp (G.comp discRim)) := by
    rw [discValue_comp_eq ℚ hψ (ballMap φ) (D' := pt.comp G) fun z =>
      (hrim 0 z).trans (congrArg pt (K.map_zero_left z))]
    refine Eq.trans (congrArg (discValue ψ) (ContinuousMap.ext fun a => hpt _))
      (discValue_eq_loopValue h (s := (radialSection S hW hF hFo).comp G) fun a =>
        radialSection_mem S hW hF hFo _)
  rw [discValue_comp_eq ℚ hψ (ballMap φ) (D' := D₁.comp ⟨fun a => (1, a), by fun_prop⟩) fun z =>
    Subtype.ext ((hD z).trans (congrArg Subtype.val ((hrim 1 z).trans
      (congrArg pt (K.map_one_left z)))).symm)]
  rw [h2, sub_self] at h1
  exact sub_eq_zero.1 h1.symm

end

end FurtherNotions.QuadraticCorrection

end
