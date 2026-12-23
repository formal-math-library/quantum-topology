/-
The framing circle and its dual circle agree in the manifold with one twist less.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CrossingAnnuli
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.CurveValues
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Joined
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Start

/-!
# The special circles in the manifold with one twist less

Let a turned two-handle triple belong to the binding of an open book with one more twist along the
boundary.  Its framing circle and the dual circle are joined to a parallel and a meridian of the new
binding, in directions that the sign of their crossing determines.  In the manifold of the old
open book the two ends are homotopic, so every cocycle has one value on the two circles.

## Main results

* `FurtherProofs.ContactClass.isPlaced_surfaceMap`: the surface in the manifold of the binding.
* `FurtherProofs.ContactClass.circleValue_toBase_eq`: the two values agree.
-/

open Set Function Topology HeegaardFloer FloerAnalysis VanKampen
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open DualCore

section Placed

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- The two lower sides correspond. -/
theorem image_toBase_lowerBody (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {E : DualTube X X₀ T}
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) :
    E.toBase '' interior D₀.lowerBody = interior D.lowerBody := by
  have h1 : interior D₀.lowerBody = E.toBase ⁻¹' interior D.lowerBody := by
    rw [MOV.interior_fst_eq D.isDiagram.complexStructure.isHeegaardSplitting,
      MOV.interior_fst_eq D₀.isDiagram.complexStructure.isHeegaardSplitting]
    exact Set.ext fun y => not_congr ((toBase_diagram σ hE).2.2 y)
  rw [h1, image_preimage_eq _ E.toBase.surjective]

/-- The common surface is placed in the manifold of the knot. -/
theorem isPlaced_surfaceMap (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (hd : 0 < D₀.genus + 1 - 1) :
    MOV.IsPlaced (M := (reversed X).toClosed) ((triple σ.toTripleData hd).pair 0 2 (by decide)) ∅
      (interior D.lowerBody) (surfaceMap σ) := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle h
  have h1 := (isTurnedTriple_triple σ hd hE).1.placed_base
  rw [image_toBase_lowerBody σ hE] at h1
  exact (funext (toBase_diagram σ hE).1 : E.toBase ∘ D₀.inclusion = surfaceMap σ) ▸ h1

/-- The common surface is off the knot. -/
theorem surfaceMap_mem (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (x : D₀.Surface) :
    surfaceMap σ x ∈ D.upperBody \ range (K 0) := by
  have h1 := range_surfaceMap.subset (mem_range_self (f := surfaceMap σ) x)
  refine ⟨h1.2, fun ⟨t, ht⟩ => ?_⟩
  exact (σ.surfaceEquiv.2.2.1 (T.mem_closedTube_iff_one.2
    ⟨(t, 0), by simp, (T.core 0 t).trans ht⟩)).2 h1.1

end Placed

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {E : DualTube N X (backTurn T)} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle E.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}
  {H : Type*} [Group H] {Φ : ∀ a b : N.carrier, Path a b → H}

/-- The ends of an annulus at a curve of period one. -/
private theorem exists_sign {Y : Type*} [TopologicalSpace Y] {γ : Circle → Y} {l : ℝ → Y}
    {d : unitInterval → Y} (hj : IsJoined γ l d) :
    ∃ (G : C(Circle × unitInterval, Y)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ (∀ u, G (u, 0) = γ u) ∧
      (∀ t, G (1, t) = d t) ∧ ∀ t : ℝ, G (Circle.exp t, 1) = l (ε * t / (2 * π)) := by
  obtain ⟨G, h0, hd, h1 | h1⟩ := hj
  · refine ⟨G, 1, .inl rfl, h0, hd, fun t => ?_⟩
    rw [Int.cast_one, one_mul, ← h1, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · refine ⟨G, -1, .inr rfl, h0, hd, fun t => ?_⟩
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_div, ← h1,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- In a solid torus the turns about the core do not count. -/
private theorem segOn_turn {M : Type*} [TopologicalSpace M] {A : Set M}
    {Φ : ∀ a b : M, Path a b → H} (hΦ : IsCocycleOn A Φ) {τ : ℝ × ℂ → M} (hτ : Continuous τ)
    (hA : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → τ p ∈ A) (ε : ℤ) :
    segOn Φ (fun t : ℝ => τ (-ε * t, (Circle.exp (ε * t) : ℂ))) 0 (2 * π) =
      segOn Φ (fun t : ℝ => τ (-ε * t, (1 : ℂ))) 0 (2 * π) := by
  have hK : Convex ℝ ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    convex_univ.prod (convex_closedBall (0 : ℂ) 1)
  refine hΦ.segOn_comp_eq_of_convex hK hτ.continuousOn
    (fun p hp => hA p (mem_closedBall_zero_iff.1 hp.2))
    (c₁ := fun t : ℝ => (-ε * t, (Circle.exp (ε * t) : ℂ))) (c₂ := fun t : ℝ => (-ε * t, (1 : ℂ)))
    (by fun_prop) (by fun_prop)
    (fun t _ => ⟨trivial, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩)
    (fun t _ => ⟨trivial, mem_closedBall_zero_iff.2 norm_one.le⟩) ?_ ?_
  · simp only [mul_zero, Circle.exp_zero, Circle.coe_one]
  · rw [Circle.exp_eq_one.2 ⟨ε, rfl⟩, Circle.coe_one]

/-- **The special circles have one value** in the manifold with one twist less. -/
theorem circleValue_toBase_eq (hN : ∀ p, ∃ φ, IsSpaceChart N p φ)
    (hTo : T.PreservesOrientation N.orientation) (hs : IsCoreSystem σ b g)
    (hc : crossingSign (b 0) (g 0) 1 1 = -1)
    (hΦ : IsCocycleOn (E.toBase '' D.upperBody) Φ) :
    circleValue Φ (fun u => E.toBase (surfaceMap σ (b 0 u))) =
      circleValue Φ fun u => E.toBase (surfaceMap σ (g 0 u)) := by
  obtain ⟨r, -⟩ := hs.range_snd
  have hd : 0 < D₀.genus + 1 - 1 := (r 0).pos
  have hT : E.tube.closedTube ⊆ D.upperBody \ D.lowerBody := σ.surfaceEquiv.2.2.1
  let i : C(D₀.Surface, ↥(D.upperBody \ range (E.knot 0))) :=
    ⟨fun x => ⟨surfaceMap σ x, surfaceMap_mem σ x⟩, isEmbedding_surfaceMap.continuous.subtype_mk _⟩
  obtain ⟨⟨d, hg, hb⟩, -⟩ := hs.exists_isJoined (hT.trans sdiff_subset) (i := i) fun _ => rfl
  obtain ⟨G, δ, hδ, hG0, hGd, hG1⟩ := exists_sign hg
  obtain ⟨B, ε, hε, hB0, hBd, hB1⟩ := exists_sign hb
  have hp := Real.two_pi_pos
  have hB : ∀ t : ℝ, (B (Circle.exp t, 1) : X.carrier) = E.tube 0 (0, Circle.exp (ε * t)) :=
    fun t => by
      rw [hB1]
      show E.tube 0 (0, Circle.exp (2 * π * (ε * t / (2 * π)))) = _
      rw [mul_div_cancel₀ _ hp.ne']
  have hG : ∀ t : ℝ, (G (Circle.exp t, 1) : X.carrier) = E.tube 0 (δ * t, 1) := fun t => by
    rw [hG1]
    show E.tube 0 (2 * π * (δ * t / (2 * π)), (1 : Circle)) = _
    rw [mul_div_cancel₀ _ hp.ne', Circle.coe_one]
  have hsign := crossingSign_eq_mul hN hTo E D hT (isPlaced_surfaceMap σ hd) (b := b 0) (g := g 0)
    (hs.smooth 0).1.contMDiff (hs.smooth 0).2.contMDiff hs.apply_eq_iff hs.crossing
    (fun u => congrArg Subtype.val (hB0 u)) hB (fun u => congrArg Subtype.val (hG0 u)) hG
  rw [hc] at hsign
  -- in the old manifold the two ends are homotopic in the tube
  have hcont : ∀ A : C(Circle × unitInterval, ↥(D.upperBody \ range (E.knot 0))),
      Continuous fun x => E.toBase (A x) := fun A => continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := E.toBase) (f := fun x => (A x : X.carrier))
      (E.contMDiffAt_toBase _ (A x).2.2).continuousAt (by fun_prop)
  have htube : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → T 0 p ∈ E.toBase '' D.upperBody := fun p hp => by
    obtain ⟨y, hy⟩ := E.toBase.surjective (T 0 p)
    refine ⟨y, (hT ?_).1, hy⟩
    rw [← E.toBase_mem_closedTube_iff, hy, closedTube_backTurn]
    exact T.mem_closedTube_iff_one.2 ⟨p, hp, rfl⟩
  have hends : circleValue Φ (fun u => E.toBase (B (u, 1))) =
      circleValue Φ fun u => E.toBase (G (u, 1)) := by
    have e1 : (fun t : ℝ => E.toBase (B (Circle.exp t, 1))) =
        fun t : ℝ => T 0 (-ε * t, (Circle.exp (ε * t) : ℂ)) := funext fun t => by
      have h1 := toBase_tube_backTurn E 0 ((ε * t : ℝ) * Complex.I)
      rw [hB, Circle.coe_exp, h1]
      congr 2
      simp
    have e2 : (fun t : ℝ => E.toBase (G (Circle.exp t, 1))) = fun t : ℝ => T 0 (δ * t, (1 : ℂ)) :=
      funext fun t => by
      have h1 := toBase_tube_backTurn E (δ * t) 0
      rw [Complex.exp_zero] at h1
      rw [hG, h1]
      simp
    have e3 : δ = -ε := by
      rcases hε with rfl | rfl <;> omega
    show segOn Φ (fun t : ℝ => E.toBase (B (Circle.exp t, 1))) 0 (2 * π) =
      segOn Φ (fun t : ℝ => E.toBase (G (Circle.exp t, 1))) 0 (2 * π)
    rw [e1, e2, segOn_turn hΦ (T.contMDiff 0).continuous htube, e3, Int.cast_neg]
  have eB := circleValue_mul_of_annulus hΦ (hcont B) fun x => mem_image_of_mem _ (B x).2.1
  have eG := circleValue_mul_of_annulus hΦ (hcont G) fun x => mem_image_of_mem _ (G x).2.1
  simp only [hBd, hGd, hB0, hG0] at eB eG
  rw [hends, ← eG] at eB
  exact mul_right_cancel eB

end FurtherProofs.ContactClass

end
