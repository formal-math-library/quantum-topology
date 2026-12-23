/-
Bounds for the parts in the fibre of the discs in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckDistance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDiscs

/-!
# The parts in the fibre

The total space of the discs with poles is the product of the target, some planes and a pair of
planes.  Off a compact part of the fibre let the structures there be multiplication by `i` in the
direction of the fibre, whatever they are over this part.  Then the coordinates of the part of a
disc in the fibre are holomorphic where they are large.  So they are bounded, and if the disc has
one pole, they are bounded off this pole.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.norm_fst_le`: the bound for discs without pole.
* `SymplecticKhovanov.HasPoleCoordinates.isPoleMap_fst`: the discs with one pole.
* `SymplecticKhovanov.IsPoleTarget.exists_fibre_le`: the common bounds for all structures.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {F F' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F'] {Φ : X → F}
  {ℓ : F →L[ℂ] ℂ} {U : Set X} {f : X → ℂ} {Ψ : X → F'}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)} {x y : (X × (Fin N → ℂ)) × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} {C : Set X} {R : ℝ}

/-- The edges of a disc lie over the parts of the two submanifolds. -/
theorem fst_mem_of_norm_eq (hT : ∀ p ∈ Tα ∪ Tβ, p.1.1 ∈ C) (hu : IsDiscBetween Tα Tβ A x y u)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) : (u z).1.1 ∈ C := by
  rcases le_total 0 (z : ℂ).re with h | h
  · exact hT _ (.inl (hu.isWhitneyDisk.2.2.1 z hz h))
  · exact hT _ (.inr (hu.isWhitneyDisk.2.2.2 z hz h))

namespace HasPoleCoordinates

variable (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ)

include h

/-- The derivative of the coordinates of the part in the target sees only the part of a vector
there, and it is complex linear. -/
theorem derivAt_fst_smul {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p.1.1 ∈ U → f p.1.1 ≠ 0)
    {v w : Fin (d + N + (1 + 1)) → ℂ}
    (hvw : ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm w).1).1 =
      Complex.I • ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1) :
    derivAt (fun p : (X × (Fin N → ℂ)) × PlanePair => Φ p.1.1) p w =
      Complex.I • derivAt (fun p : (X × (Fin N → ℂ)) × PlanePair => Φ p.1.1) p v := by
  have h1 := h.outer.mdifferentiableAt hp
  have h2 (v : Fin (d + N + (1 + 1)) → ℂ) :
      derivAt (fun p : (X × (Fin N → ℂ)) × PlanePair => Φ p.1.1) p v =
        derivAt Φ p.1.1 ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1 := by
    obtain ⟨⟨v, w⟩, rfl⟩ := (joinEquiv (d + N) (1 + 1)).surjective v
    obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d N).surjective v
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (derivAt_comp_fst (f := fun q : X × (Fin N → ℂ) => Φ q.1) _ w
      (h1.comp p.1 (hasMFDerivAt_joinFst p.1).mdifferentiableAt)).trans (derivAt_comp_fst v t h1)
  rw [h2, h2, hvw]
  exact h.outer_smul _ hp _

variable (hCU : ∀ x ∈ C, (x ∈ U → f x ≠ 0) ∧ ‖Φ x‖ ≤ R)
  (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, A s p (A s p v) = -v)
  (hAC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, p.1.1 ∉ C →
    ∀ v : Fin (d + N + (1 + 1)) → ℂ,
      ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm (A s p v)).1).1 =
        Complex.I • ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1)
  (hT : ∀ p ∈ Tα ∪ Tβ, p.1.1 ∈ C) (hu : IsDiscBetween Tα Tβ A x y u)

include hCU hA hAC hu

/-- They are holomorphic along a disc where they are large. -/
theorem differentiableAt_fst {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (hzU : (stripForm u (Complex.equivRealProdCLM z)).1.1 ∈ U →
      f (stripForm u (Complex.equivRealProdCLM z)).1.1 ≠ 0)
    (hzR : R < ‖planeForm (fun p => Φ p.1.1) (stripForm u) z‖) :
    DifferentiableAt ℂ (planeForm (fun p => Φ p.1.1) (stripForm u)) z :=
  differentiableAt_planeForm_of_derivAt (mdifferentiableAt_stripForm hu.isHolomorphicDisk hz)
    (((h.outer.mdifferentiableAt hzU).comp _ (hasMFDerivAt_joinFst _).mdifferentiableAt).comp _
      (hasMFDerivAt_joinFst _).mdifferentiableAt)
    (StripDisc.mfderiv_stripForm_equation hA hu.isHolomorphicDisk
      (p := Complex.equivRealProdCLM z) hz)
    fun v => h.derivAt_fst_smul hzU (hAC _ (Ioo_subset_Icc_self hz) _ (fun h =>
      hzR.not_ge (hCU _ h).2) v)

include hT

/-- **The part in the target of a disc with one pole** has a simple pole there. -/
theorem isPoleMap_fst {a r : ℂ}
    (hr : HasResidue {p | p.1.1 ∈ U} (fun p => f p.1.1) (stripForm u) a r) :
    IsPoleMap R a ((fun p => Φ p.1.1) ∘ diskExtension u) := by
  have h1 : Continuous fun p : (X × (Fin N → ℂ)) × PlanePair => p.1.1 :=
    continuous_fst.comp continuous_fst
  refine isPoleMap_of_hasResidue (h.outer.isOpen.preimage h1)
    (h.outer.contMDiffOn.continuousOn.comp h1.continuousOn fun _ hp => hp) (fun p hp h0 => ?_) hr
    (fun z hz => hCU _ (fst_mem_of_norm_eq hT hu hz)) fun z hz hza hzR =>
      h.differentiableAt_fst hCU hA hAC hu hz (fun hzU h0 =>
        hza ((hr.eq_zero_iff z (Ioo_subset_Icc_self hz)).1 ⟨hzU, h0⟩)) hzR
  obtain ⟨C', hC'⟩ := h.exists_norm_mul_le _ hp h0
  exact ⟨C', (h1.tendsto p).eventually hC'⟩

/-- **The part in the target of a disc without pole** is bounded. -/
theorem norm_fst_le (hf : ∀ z, (u z).1.1 ∈ U → f (u z).1.1 ≠ 0) (z : closedBall (0 : ℂ) 1) :
    ‖Φ (u z).1.1‖ ≤ R := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have h1 {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : diskExtension u w = u ⟨w, hw⟩ :=
    StripDisc.diskExtension_apply hw
  have h2 := FurtherTheory.SymplecticKhovanov.norm_le_of_holomorphic_outside isBounded_ball
    isOpen_ball (g := (fun p => Φ p.1.1) ∘ diskExtension u) (R := R) (fun w hw => ?_)
    (fun w hw => ?_) (fun w hw hwR => differentiableAt_comp_diskExtension hw fun hz hzw =>
      h.differentiableAt_fst hCU hA hAC hu hz ?_ (by rwa [hzw])) z (hcl.ge z.2)
  · rwa [comp_apply, h1 z.2] at h2
  · rw [hcl] at hw ⊢
    refine ContinuousAt.comp_continuousWithinAt (g := fun p => Φ p.1.1) ?_
      (StripDisc.continuousOn_diskExtension (u := u) w hw)
    have h3 := h.outer.contMDiffOn.continuousOn.continuousAt
      (h.outer.isOpen.mem_nhds (hf ⟨w, hw⟩))
    rw [← h1 hw] at h3
    exact ContinuousAt.comp (f := fun p : (X × (Fin N → ℂ)) × PlanePair => p.1.1) h3
      (continuous_fst.comp continuous_fst).continuousAt
  · rw [frontier_ball 0 one_ne_zero] at hw
    rw [comp_apply, h1 (sphere_subset_closedBall hw)]
    exact (hCU _ (fst_mem_of_norm_eq hT hu (mem_sphere_zero_iff_norm.1 hw))).2
  · rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
      stripMap_stripInv (mem_ball_zero_iff.1 hw), h1 (ball_subset_closedBall hw)]
    exact hf _

end HasPoleCoordinates

/-- **The parts in the fibre** of the discs have a common bound for all structures.  If there is a
pole near a point of the edges, it holds farther away from this point, and on the neck there in
terms of the distance from the pole. -/
theorem IsPoleTarget.exists_fibre_le {n : ℕ} {M P X : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P]
    [ChartedSpace (Fin (2 * n) → ℂ) P] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X]
    [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n}
    {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ))
    {C : Set M} (hC : IsCompact C) {Q : Set ℝ} (hQ : IsCompact Q) (hQs : Q ⊆ Ioo 0 1) :
    ∃ R : ℝ, ∀ {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
        ((X × (Fin N → ℂ)) × PlanePair)}, (∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, A s p (A s p v) = -v) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, p.1.1 ∉ j '' C →
        ∀ v : Fin (2 * n + N + (1 + 1)) → ℂ,
          ((joinEquiv (2 * n) N).symm ((joinEquiv (2 * n + N) (1 + 1)).symm (A s p v)).1).1 =
            Complex.I • ((joinEquiv (2 * n) N).symm
              ((joinEquiv (2 * n + N) (1 + 1)).symm v).1).1) →
      ∀ {L V : Set (M × (Fin N → ℂ))}, (∀ p ∈ L ∪ V, p.1 ∈ C) → ∀ {x y u},
        IsDiscBetween (restingSet (Prod.map j id '' L))
          (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u →
        ((∀ z, (u z).1.1 ∈ range j) → ∀ z ∈ HeegaardFloer.strip, ∀ m,
          j m = (stripForm u z).1.1 → ‖ι m‖ ≤ R) ∧
        ∀ {a r}, HasResidue {p | p.1.1 ∈ range i}
            (fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) (stripForm u) a r →
          (∀ {b : Bool}, ∀ z ∈ HeegaardFloer.strip, 2 * ‖edgeCoordinate b a‖ ≤
            ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ → ∀ m, j m = (stripForm u z).1.1 →
              ‖ι m‖ ≤ R) ∧
          ∀ {b ρ q}, 0 < ρ → q.1 ∈ Q → ρ * Real.exp (-(Real.pi * q.2)) < 1 →
            Complex.equivRealProdCLM a = neckPoint b ρ q → ∀ {z m}, z.1 ∈ Icc (0 : ℝ) 1 →
              ρ * Real.exp (-(Real.pi * z.2)) ≤ 1 → j m = (stripForm u (neckPoint b ρ z)).1.1 →
                min 1 (dist z q) * ‖ι m‖ ≤ R := by
  have hX := h.hasPoleCoordinates hn hι hκ hY hZ
  have hU := h.setOf_ne_zero hn hY hZ
  have hιj (m : M) : extend j ι 0 (j m) = ι m :=
    h.isChartExtension.isOpenEmbedding.injective.extend_apply ι 0 m
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hι.1.isEmbedding.continuous.continuousOn
  obtain ⟨c, hc, hneck⟩ := exists_norm_neckPoint_le (F := Slice n) hQ hQs
  have hCU : ∀ x ∈ j '' C, (x ∈ range i → extend i (fun z => poleFunction n (κ z)) 0 x ≠ 0) ∧
      ‖extend j ι 0 x‖ ≤ R := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hU.superset (mem_range_self m), (hιj m).symm ▸ hR m hm⟩
  refine ⟨max (5 * R) (c * R), fun {A} hA hAC {L V} hLV {x y u} hu => ?_⟩
  have hT : ∀ p ∈ restingSet (Prod.map j id '' L) ∪ movingSet (fun _ => id) (Prod.map j id '' V),
      p.1.1 ∈ j '' C := by
    rintro p (⟨⟨q, hq, hqp⟩, -⟩ | ⟨-, -, _, ⟨q, hq, rfl⟩, hqp⟩)
    · exact ⟨q.1, hLV q (.inl hq), congrArg Prod.fst hqp⟩
    · exact ⟨q.1, hLV q (.inr hq), congrArg Prod.fst hqp⟩
  refine ⟨fun hj z hz m hm => ?_, fun {a r} hr => ⟨fun {b} z hz hza m hm => ?_,
    fun {b ρ q} hρ hq hq1 ha {z m} hz hz1 hm => ?_⟩⟩
  · have h1 := hX.norm_fst_le hCU hA hAC hT hu (fun w => hU.superset (hj w))
      (StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩))
    rw [show u (StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩)) = stripForm u z from
      StripPath.stripArc_eq_stripForm u z.2 ⟨z.1, hz.1⟩, ← hm, hιj] at h1
    exact (h1.trans (by linarith [(norm_nonneg _).trans h1])).trans (le_max_left _ _)
  · have h1 : Complex.equivRealProdCLM.symm z = z.1 + z.2 * Complex.I :=
      Complex.equivRealProdCLM_symm_apply z
    have h2 := (hX.isPoleMap_fst hCU hA hAC hT hu hr).norm_le_of_two_mul_le
      (w := Complex.equivRealProdCLM.symm z) hz.1 (by
        rw [h1]
        cases b
        exacts [.inl hza, .inr hza])
    rw [comp_apply, ← StripDisc.stripForm_eq, ← hm, hιj] at h2
    exact h2.trans (le_max_left _ _)
  · have h1 := hneck (hX.isPoleMap_fst hCU hA hAC hT hu hr) hρ hq hq1 ha hz hz1
      (Complex.equivRealProdCLM.apply_symm_apply (neckPoint b ρ z))
    rw [comp_apply, ← StripDisc.stripForm_eq, ← hm, hιj] at h1
    exact h1.trans (le_max_right _ _)

end SymplecticKhovanov
