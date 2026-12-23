/-
Systems of circles in the right piece of a glued diagram and their bordered diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# Circles on the right piece

The moves of the right piece are made on the glued surface, by systems of circles that keep to
the right piece outside the closure of the chart at its puncture.  Read on the right piece such a
system, when it does not separate and crosses the glued lower circles, is the family of β-circles
of a bordered diagram with the same surface, chart and α-curves, whose glued diagram has the left
β-circles and the system as upper circles.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.fixedSide`: the part of the glued surface that is not moved.
* `FloerTheory.BorderedUniqueness.Glue.IsRightSystem`: the systems.
* `FloerTheory.BorderedUniqueness.Glue.rightDiagram`: the bordered diagram of a system.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.upper_gluedBased`: the glued upper circles.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Metric BoundaryCoordinates Manifold3 HeegaardFloer FloerAnalysis
  BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The part of the glued surface outside the right piece less the closure of the chart at its
puncture. -/
def fixedSide : Set (GluedSurface L H) :=
  (right L H '' (closure H.endChart.source)ᶜ)ᶜ

/-- A point off the closure of the chart is in the piece. -/
theorem mem_source_of_notMem_closure {y : H.Surface} (hy : y ∉ closure H.endChart.source) :
    y ∈ (right L H).source :=
  mem_piece' L H (notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num)))

/-- The fixed side is closed. -/
theorem isClosed_fixedSide : IsClosed (fixedSide L H) :=
  ((right L H).isOpen_image_of_subset_source isClosed_closure.isOpen_compl
    fun _ hy => mem_source_of_notMem_closure L H hy).isClosed_compl

/-- A point off the fixed side is in the right piece, off the closure of the chart. -/
theorem symm_notMem_closure {p : GluedSurface L H} (hp : p ∉ fixedSide L H) :
    p ∈ (right L H).target ∧ (right L H).symm p ∉ closure H.endChart.source := by
  obtain ⟨y, hy, rfl⟩ := not_not.1 hp
  have hys := mem_source_of_notMem_closure L H hy
  exact ⟨(right L H).map_source hys, by rwa [(right L H).left_inv hys]⟩

/-- The left piece outside the chart at its puncture is fixed. -/
theorem left_mem_fixedSide {x : L.Surface} (hx : x ∉ L.endChart.source) :
    left L H x ∈ fixedSide L H := by
  rintro ⟨y, hy, he⟩
  exact left_ne_right L H hx (mem_source_of_notMem_closure L H hy) he.symm

/-- The two pieces are holomorphic in both directions. -/
theorem mdifferentiableOn_right :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (right L H) (right L H).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (right L H).symm (right L H).target :=
  ⟨(ConformalSewing.contMDiffOn_toRight_symm (c := endCoordinates L) (i := 0)
      (d := endCoordinates H) (j := 0)).mdifferentiableOn (by simp),
    (ConformalSewing.contMDiffOn_toRight (c := endCoordinates L) (i := 0)
      (d := endCoordinates H) (j := 0)).mdifferentiableOn (by simp)⟩

/-- Circles of the glued surface cross the glued lower circles transversely. -/
def CrossesLower {ι : Type*} (c : ι → Circle → GluedSurface L H) : Prop :=
  ∀ q j u t, lowerCircle L H q u = c j t →
    (conj (velocity (lowerCircle L H q) u) * velocity (c j) t).im ≠ 0

/-- Systems of circles of the right piece off the fixed side that do not separate it. -/
structure IsRightSystem (c : Fin H.genus → Circle → GluedSurface L H) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c j)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  /-- They are off the fixed side. -/
  notMem : Disjoint (fixedSide L H) (circleSet c)
  /-- They do not separate the punctured piece. -/
  connected : IsConnected ({H.puncture} ∪ ⋃ j, range ((right L H).symm ∘ c j))ᶜ

variable {L H} {c : Fin H.genus → Circle → GluedSurface L H}

/-- The circles of a system are in the piece. -/
theorem IsRightSystem.mem_target (h : IsRightSystem L H c) (j : Fin H.genus) (s : Circle) :
    c j s ∈ (right L H).target ∧ (right L H).symm (c j s) ∉ closure H.endChart.source :=
  symm_notMem_closure L H fun hs => disjoint_left.1 h.notMem hs (mem_iUnion.2 ⟨j, s, rfl⟩)

/-- Read on the piece they are smoothly embedded. -/
theorem IsRightSystem.isSmoothEmbedding_symm (h : IsRightSystem L H c) (j : Fin H.genus) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((right L H).symm ∘ c j) := by
  obtain ⟨-, he⟩ := mdifferentiableOn_right L H
  refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece (right L H).symm
    ConformalSewing.contMDiffOn_toRight (fun s => (h.mem_target j s).1)
    (h.isSmoothEmbedding j).isEmbedding.injective
    ((h.isSmoothEmbedding j).comp_circleExp (by simp)).1 fun s => ?_
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (right L H).symm he
    (mdifferentiableOn_right L H).1 (h.mem_target j s).1
  rw [hm (c j) s rfl ((h.isSmoothEmbedding j).contMDiff s)]
  exact mul_ne_zero ha (DomainFiniteness.velocity_ne_zero (h.isSmoothEmbedding j) s)

/-- An α-curve whose image near a point runs on a glued lower circle crosses what that circle
crosses. -/
theorem IsRightSystem.crosses_symm (h : IsRightSystem L H c) {a : Circle → H.Surface}
    {C : Circle → GluedSurface L H} (hC : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ C)
    {j : Fin H.genus} {s t : Circle} (hst : a s = (right L H).symm (c j t))
    (ha : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a s) (hv : velocity a s ≠ 0)
    (hsub : ∀ᶠ w in 𝓝 s, right L H (a w) ∈ range C)
    (hx : ∀ u, C u = c j t → (conj (velocity C u) * velocity (c j) t).im ≠ 0) :
    (conj (velocity a s) * velocity ((right L H).symm ∘ c j) t).im ≠ 0 := by
  obtain ⟨he, he'⟩ := mdifferentiableOn_right L H
  have hc := h.mem_target j t
  have has : a s ∈ (right L H).source := hst ▸ (right L H).map_target hc.1
  have hra : right L H (a s) = c j t := hst ▸ (right L H).right_inv hc.1
  obtain ⟨u, hu⟩ := hsub.self_of_nhds
  obtain ⟨m, hm, hmul⟩ := exists_mul_velocity_comp (right L H) he he' has
  have hsm := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn
    (right L H).open_source he
  have hb : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (right L H ∘ a) s :=
    (hsm.contMDiffAt ((right L H).open_source.mem_nhds has)).comp s ha
  obtain ⟨r, hr⟩ := exists_real_mul_velocity hC.isEmbedding (hC.contMDiff u)
    (DomainFiniteness.velocity_ne_zero hC u) hb hu.symm hsub
  rw [hmul a s rfl ha] at hr
  have hv' : velocity (c j) t = m * velocity ((right L H).symm ∘ c j) t := by
    rw [← hmul _ t hst.symm ((h.isSmoothEmbedding_symm j).contMDiff t)]
    refine velocity_congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact ((right L H).right_inv (h.mem_target j w).1).symm
  have hr0 : r ≠ 0 := fun h0 => mul_ne_zero hm hv (by rw [hr, h0, Complex.ofReal_zero, zero_mul])
  intro h0
  refine im_conj_mul_ne_zero (a := 1) one_ne_zero hr0 (hx u (hu.trans hra)) ?_
  rw [one_mul, one_mul, ← hr, hv', show conj (m * velocity a s) *
      (m * velocity ((right L H).symm ∘ c j) t) = (Complex.normSq m : ℂ) *
        (conj (velocity a s) * velocity ((right L H).symm ∘ c j) t) by
      rw [map_mul, Complex.normSq_eq_conj_mul_self]; ring,
    Complex.im_ofReal_mul, h0, mul_zero]

/-- A system crossing the glued lower circles crosses the α-curves. -/
theorem IsRightSystem.crosses_alpha (h : IsRightSystem L H c)
    (hx : CrossesLower L H c) :
    (∀ i j u t, H.alpha i u = (right L H).symm (c j t) →
      (conj (velocity (H.alpha i) u) * velocity ((right L H).symm ∘ c j) t).im ≠ 0) ∧
    ∀ i j u t, H.arc i u = (right L H).symm (c j t) →
      (conj (velocity (H.arc i) u) * velocity ((right L H).symm ∘ c j) t).im ≠ 0 := by
  refine ⟨fun i j u t e => ?_, fun i j u t e => ?_⟩
  · refine h.crosses_symm ((lowerCircle_spec L H).1 (.inl (.inr i))) e
      ((H.circle_spec.2.1 i).1.contMDiff u)
      (DomainFiniteness.velocity_ne_zero (H.circle_spec.2.1 i).1 u)
      (Eventually.of_forall fun w => ⟨w, rfl⟩) fun v hv => hx _ j v t hv
  · have hu : H.arc i u ∉ H.endChart.source := fun hs =>
      (h.mem_target j t).2 (e ▸ subset_closure hs)
    have hu1 : u ≠ 1 := fun e1 => hu (by
      rw [e1, (H.arc_spec.1 i).2.1]; exact H.endChart_spec.1)
    set K := H.endChart.symm '' closedBall 0 (1 / 2)
    have hKc : IsClosed K := ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (by
        rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num)))).isClosed
    refine h.crosses_symm ((lowerCircle_spec L H).1 (.inr i)) e
      ((H.arc_spec.1 i).2.2.1 u hu1).1 ((H.arc_spec.1 i).2.2.1 u hu1).2 ?_
      fun v hv => hx _ j v t hv
    filter_upwards [(H.arc_spec.1 i).1.continuous.continuousAt.preimage_mem_nhds
      (hKc.isOpen_compl.mem_nhds (notMem_disc H hu (closedBall_subset_ball (by norm_num))))]
      with w hw
    exact (range_gluedArcCircle L H i).symm ▸ (mem_gluedArc_iff L H i _).2
      (.inr (.inl ⟨_, ⟨mem_range_self w, fun hw' => hw (image_mono ball_subset_closedBall hw')⟩,
        rfl⟩))

/-- The bordered diagram with the same surface, chart and α-curves and the system as
β-circles. -/
def rightDiagram (h : IsRightSystem L H c) (hx : CrossesLower L H c) :
    AnalyticBorderedDiagram W :=
  { H with
    beta := fun j => (right L H).symm ∘ c j
    circle_spec := ⟨fun j => ⟨h.isSmoothEmbedding_symm j, disjoint_left.2 (by
        rintro _ ⟨s, rfl⟩ hs
        exact (h.mem_target j s).2 (subset_closure hs))⟩,
      H.circle_spec.2.1, fun i j hij => disjoint_left.2 (by
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (h.disjoint hij) (mem_range_self s)
          ⟨t, (right L H).symm.injOn (h.mem_target j t).1 (h.mem_target i s).1 ht⟩),
      H.circle_spec.2.2.2⟩
    transverse := h.crosses_alpha hx
    connected := ⟨H.connected.1, h.connected⟩ }

variable (L H) in
/-- The left β-circles and the circles `c` as one family of the glued surface. -/
def upperWith (c : Fin H.genus → Circle → GluedSurface L H) :
    Fin (gluedBased L H).d → Circle → GluedSurface L H :=
  Sum.elim (fun j => left L H ∘ L.beta j) c ∘ upperIndex L H

/-- The upper circles of the glued diagram of a system are the left β-circles and the system. -/
theorem upper_gluedBased (h : IsRightSystem L H c) (hx : CrossesLower L H c) :
    (gluedBased L (rightDiagram h hx)).upper = upperWith L H c := by
  have hr : ∀ j, right L H ∘ ((right L H).symm ∘ c j) = c j := fun j =>
    funext fun s => (right L H).right_inv (h.mem_target j s).1
  show upperCircle L (rightDiagram h hx) ∘ upperIndex L (rightDiagram h hx) = _
  refine funext fun i => ?_
  show Sum.elim (fun j => left L H ∘ L.beta j)
    (fun j => right L H ∘ ((right L H).symm ∘ c j)) (upperIndex L H i) = _
  rw [funext hr]
  rfl

/-- A system that consists of the β-circles of the piece gives the diagram itself. -/
theorem rightDiagram_eq_self (h : IsRightSystem L H c) (hx : CrossesLower L H c)
    (hc : ∀ j, c j = right L H ∘ H.beta j) : rightDiagram h hx = H := by
  have hb : (fun j => (right L H).symm ∘ c j) = H.beta := funext fun j => funext fun s => by
    show (right L H).symm (c j s) = _
    rw [hc]
    exact (right L H).left_inv (mem_piece' L H (notMem_disc H (beta_notMem H j s)
      (ball_subset_ball (by norm_num))))
  obtain ⟨⟩ := H
  simp only [rightDiagram, AnalyticBorderedDiagram.mk.injEq, heq_eq_eq, true_and, and_true]
  exact hb

end FloerTheory.BorderedUniqueness.Glue

end
