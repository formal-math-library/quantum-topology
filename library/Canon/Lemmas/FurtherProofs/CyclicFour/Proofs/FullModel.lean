/-
Models of whole Whitney discs in a spin open set.
-/
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.BoundingModel
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.FullModel

/-!
# Models of immersed Whitney discs

A Whitney model in a spin open set whose circles are contractible off the two sheets extends to a
local diffeomorphism near a whole disc, as over a simply connected set.

## Main results

* `FurtherProofs.CyclicFour.exists_fullModel`: the model near the whole disc.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

variable {X : ClosedFour} {S O : Set X.carrier} {F F' : SphereModel → X.carrier}

/-- The direction of a point seen from the centre. -/
private def direction (x : ℂ) : Circle :=
  if h : x = whitneyCentre then 1
  else (⟨(x - whitneyCentre) / (‖x - whitneyCentre‖ : ℝ),
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 h))])⟩ : Submonoid.unitSphere ℂ)

/-- The direction as a complex number. -/
private theorem coe_direction {x : ℂ} (h : x ≠ whitneyCentre) :
    (direction x : ℂ) = (x - whitneyCentre) / (‖x - whitneyCentre‖ : ℝ) := by
  exact congrArg Subtype.val (dif_neg h)

/-- A point in its direction at its distance. -/
private theorem radialPoint_direction (x : ℂ) :
    radialPoint (direction x) ‖x - whitneyCentre‖ = x := by
  by_cases h : x = whitneyCentre
  · simp [h, radialPoint]
  · have hne : ((‖x - whitneyCentre‖ : ℝ) : ℂ) ≠ 0 := by simpa [sub_eq_zero] using h
    rw [radialPoint, coe_direction h, mul_div_cancel₀ _ hne, add_sub_cancel]

/-- The direction is continuous off the centre. -/
private theorem continuousAt_direction {x : ℂ} (hx : x ≠ whitneyCentre) :
    ContinuousAt direction x := by
  refine (IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have h : (fun y => ((direction y : Circle) : ℂ)) =ᶠ[𝓝 x]
      fun y => (y - whitneyCentre) / (‖y - whitneyCentre‖ : ℝ) :=
    (isOpen_ne.eventually_mem hx).mono fun y hy => coe_direction hy
  refine ContinuousAt.congr ?_ h.symm
  exact (continuousAt_id.sub continuousAt_const).div
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const).norm)
    (by simpa [sub_eq_zero] using hx)

/-- **A full model.**  A path connected open set in a spin one, which meets a Whitney model off the
sheets and in which the circles of the model are contractible, gives a model near the whole
disc. -/
theorem exists_fullModel (hS : IsOpen S) [PathConnectedSpace ↥S] (hO : IsOpen O) (hSO : S ⊆ O)
    {v : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hv : IsTurnOdd v)
    {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → X.carrier} {N₀ : Set (ℂ × ℂ)}
    (hm : IsWhitneyModel F F' p q Θ N₀) (hNO : MapsTo Θ N₀ O)
    (hoff : ∀ z ∈ N₀, Θ z ∈ S ↔ z ∉ sheet ∪ sheet') (hnull : IsContracted S Θ N₀) :
    ∃ (Φ : ℂ × ℂ → X.carrier) (U N : Set (ℂ × ℂ)), IsFullModel S F F' Φ U N ∧
      Φ '' U ⊆ Θ '' N₀ ∧ ∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Φ z = Θ z := by
  classical
  obtain ⟨Θ₁, N₁, ρ, r, τ, E, W, hm₁, hP, hoff₁, himg, hedge, hE, -, hES, hW, hQW, hEW⟩ :=
    exists_boundingModel hS hO hSO hv hm hNO hoff hnull
  have hρc : Continuous ρ := hP.contMDiff.continuous
  let B : Set ℂ := {x | ‖x - whitneyCentre‖ < ρ (direction x)}
  let C : Set ℂ := {x | ρ (direction x) < ‖x - whitneyCentre‖}
  have hd : ∀ x, x ≠ whitneyCentre →
      ContinuousAt (fun y => ρ (direction y) - ‖y - whitneyCentre‖) x := fun x hx =>
    (hρc.continuousAt.comp (continuousAt_direction hx)).sub
      (continuousAt_id.sub continuousAt_const).norm
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxc : x = whitneyCentre
    · subst hxc
      exact mem_of_superset (ball_mem_nhds _ hP.pos) fun y hy =>
        (mem_ball_iff_norm.1 hy).trans (hP.radius_lt _)
    · filter_upwards [(hd x hxc).eventually (Ioi_mem_nhds (sub_pos.2 hx))] with y hy
      exact sub_pos.1 hy
  have hC : IsOpen C := isOpen_iff_mem_nhds.2 fun x hx => by
    have hxc : x ≠ whitneyCentre := fun h => by
      subst h
      have h0 : ρ (direction whitneyCentre) < ‖whitneyCentre - whitneyCentre‖ := hx
      rw [sub_self, norm_zero] at h0
      exact h0.not_gt (hP.pos.trans (hP.radius_lt _))
    filter_upwards [(hd x hxc).eventually (Iio_mem_nhds (sub_neg.2 hx))] with y hy
    exact sub_neg.1 hy
  have hBC : Disjoint B C := disjoint_left.2 fun x hb hc => (lt_asymm hb : ¬ ρ (direction x) < ‖x - whitneyCentre‖) hc
  let Φ : ℂ × ℂ → X.carrier := fun z => if z.1 ∈ B then E z else Θ₁ z
  let U : Set (ℂ × ℂ) := (Prod.fst ⁻¹' C) ∩ N₁
  let N : Set (ℂ × ℂ) :=
    ((Prod.fst ⁻¹' B) ∪ W ∩ N₁) \ (sheet ∪ sheet') ∪ U
  have hU : IsOpen U := (hC.preimage continuous_fst).inter hm₁.isOpen
  have hΦU : ∀ z ∈ U, Φ z = Θ₁ z := fun z hz => if_neg fun h => disjoint_left.1 hBC h hz.1
  have hΦW : ∀ z ∈ W, Φ z = Θ₁ z := fun z hz => by
    show (if z.1 ∈ B then E z else Θ₁ z) = _
    split_ifs
    · exact hEW hz
    · rfl
  refine ⟨Φ, U, N, ⟨(((hB.preimage continuous_fst).union (hW.inter hm₁.isOpen)).sdiff
    isClosed_sheets).union hU, hU, fun z hz => ?_, fun z hz => ?_, subset_union_right,
    fun z hz => hz.1.resolve_left fun h => h.2 hz.2, fun z hz => ?_,
    fun y hy z hz h => hm₁.injOn hy.2 hz.2 (by rwa [hΦU y hy, hΦU z hz] at h),
    fun z hz => by rw [hΦU z hz]; exact hm₁.mem_core_iff z hz.2,
    fun z hz => by rw [hΦU z hz]; exact hm₁.mem_core_iff' z hz.2, fun z hz => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, hm₁.edge_subset hz⟩
    by_contra h
    have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _)
      (not_lt.1 h)
    rw [radialPoint_direction] at h'
    rcases hz.1.2 with h0 | h0
    · exact h'.1.ne' h0
    · exact h'.2.ne h0
  · obtain ⟨hx, h0 : z.2 = 0⟩ := hz
    rcases lt_trichotomy ‖z.1 - whitneyCentre‖ (ρ (direction z.1)) with h | h | h
    · have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _) h.le
      rw [radialPoint_direction] at h'
      exact Or.inl ⟨Or.inl h, (show z = (z.1, 0) from Prod.ext rfl h0) ▸ notMem_sheets h'⟩
    · have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _) h.le
      rw [radialPoint_direction] at h'
      refine Or.inl ⟨Or.inr ⟨?_, ?_⟩, (show z = (z.1, 0) from Prod.ext rfl h0) ▸ notMem_sheets h'⟩
      · rw [show z = (radialPoint (direction z.1) (ρ (direction z.1)), 0) from
          Prod.ext (h ▸ (radialPoint_direction z.1).symm) h0]
        exact hQW _
      · have := hP.between_subset (direction z.1) ‖z.1 - whitneyCentre‖ h.ge
          (by rwa [radialPoint_direction])
        rwa [radialPoint_direction, ← h0] at this
    · refine Or.inr ⟨h, ?_⟩
      have := hP.between_subset (direction z.1) ‖z.1 - whitneyCentre‖ h.le
        (by rwa [radialPoint_direction])
      rwa [radialPoint_direction, ← h0] at this
  · rcases hz with ⟨hz, -⟩ | hz
    · rcases hz with hz | hz
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hE z)
          (eventually_of_mem ((hB.preimage continuous_fst).mem_nhds hz) fun y hy => (if_pos hy).symm)
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hm₁.isLocalDiffeomorphAt z hz.2)
          (eventually_of_mem (hW.mem_nhds hz.1) fun y hy => (hΦW y hy).symm)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hm₁.isLocalDiffeomorphAt z hz.2)
        (eventually_of_mem (hU.mem_nhds hz) fun y hy => (hΦU y hy).symm)
  · rcases hz with ⟨hz, hs⟩ | hz
    · rcases hz with hz | hz
      · refine iff_of_true ?_ hs
        rw [show Φ z = E z from if_pos hz]
        exact hES (mem_range_self z)
      · rw [hΦW z hz.1]
        exact hoff₁ z hz.2
    · rw [hΦU z hz]
      exact hoff₁ z hz.2
  · rintro _ ⟨z, hz, rfl⟩
    rw [hΦU z hz]
    exact himg ⟨z, hz.2, rfl⟩
  · intro z hz
    have hzU : z ∈ U := by
      refine ⟨?_, hm₁.edge_subset hz⟩
      by_contra h
      have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _)
        (not_lt.1 h)
      rw [radialPoint_direction] at h'
      rcases hz.1.2 with h0 | h0
      · exact h'.1.ne' h0
      · exact h'.2.ne h0
    rw [hΦU z hzU, hedge z hz]

end FurtherProofs.CyclicFour
