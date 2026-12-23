/-
Markings of isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked

/-!
# Markings are carried along isomorphisms

An isomorphism of two bundles of quaternion algebras is at each point the conjugation by a unit
quaternion.  So it carries the frames of the one bundle to those of the other, and the markings with
them.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.map`
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}

/-- Frames are carried along isomorphisms. -/
private theorem isUnitFrame_comp {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph X X'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : F.IsCovered F'.toMetricBundle j U) {u : X → ℍ[ℝ]} (hu : ∀ x, ‖u x‖ = 1)
    (hUu : ∀ x q, U x q = u x * q * (u x)⁻¹) {A : Set X'} {g : X' → ℍ[ℝ]}
    (hg : F'.IsUnitFrame A g) :
    F.IsUnitFrame (j.source ∩ j ⁻¹' A) fun x => (u x)⁻¹ * g (j x) := by
  have h0 (x : X) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  refine ⟨fun x => by simp [hu, hg.1], fun x hx q => ?_⟩
  refine (hU.isFibreMap.isSmoothAt hx.1 (hg.2 _ hx.2 q)).congr_of_eventuallyEq
    (.of_forall fun y => ((U y).symm_apply_eq.2 ?_).symm)
  simp [hUu, mul_assoc, h0]

/-- **Markings are carried along isomorphisms.** -/
theorem QuaternionBundle.IsMarked.map {F : QuaternionBundle T} {w : Set X} {κ : Type*}
    {O : κ → Set X} {p : κ → X → ℍ[ℝ]} (hF : F.IsMarked w O p) {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph X X'} (hj : j.target = univ) {g : X → ℍ[ℝ]}
    (h : F.IsConjugation F' j (singularSet I X ∪ w)ᶜ g) :
    F'.IsMarked (j.symm ⁻¹' w) (fun k => j.symm ⁻¹' O k)
      fun k y => g (j.symm y) * p k (j.symm y) := by
  obtain ⟨hg, U, hU, hUm, hUg⟩ := h
  have h1 (x : X) : ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧ (∀ q, U x q = u * q * u⁻¹) ∧
      (x ∈ j.source ∩ (singularSet I X ∪ w)ᶜ → u = g x) := by
    by_cases hx : x ∈ j.source ∩ (singularSet I X ∪ w)ᶜ
    · exact ⟨g x, hg x, hUg x hx, fun _ => rfl⟩
    · obtain ⟨f, -, hf⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => U x) (fun _ => hUm x) fun _ => contDiffOn_const
      exact ⟨f 0, (hf 0 (mem_univ 0)).1, (hf 0 (mem_univ 0)).2, fun h => absurd h hx⟩
  choose u hu hUu hug using h1
  have ht (y : X') : y ∈ j.target := hj ▸ mem_univ y
  have hs (y : X') : j.symm y ∈ j.source := j.map_target (ht y)
  have hr (y : X') : j (j.symm y) = y := j.right_inv (ht y)
  have hc : Continuous j.symm := continuousOn_univ.1 (hj ▸ j.continuousOn_symm)
  have hS (y : X') : y ∈ singularSet I' X' ↔ j.symm y ∈ singularSet I X := by
    obtain ⟨e, W, he⟩ := hU _ (hs y)
    rw [← he.toIsLift.mem_singularSet_iff, hr]
  have hO {k : κ} {x : X} (hx : x ∈ O k) : x ∈ (singularSet I X ∪ w)ᶜ :=
    hF.isUnitLift.iUnion_eq ▸ mem_iUnion_of_mem k hx
  have hp0 (x : X) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg])
  refine ⟨⟨fun k => (hF.isUnitLift.isOpen k).preimage hc, ?_, fun k => ⟨fun y => ?_, ?_⟩,
    fun k l => ?_⟩, fun hy => ?_, fun hy hyS A hA hyA f hf => ?_⟩
  · rw [← preimage_iUnion, hF.isUnitLift.iUnion_eq]
    ext y
    simp [hS]
  · simp [hg, (hF.isUnitLift.isUnitFrame k).1]
  · intro y hy q
    have h2 := (isUnitFrame_comp hU.symm (u := fun y => (u (j.symm y))⁻¹) (fun y => by simp [hu])
      (fun y q => (U (j.symm y)).symm_apply_eq.2 ?_) (hF.isUnitLift.isUnitFrame k)).2 y
        ⟨ht y, hy⟩ q
    · refine h2.congr_of_eventuallyEq ?_
      filter_upwards [((hF.isUnitLift.isOpen k).preimage hc).mem_nhds hy] with z hz
      simp [hug _ ⟨hs z, hO hz⟩]
    · have h0 : u (j.symm y) ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
      simp [hUu, mul_assoc, h0]
  · refine ((hF.isUnitLift.continuousOn k l).comp hc.continuousOn fun y hy => hy).congr
      fun y _ => ?_
    simp [mul_assoc, hp0]
  · exact hU.symm.isTwistedAt (ht _) (hF.isTwistedAt ((hS _).1 hy))
  · obtain ⟨k, hk⟩ := hF.isOddAt hy (mt (hS _).2 hyS) _ (j.isOpen_inter_preimage hA)
      ⟨hs _, by rwa [mem_preimage, hr]⟩ _ (isUnitFrame_comp hU hu hUu hf)
    refine ⟨k, fun h2 => hk ((h2.comp (j.continuousOn.mono fun x hx => hx.2.1) fun x hx =>
      ⟨?_, hx.2.2⟩).congr fun x hx => ?_)⟩
    · rw [mem_preimage, j.left_inv hx.2.1]
      exact hx.1
    · simp [j.left_inv hx.2.1, hug x ⟨hx.2.1, hO hx.1⟩, mul_assoc]

end FurtherProofs.Orbifold
