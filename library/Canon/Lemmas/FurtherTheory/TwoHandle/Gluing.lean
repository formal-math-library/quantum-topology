/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.Annulus
import Mathlib.Analysis.Complex.Circle

/-!
# Attaching a 2-handle is gluing

The region obtained from a closed region `N` by attaching a 2-handle is the adjunction space
`N ∪_f D² × D¹` of an embedding `f` of `∂D² × D¹` in `N`.

## Main results

* `FurtherTheory.TwoHandle.exists_homeomorph_quot`: the union of a closed set and the injective image
  of a compact space as a quotient of their disjoint union.
* `FurtherTheory.TwoHandle.exists_homeomorph_adjunction`: the case of a 2-handle.
-/

open Set Function Metric Topology
open Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TwoHandle

/-- The union of a closed subset `N` of a Hausdorff space and the image of a compact space `X` under
a continuous injective map `g` is the quotient of the disjoint union of `N` and `X` that identifies
the points of `X` which `g` sends to `N` with their images. -/
theorem exists_homeomorph_quot {W X : Type*} [TopologicalSpace W] [T2Space W] [TopologicalSpace X]
    [CompactSpace X] {N h : Set W} (hN : IsClosed N) {g : X → W} (hg : Continuous g)
    (hinj : Injective g) (hh : range g = h) {r : N ⊕ X → N ⊕ X → Prop}
    (hr : ∀ x y, r x y ↔ ∃ (n : N) (p : X), x = Sum.inl n ∧ y = Sum.inr p ∧ (n : W) = g p) :
    ∃ e : Quot r ≃ₜ (N ∪ h : Set W), (∀ x, (e (Quot.mk r (Sum.inl x)) : W) = x) ∧
      ∀ p, (e (Quot.mk r (Sum.inr p)) : W) = g p := by
  set F : N ⊕ X → (N ∪ h : Set W) :=
    Sum.elim (inclusion subset_union_left) fun p => ⟨g p, Or.inr (hh ▸ mem_range_self p)⟩
  have hFq : IsQuotientMap F := by
    have h2 : Continuous fun p : X => (⟨g p, Or.inr (hh ▸ mem_range_self p)⟩ : (N ∪ h : Set W)) :=
      hg.subtype_mk _
    have h1 : IsClosedEmbedding (inclusion (subset_union_left : N ⊆ N ∪ h)) :=
      IsClosedEmbedding.inclusion _ (hN.preimage continuous_subtype_val)
    refine (h1.isClosedMap.sumElim h2.isClosedMap).isQuotientMap (h1.continuous.sumElim h2) ?_
    rintro ⟨x, hx | hx⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨p, rfl⟩ := hh ▸ hx
      exact ⟨Sum.inr p, rfl⟩
  have hFr : ∀ x y, r x y → F x = F y := by
    intro x y hxy
    obtain ⟨n, p, rfl, rfl, hnp⟩ := (hr x y).1 hxy
    exact Subtype.ext hnp
  have key : ∀ (x : N) (p : X), (x : W) = g p → Quot.mk r (Sum.inl x) = Quot.mk r (Sum.inr p) :=
    fun x p hxp => Quot.sound ((hr _ _).2 ⟨x, p, rfl, rfl, hxp⟩)
  have hG : IsHomeomorph (Quot.lift F hFr) := by
    rw [isHomeomorph_iff_isQuotientMap_injective]
    refine ⟨IsQuotientMap.of_comp continuous_quot_mk (continuous_quot_lift hFr hFq.continuous) hFq,
      ?_⟩
    rintro ⟨x | p⟩ ⟨y | q⟩ hxy <;> have hxy' := congrArg Subtype.val hxy
    · exact congrArg _ (congrArg Sum.inl (Subtype.ext hxy'))
    · exact key x q hxy'
    · exact (key y p hxy'.symm).symm
    · exact congrArg _ (congrArg Sum.inr (hinj hxy'))
  exact ⟨hG.homeomorph, fun _ => rfl, fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  {N h γ : Set W} {η : EuclideanSpace ℝ (Fin 3) → W}

/-- The point of `ℝ³` over the point `z` of the complex plane at the height `t`. -/
def handlePoint (z : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, t]

/-- The point depends continuously on the point of the plane and the height. -/
theorem continuous_handlePoint : Continuous fun q : ℂ × ℝ => handlePoint q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact continuous_snd

/-- The point determines the point of the plane and the height. -/
theorem handlePoint_injective {z w : ℂ} {t u : ℝ} (h : handlePoint z t = handlePoint w u) :
    z = w ∧ t = u :=
  ⟨Complex.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h),
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h⟩

/-- The squared distance of the point to the third coordinate axis. -/
theorem radiusSq_handlePoint (z : ℂ) (t : ℝ) : radiusSq (handlePoint z t) = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

/-- The points of the standard handle lie over the unit disc at heights between `-1` and `1`. -/
theorem exists_handlePoint_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandle) :
    ∃ q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1, handlePoint q.1 q.2 = p := by
  have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    exact hp.1
  refine ⟨(⟨⟨p 0, p 1⟩, mem_closedBall_zero_iff.2 hz⟩, ⟨p 2, abs_le.1 hp.2⟩), ?_⟩
  ext i
  fin_cases i <;> rfl

/-- The points of the attaching annulus lie over the unit circle. -/
theorem exists_handlePoint_circle {p : EuclideanSpace ℝ (Fin 3)} (h : p 0 * p 0 + p 1 * p 1 = 1)
    (hp : |p 2| ≤ 1) : ∃ a : Circle × Icc (-1 : ℝ) 1, handlePoint a.1 a.2 = p := by
  obtain ⟨q, rfl⟩ := exists_handlePoint_eq ⟨h.le, hp⟩
  have hz : ‖(q.1 : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    exact h
  exact ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 hz⟩, q.2), rfl⟩

/-- The points over the unit disc at heights between `-1` and `1` lie in the standard handle. -/
theorem handlePoint_mem {z : ℂ} {t : ℝ} (hz : ‖z‖ ≤ 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    handlePoint z t ∈ standardHandle :=
  ⟨(radiusSq_handlePoint z t).trans_le (pow_le_one₀ (norm_nonneg z) hz), abs_le.2 ht⟩

/-- The map of a 2-handle attached to the closed region `N` restricts to an embedding `f` of
`∂D² × D¹` in `N`, and together with the inclusion of `N` it presents the region with the handle
attached as the quotient of the disjoint union of `N` and `D² × D¹` by the relation `r` that
identifies each point of `∂D² × D¹` with its image under `f`. -/
theorem exists_homeomorph_apply (hNc : IsClosed N) (hη : IsHandleParam I N h γ η) :
    ∃ f : Circle × Icc (-1 : ℝ) 1 → N, IsEmbedding f ∧ (∀ a, (f a : W) = η (handlePoint a.1 a.2)) ∧
      ∀ r : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
          N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Prop,
        (∀ x y, r x y ↔ ∃ a q, x = Sum.inl (f a) ∧ y = Sum.inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) →
        ∃ e : Quot r ≃ₜ (N ∪ h : Set W), (∀ x, (e (Quot.mk r (Sum.inl x)) : W) = x) ∧
          ∀ q, (e (Quot.mk r (Sum.inr q)) : W) = η (handlePoint q.1 q.2) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hball : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  set g : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → W := fun q => η (handlePoint q.1 q.2)
  have hg : Continuous g := hη.1.continuousOn.comp_continuous
    (continuous_handlePoint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) fun q => handlePoint_mem (hball q.1) q.2.2
  have hginj : Injective g := fun q q' hqq => by
    have h1 := handlePoint_injective (hη.2.2.1 (handlePoint_mem (hball q.1) q.2.2)
      (handlePoint_mem (hball q'.1) q'.2.2) hqq)
    exact Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2)
  have hrange : range g = h := by
    rw [hη.2.2.2.1]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact mem_image_of_mem η (handlePoint_mem (hball q.1) q.2.2)
    · rintro _ ⟨p, hp, rfl⟩
      exact (exists_handlePoint_eq hp).imp fun _ h => congrArg η h
  have hmem : ∀ a : Circle × Icc (-1 : ℝ) 1, η (handlePoint a.1 a.2) ∈ N := fun a =>
    (apply_mem_region_iff (I := I) hη (handlePoint_mem (Circle.norm_coe a.1).le a.2.2)).2
      (by rw [radiusSq_handlePoint, Circle.norm_coe, one_pow])
  set f : Circle × Icc (-1 : ℝ) 1 → N := fun a => ⟨η (handlePoint a.1 a.2), hmem a⟩
  have hf : IsEmbedding f := by
    refine (Continuous.isClosedEmbedding ?_ fun a a' haa => ?_).isEmbedding
    · refine (hη.1.continuousOn.comp_continuous (continuous_handlePoint.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) fun a => ?_).subtype_mk _
      exact handlePoint_mem (Circle.norm_coe a.1).le a.2.2
    · have h1 := handlePoint_injective (hη.2.2.1 (handlePoint_mem (Circle.norm_coe a.1).le a.2.2)
        (handlePoint_mem (Circle.norm_coe a'.1).le a'.2.2) (congrArg Subtype.val haa))
      exact Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2)
  have hr : ∀ x y : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1,
      (∃ a q, x = Sum.inl (f a) ∧ y = Sum.inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) ↔
        ∃ n q, x = Sum.inl n ∧ y = Sum.inr q ∧ (n : W) = g q := by
    refine fun x y => ⟨?_, ?_⟩
    · rintro ⟨a, q, rfl, rfl, h1, h2⟩
      refine ⟨f a, q, rfl, rfl, ?_⟩
      show η (handlePoint a.1 a.2) = η (handlePoint q.1 q.2)
      rw [h1, h2]
    · rintro ⟨n, q, rfl, rfl, hnq⟩
      have hn : η (handlePoint q.1 q.2) ∈ N := (show (n : W) = η _ from hnq) ▸ n.2
      rw [apply_mem_region_iff (I := I) hη (handlePoint_mem (hball q.1) q.2.2),
        radiusSq_handlePoint, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at hn
      exact ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 hn⟩, q.2), q,
        congrArg Sum.inl (Subtype.ext hnq), rfl, rfl, rfl⟩
  exact ⟨f, hf, fun _ => rfl, fun r hrr =>
    exists_homeomorph_quot hNc hg hginj hrange fun x y => (hrr x y).trans (hr x y)⟩

omit [TopologicalSpace W] [T2Space W] in
/-- The image of the middle circle of the annulus `∂D² × D¹`. -/
theorem image_middleCircle (η : EuclideanSpace ℝ (Fin 3) → W) :
    η '' {p | p 0 * p 0 + p 1 * p 1 = 1 ∧ p 2 = 0} =
      {x | ∃ a : Circle × Icc (-1 : ℝ) 1, (a.2 : ℝ) = 0 ∧ η (handlePoint a.1 a.2) = x} := by
  ext x
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    obtain ⟨a, rfl⟩ := exists_handlePoint_circle h1 (by rw [h2, abs_zero]; exact zero_le_one)
    exact ⟨a, h2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨handlePoint a.1 a.2,
      ⟨(radiusSq_handlePoint a.1 a.2).trans (by rw [Circle.norm_coe, one_pow]), ha⟩, rfl⟩

/-- **Attaching a 2-handle is gluing.**  Attach a 2-handle to the closed region `N`.  The map of the
handle restricts to an embedding `f` of `∂D² × D¹` in `N`, and the region with the handle attached is
the quotient of the disjoint union of `N` and `D² × D¹` by the relation `r` that identifies each
point of `∂D² × D¹` with its image under `f`. -/
theorem exists_homeomorph_adjunction (hNc : IsClosed N) (hη : IsHandleParam I N h γ η) :
    ∃ f : Circle × Icc (-1 : ℝ) 1 → N, IsEmbedding f ∧ (∀ a, (f a : W) ∈ h) ∧
      γ = {x | ∃ a, (a.2 : ℝ) = 0 ∧ (f a : W) = x} ∧
      ∀ r : N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
          N ⊕ closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Prop,
        (∀ x y, r x y ↔ ∃ a q, x = Sum.inl (f a) ∧ y = Sum.inr q ∧ (q.1 : ℂ) = a.1 ∧ q.2 = a.2) →
        ∃ e : Quot r ≃ₜ (N ∪ h : Set W), ∀ x, (e (Quot.mk r (Sum.inl x)) : W) = x := by
  obtain ⟨f, hf, hfη, he⟩ := exists_homeomorph_apply hNc hη
  refine ⟨f, hf, fun a => hfη a ▸ apply_mem_handle (I := I) hη
    (handlePoint_mem (Circle.norm_coe a.1).le a.2.2), ?_, fun r hr =>
    (he r hr).imp fun _ h => h.1⟩
  simp_rw [hη.2.2.2.2.2, image_middleCircle, hfη]

end FurtherTheory.TwoHandle
