/-
Surfaces between links which stand still for a while.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowingRegions
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SurfaceMoves
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes

/-!
# Surfaces which stand still for a while

A surface between two links remains one if it stands still for a while before its first time and
after its last time.

## Main definition

* `FurtherProofs.SingularCube.stillSurface`: the longer surface.

## Main results

* `FurtherProofs.SingularCube.IsSurface.isSurface_stillSurface`: it is a surface.
* `FurtherProofs.SingularCube.IsLink.isSurface`: products of intervals and links are surfaces.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The surface `D` between the times `a` and `b`.  Before and after them it stands still. -/
def stillSurface {Y : Type*} (D : Set (ℝ × Y)) (a b : ℝ) : Set (ℝ × Y) :=
  {p | (max a (min b p.1), p.2) ∈ D}

variable {Y : Type*} {D A : Set (ℝ × Y)} {a b c d : ℝ} {L L' : Set Y}

theorem mem_stillSurface_iff {p : ℝ × Y} (hp : p.1 ∈ Icc a b) : p ∈ stillSurface D a b ↔ p ∈ D := by
  show (max a (min b p.1), p.2) ∈ D ↔ _
  rw [min_eq_right hp.2, max_eq_right hp.1]

variable [TopologicalSpace Y]

/-- A component of a surface which contains a point contains the points which stand still. -/
private theorem mem_of_mem (hA : IsClosed A) (hA' : IsClosed ((D ∩ Icc a b ×ˢ univ) \ A)) {y : Y}
    {s t : ℝ} (h : ∀ r ∈ uIcc s t, r ∈ Icc a b ∧ (r, y) ∈ D) (hs : (s, y) ∈ A) : (t, y) ∈ A := by
  by_contra ht
  have hc : Continuous fun r : ℝ => (r, y) := by fun_prop
  obtain ⟨r, -, hr, hr'⟩ := isPreconnected_closed_iff.1 (isPreconnected_uIcc (a := s) (b := t)) _ _
    (hA.preimage hc) (hA'.preimage hc) (fun r hr => by
      by_cases h1 : (r, y) ∈ A
      · exact .inl h1
      · exact .inr ⟨⟨(h r hr).2, (h r hr).1, trivial⟩, h1⟩) ⟨s, left_mem_uIcc, hs⟩
    ⟨t, right_mem_uIcc, ⟨(h t right_mem_uIcc).2, (h t right_mem_uIcc).1, trivial⟩, ht⟩
  exact hr'.2 hr

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {U L₀ : Set Y}

/-- **Surfaces which stand still for a while** before the first time and after the second one. -/
theorem IsSurface.isSurface_stillSurface (h : IsSurface U L₀ D a b L L') (hca : c ≤ a)
    (hbd : b ≤ d) : IsSurface U L₀ (stillSurface D a b) c d L L' := by
  have hab := h.lt
  have h1 {t : ℝ} (ht : t ≤ a) : ∀ᶠ s in 𝓝 t, ∀ y, (s, y) ∈ stillSurface D a b ↔ y ∈ L := by
    have h2 : Tendsto (fun s => max a (min b s)) (𝓝 t) (𝓝 a) := by
      have h3 : Continuous fun s => max a (min b s) := by fun_prop
      exact (h3.tendsto t).mono_right (by rw [min_eq_right (ht.trans hab.le), max_eq_left ht])
    exact h2.eventually h.eventually_left
  have h2 {t : ℝ} (ht : b ≤ t) : ∀ᶠ s in 𝓝 t, ∀ y, (s, y) ∈ stillSurface D a b ↔ y ∈ L' := by
    have h2 : Tendsto (fun s => max a (min b s)) (𝓝 t) (𝓝 b) := by
      have h3 : Continuous fun s => max a (min b s) := by fun_prop
      exact (h3.tendsto t).mono_right (by rw [min_eq_left ht, max_eq_right hab.le])
    exact h2.eventually h.eventually_right
  refine ⟨hca.trans_lt (hab.trans_le hbd), fun {p} _ => ?_, fun {p} _ hpU => ?_, h1 hca, h2 hbd,
    fun {A} hA hA' hAD => ?_⟩
  · rcases le_or_gt p.1 a with hp | hp
    · exact (h.isSubmanifoldAt_left p.2).of_snd
        ((continuousAt_fst.eventually (h1 hp)).mono fun q hq => hq q.2)
    rcases le_or_gt b p.1 with hp' | hp'
    · exact (h.isSubmanifoldAt_right p.2).of_snd
        ((continuousAt_fst.eventually (h2 hp')).mono fun q hq => hq q.2)
    · refine (h.isSubmanifoldAt ⟨hp.le, hp'.le⟩).congr ?_
      filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hp hp')] with q hq
        using (mem_stillSurface_iff (Ioo_subset_Icc_self hq)).symm
  · exact h.mem_iff ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩ hpU
  · have h3 {p : ℝ × Y} (hp : p ∈ A) : p.1 ∈ Ioo a b := by
      refine ⟨not_le.1 fun h3 => ?_, not_le.1 fun h3 => ?_⟩
      · have h4 := mem_of_mem hA hA' (t := c) (fun r hr => ?_) hp
        · exact (hAD h4).2.1.1.false
        · rw [uIcc_of_ge (hAD hp).2.1.1.le] at hr
          exact ⟨⟨hr.1, hr.2.trans (hAD hp).2.1.2.le⟩, ((h1 (hr.2.trans h3)).self_of_nhds _).2
            (((h1 h3).self_of_nhds _).1 (hAD hp).1)⟩
      · have h4 := mem_of_mem hA hA' (t := d) (fun r hr => ?_) hp
        · exact (hAD h4).2.1.2.false
        · rw [uIcc_of_le (hAD hp).2.1.2.le] at hr
          exact ⟨⟨(hAD hp).2.1.1.le.trans hr.1, hr.2⟩, ((h2 (h3.trans hr.1)).self_of_nhds _).2
            (((h2 h3).self_of_nhds _).1 (hAD hp).1)⟩
    refine h.eq_empty hA ?_ fun p hp => ⟨(mem_stillSurface_iff (Ioo_subset_Icc_self (h3 hp))).1
      (hAD hp).1, h3 hp, trivial⟩
    convert hA'.inter ((isClosed_Icc (a := a) (b := b)).prod (isClosed_univ (X := Y))) using 1
    ext p
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      exact ⟨⟨⟨(mem_stillSurface_iff h5.1).2 h4, ⟨hca.trans h5.1.1, h5.1.2.trans hbd⟩, trivial⟩,
        h6⟩, h5⟩
    · rintro ⟨⟨⟨h4, -⟩, h5⟩, h6⟩
      exact ⟨⟨(mem_stillSurface_iff h6.1).1 h4, h6⟩, h5⟩

/-- **Products** of intervals and links are surfaces. -/
theorem IsLink.isSurface (h : IsLink U L₀ L) (hab : a < b) :
    IsSurface U L₀ (univ ×ˢ L) a b L L where
  lt := hab
  isSubmanifoldAt {p} _ :=
    (h.isSubmanifoldAt p.2).of_snd (.of_forall fun _ => and_iff_right trivial)
  mem_iff _ hp := (and_iff_right trivial).trans (h.mem_iff hp)
  eventually_left := .of_forall fun _ _ => and_iff_right trivial
  eventually_right := .of_forall fun _ _ => and_iff_right trivial
  eq_empty {A} hA hA' hAD := eq_empty_of_forall_notMem fun p hp =>
    (hAD (mem_of_mem hA hA' (t := a) (fun r hr => by
      rw [uIcc_of_ge (hAD hp).2.1.1.le] at hr
      exact ⟨⟨hr.1, hr.2.trans (hAD hp).2.1.2.le⟩, trivial, (hAD hp).1.2⟩) hp)).2.1.1.false

end FurtherProofs.SingularCube
