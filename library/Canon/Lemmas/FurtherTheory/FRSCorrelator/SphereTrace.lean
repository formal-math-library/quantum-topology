/-
Networks of the round sphere without insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereChart

/-!
# Networks of the bare sphere

A network of the construction on the round sphere without insertions has no free end, lies in the
slice with vertical framing, and leaves out a point of the sphere.

## Main results

* `FurtherTheory.FRSCorrelator.exists_mem_legs`, `FurtherTheory.FRSCorrelator.slice_of_isFRS`.
* `FurtherTheory.FRSCorrelator.exists_notMem_trace`: there is a point off the network.
-/

open CategoryTheory MonoidalCategory Set Filter Function DefectTQFT.FRS
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets BordismB
open RibbonGraphB (unitSquare level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

variable {N : Network (BareSphere.sheet k A)} {D : Double (BareSphere.sheet k A)}

/-- Every end of a ribbon is attached. -/
theorem exists_mem_legs (h : N.IsFRS D) (p : Fin N.graph.ribbons × Bool) :
    ∃ c top, p ∈ N.graph.legs c top := by
  by_contra hp
  push Not at hp
  obtain ⟨-, ⟨q, -⟩ | ⟨b, -⟩⟩ := (h.1.2.2.2.2.2 p.1 p.2).1 ⟨N.annular_eq _, hp⟩
  · exact q.elim
  · exact b.elim

/-- The ribbons lie in the slice, framed vertically. -/
theorem slice_of_isFRS (h : N.IsFRS D) (r : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1) := by
  have hr : N.IsPlanar r := fun p => p.elim
  refine ⟨(h.2.1.1 r hr).1 s hs, ?_⟩
  have hend : ∀ e, N.framing r (level e) = (0, 1) := fun e => by
    obtain ⟨c, top, hp⟩ := exists_mem_legs h (r, e)
    obtain ⟨xs, -, -, hf⟩ := N.legs_attached c top
    obtain ⟨i, hi, hb⟩ := List.getElem_of_mem hp
    have := (hf.get hi (hf.length_eq ▸ hi)).2.2
    simp only [List.get_eq_getElem, hb] at this
    exact this
  rcases hs.1.eq_or_lt with rfl | h0
  · exact hend false
  rcases hs.2.eq_or_lt with rfl | h1
  · exact hend true
  · exact h.2.1.2.1 r hr (fun b => b.elim) s ⟨h0, h1⟩

/-- The network does not cover the sphere. -/
theorem exists_notMem_trace (h : N.IsFRS D) : ∃ p, p ∉ N.trace := by
  by_contra! hT
  -- there is a ribbon
  have hr : ∃ r : Fin N.graph.ribbons, True := by
    rcases hT (toSheet (ofSpace (1, 0, 0))) with hx | hx
    · obtain ⟨c, -⟩ := mem_iUnion.1 hx
      obtain ⟨bot, top, ⟨hb, ht⟩, hb', ht', -⟩ := h.1.1 c
      cases hc : N.kind c with
      | vertex =>
        rw [hc] at ht'
        obtain ⟨r, -⟩ := List.exists_mem_of_ne_nil top (by rintro rfl; cases ht')
        exact ⟨r, trivial⟩
      | edge =>
        rw [hc] at hb'
        obtain ⟨r, -⟩ := List.exists_mem_of_ne_nil bot (by rintro rfl; cases hb')
        exact ⟨r, trivial⟩
      | pair b => exact b.elim
      | bulkField b => exact b.elim
      | boundaryVertex x => exact absurd x.2.1 (notMem_boundary_sheet x.1)
      | boundaryField b => exact b.elim
    · exact ⟨(mem_iUnion.1 hx).choose, trivial⟩
  obtain ⟨r, -⟩ := hr
  have hz : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r' s).2 = 0 := fun r' s hs =>
    (slice_of_isFRS h r' hs).1
  let R : Set Sheet := (fun s => (N.strand r s).1) '' Icc 0 1
  let F : Set Sheet := (⋃ c, N.plaque c '' unitSquare) ∪
    ⋃ r' : {r' // r' ≠ r}, (fun s => (N.strand r' s).1) '' Icc 0 1
  let E : Set Sheet := range fun e => (N.strand r (level e)).1
  have hR : IsClosed R := (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)).isClosed
  have hF : IsClosed F := ((isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (N.plaque_contMDiffOn c).continuousOn).union
    (isCompact_iUnion fun r' : {r' // r' ≠ r} => isCompact_Icc.image_of_continuousOn
      (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r'.1).continuousOn))).isClosed
  have hRF : R ∩ F ⊆ E := by
    rintro _ ⟨⟨s, hs, rfl⟩, hx | hx⟩
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hx
      obtain ⟨e', top, -, rfl, -⟩ := N.strand_plaque r c s hs q hq
        (Prod.ext e.symm (hz r s hs))
      exact ⟨e', rfl⟩
    · obtain ⟨⟨r', hr'⟩, s', hs', e⟩ := mem_iUnion.1 hx
      exact absurd (N.strand_injective r' r s' hs' s hs (Prod.ext e
        ((hz r' s' hs').trans (hz r s hs).symm))).1 hr'
  have hcov : univ ⊆ R ∪ F := fun x _ => by
    rcases hT x with hx | hx
    · exact Or.inr (Or.inl hx)
    · obtain ⟨r', hx⟩ := mem_iUnion.1 hx
      by_cases hr' : r' = r
      · subst hr'
        exact Or.inl hx
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨r', hr'⟩, hx⟩))
  have hconn : IsPreconnected (univ \ E) := Manifold.isPreconnected_diff_finite (I := 𝓡∂ 2)
    (by rw [← Module.finrank_eq_rank]; simp) isOpen_univ isPreconnected_sheet
    (fun x _ => ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x |>.2
      (notMem_boundary_sheet x)) (finite_range _)
  -- points of both sides
  have h1 : (univ \ E ∩ R).Nonempty := by
    have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine ⟨(N.strand r (1 / 2)).1, ⟨mem_univ _, ?_⟩, mem_image_of_mem _ hm⟩
    rintro ⟨e, he⟩
    have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have := (N.strand_injective r r _ hl _ hm (Prod.ext he
      ((hz r _ hl).trans (hz r _ hm).symm))).2
    cases e <;> norm_num [level] at this
  have h2 : (univ \ E ∩ F).Nonempty := by
    obtain ⟨c, top, -⟩ := exists_mem_legs h (r, true)
    have hm : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
      constructor <;> norm_num
    refine ⟨N.plaque c (1 / 2, 1 / 2), ⟨mem_univ _, ?_⟩,
      Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩)⟩
    rintro ⟨e, he⟩
    have hl : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    obtain ⟨e', top', -, -, h'⟩ := N.strand_plaque r c _ hl _ hm (Prod.ext he (hz r _ hl))
    cases top' <;> norm_num [level] at h'
  obtain ⟨x, hx, hxR, hxF⟩ := isPreconnected_closed_iff.1 hconn R F hR hF
    ((subset_univ _).trans hcov) h1 h2
  exact hx.2 (hRF ⟨hxR, hxF⟩)

end FurtherTheory.FRSCorrelator

end
