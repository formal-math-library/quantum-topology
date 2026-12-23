/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.StarChart
import Canon.Lemmas.TopManifold.SubsetLocalForm

/-!
# Charts of thick boxes

A thick box embeds a neighbourhood of the box, not beyond the levels on the boundary, onto an open
set of the manifold.  The part of space not beyond these levels is the complement of the interiors
of half-spaces, the walls.

## Main definitions

* `FurtherTheorems.GraphHQFT.wall`: the space beyond a level.
* `FurtherTheorems.GraphHQFT.ThickChart`: a chart near a thick box.

## Main results

* `FurtherTheorems.GraphHQFT.nonempty_thickChart`: thick boxes have charts.
-/

open Set Topology Module TopManifold RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The points beyond the level `t = 0` or `t = 1`. -/
def wall (i : Bool) : Set (ℝ × ℝ × ℝ) :=
  univ ×ˢ (cond i (Ici 1) (Iic 0)) ×ˢ univ

theorem convex_wall (i : Bool) : Convex ℝ (wall i) :=
  convex_univ.prod (Convex.prod (by cases i; exacts [convex_Iic 0, convex_Ici 1]) convex_univ)

theorem isClosed_wall (i : Bool) : IsClosed (wall i) :=
  isClosed_univ.prod (IsClosed.prod (by cases i; exacts [isClosed_Iic, isClosed_Ici]) isClosed_univ)

theorem mem_interior_wall {i : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ interior (wall i) ↔ cond i (1 < p.2.1) (p.2.1 < 0) := by
  cases i <;> simp [wall, interior_prod_eq]

theorem mem_within_iff {F : Set Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ within F ↔ ∀ i ∈ F, p ∉ interior (wall i) := by
  simp [within, mem_interior_wall]

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

/-- A chart near a thick box with the levels `F` on the boundary. -/
structure ThickChart (F : Set Bool) (f : ℝ × ℝ × ℝ → W.W) where
  /-- The neighbourhood of the box. -/
  dom : Set (ℝ × ℝ × ℝ)
  /-- The inverse. -/
  inv : W.W → ℝ × ℝ × ℝ
  isOpen_dom : IsOpen dom
  box_subset : box ⊆ dom
  continuousOn : ContinuousOn f (dom ∩ within F)
  isOpen_image : IsOpen (f '' (dom ∩ within F))
  continuousOn_inv : ContinuousOn inv (f '' (dom ∩ within F))
  inv_apply : ∀ y ∈ dom ∩ within F, inv (f y) = y
  mem_boundary : ∀ y ∈ dom ∩ within F,
    f y ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ i ∈ F, y.2.1 = level i

/-- The part of space not beyond the levels is a manifold with boundary. -/
theorem hasLocalForm_within {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ N ∩ within F) :
    (N ∩ within F ∈ 𝓝 p ∧ ∀ i ∈ F, p.2.1 ≠ level i) ∨ ∃ i ∈ F, p.2.1 = level i ∧
      ∃ (Φ : OpenPartialHomeomorph ↥(N ∩ within F) (EuclideanHalfSpace 3)),
        (⟨p, hp⟩ : ↥(N ∩ within F)) ∈ Φ.source ∧ (Φ ⟨p, hp⟩).1 0 = 0 := by
  by_cases h : ∃ i ∈ F, p.2.1 = level i
  · obtain ⟨i, hi, hpi⟩ := h
    have hc : ∃ c : ℝ × ℝ × ℝ, c ∈ interior (wall i) :=
      ⟨(0, cond i 2 (-1), 0), mem_interior_wall.2 (by cases i <;> norm_num)⟩
    obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨i, hi, hpi, exists_halfSpaceChart_of_convex (by simp) (ι := Unit)
      (P := fun _ => wall i) (fun _ => convex_wall i) (fun _ => hc)
      (U := N ∩ {q | |q.2.1 - level i| < 1}) (hN.inter (isOpen_lt (by fun_prop) (by fun_prop)))
      ⟨hp.1, by simp [hpi]⟩ (fun q hq => ?_) (i := ()) (subset_closure ?_)⟩
    · have hq2 := abs_lt.1 (show |q.2.1 - level i| < 1 from hq.2)
      rw [mem_inter_iff, mem_within_iff, and_iff_right hq.1]
      refine ⟨fun h _ => h i hi, fun h j hj => ?_⟩
      by_cases hij : j = i
      · exact hij ▸ h ()
      · rw [mem_interior_wall]
        cases i <;> cases j <;> simp [level] at hij hq2 ⊢ <;> linarith
    · cases i <;> simp [wall, hpi, level]
  · push Not at h
    refine Or.inl ⟨Filter.inter_mem (hN.mem_nhds hp.1) ?_, h⟩
    have : {q : ℝ × ℝ × ℝ | ∀ i ∈ F, q ∉ wall i} ⊆ within F := fun q hq =>
      mem_within_iff.2 fun i hi hqi => hq i hi (interior_subset hqi)
    refine Filter.mem_of_superset (IsOpen.mem_nhds ?_ fun i hi hpi => ?_) this
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        (isClosed_wall i).isOpen_compl
    · have h1 := h i hi
      have h2 := mem_within_iff.1 hp.2 i hi
      rw [mem_interior_wall] at h2
      cases i <;> simp [wall, level] at h1 h2 hpi
      · exact h1 (le_antisymm hpi h2)
      · exact h1 (le_antisymm h2 hpi)

/-- The manifold of a cobordism is a topological manifold. -/
theorem isTopologicalManifold_cobordism (W : HQFT.Cobordism.{0} 2) :
    IsTopologicalManifold 3 W.W :=
  isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace (2 + 1)) x, mem_chart_source _ x⟩

/-- **Thick boxes have charts.** -/
theorem nonempty_thickChart (h : IsThick W F f) : Nonempty (ThickChart F f) := by
  classical
  obtain ⟨N, hN, hbox, hs, hinj, hb⟩ := h
  have hf : Continuous fun y : ↥(N ∩ within F) => f y :=
    continuousOn_iff_continuous_domRestrict.1 hs.continuousOn
  have hK : IsTopologicalManifold 3 ↥(N ∩ within F) :=
    isTopologicalManifold_of_hasLocalForm (by simp) fun q hq =>
      (hasLocalForm_within hN hq).imp And.left fun ⟨_, _, _, hΦ⟩ => ⟨hq, hΦ⟩
  have hW := isTopologicalManifold_cobordism W
  have he : IsOpenEmbedding fun y : ↥(N ∩ within F) => f y := by
    refine FurtherTheory.isOpenEmbedding_of_mapsTo_boundary hK hW hf
      (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) fun x hx => ?_
    rw [boundary_eq_modelBoundary]
    refine (hb x x.2).2.1.2 ?_
    rcases hasLocalForm_within hN x.2 with ⟨hn, -⟩ | ⟨i, hi, hxi, -⟩
    · obtain ⟨Ψ, hΨ⟩ := exists_chart_of_mem_nhds (n := 3) (p := x) (by simp) hn
      exact absurd hx (notMem_boundary_of_mem_source Ψ hΨ)
    · exact ⟨i, hi, hxi⟩
  have himage : f '' (N ∩ within F) = range fun y : ↥(N ∩ within F) => f y := image_eq_range _ _
  have hne : Nonempty ↥(N ∩ within F) := ⟨⟨(0, 0, 0), hbox ⟨by simp, by simp, by simp⟩,
    by simp [within]⟩⟩
  refine ⟨⟨N, fun q => (he.toOpenPartialHomeomorph _).symm q, hN, hbox, hs.continuousOn,
    himage ▸ he.isOpen_range, ?_, fun y hy => ?_, fun y hy => (hb y hy).2.1⟩⟩
  · rw [himage]
    exact continuous_subtype_val.comp_continuousOn
      (by simpa using (he.toOpenPartialHomeomorph _).continuousOn_symm)
  · exact congrArg Subtype.val (he.toOpenPartialHomeomorph_left_inv (x := ⟨y, hy⟩))

end FurtherTheorems.GraphHQFT

end
