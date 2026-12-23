/-
The charts of the fixed points of the torus on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartCover
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedSections
import Canon.Lemmas.Young.Covers

/-!
# The charts of the fixed points

The torus has finitely many fixed points, and their charts cover.

## Main results

* `Supplements.HilbertKTheory.mem_of_forall_flag`: a section belongs to a subspace if this is so
  on the charts of the fixed points.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory Functions Site

variable {s : Finset ℕ} {F : Site s ⥤ ModuleCat.{0} ℂ}

/-- The torus has finitely many fixed points. -/
instance (s : Finset ℕ) : Finite (FixedFlag s) := by
  refine Set.finite_coe_iff.2 ((Set.Finite.finite_subsets (s.finite_toSet.biUnion fun n _ =>
    YoungDiagram.finite_setOf_card n)).preimage Finset.coe_injective.injOn |>.subset ?_)
  rintro c ⟨-, hc⟩ μ hμ
  exact Set.mem_biUnion (Finset.mem_coe.2 (hc ▸ Finset.mem_image_of_mem _ hμ)) rfl

namespace FixedFlag

theorem image_card_frames (c : FixedFlag s) : c.frames.image Finset.card = s :=
  Finset.image_image.trans c.2.2

/-- The chart of a fixed point. -/
abbrev site (c : FixedFlag s) (w : ℤ × ℤ) : Site s := Site.mk c.frames c.image_card_frames w

end FixedFlag

/-- Sections of a sheaf belong to a subspace if this is so on the charts of the fixed points. -/
theorem mem_of_forall_flag (hF : IsLinear F) {A : Site s} {q : ∀ v, Submodule ℂ (F.obj (A.up v))}
    {r : Submodule ℂ (F.obj A)} (hq : ∀ {v} (f : A.up v ⟶ A), ∀ z ∈ q v, F.map f z ∈ r)
    {y : F.obj A} (h : ∀ c : FixedFlag s, ∃ (v : ℤ × ℤ) (u : Functions A.chart)
      (hu : u ∈ piece A.chart v), IsUnit (res (Finset.subset_union_left (s₂ := c.frames)) u) ∧
        F.map (mulHom A hu) y ∈ q v) : y ∈ r := by
  choose v u hu hunit hy using h
  have h1 := (Ideal.eq_top_iff_one _).1 (span_range_eq_top A.image_card hunit)
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  let g : ∀ c, A.up (v c) ⟶ A := fun c =>
    Hom.mk (subset_refl _) (DirectSum.decompose (piece A.chart) (f c) (-v c)) (by
      rw [sub_add_cancel_left]
      exact SetLike.coe_mem _)
  have h2 : Hom.fn (𝟙 A) = ∑ c ∈ f.support, Hom.fn (mulHom A (hu c) ≫ g c) := by
    rw [id_fn, ← DirectSum.decompose_of_mem_same _ one_mem_piece, ← hf, Finsupp.sum,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h3 := DirectSum.coe_decompose_mul_add_of_right_mem (i := -v c) (a := f c) _ (hu c)
    rw [neg_add_cancel] at h3
    rw [smul_eq_mul, h3, comp_fn, mul_comm]
    simp [mulHom, g, scale_one]
  have h3 := hF.map_sum h2 y
  rw [F.map_id] at h3
  rw [show y = _ from h3]
  refine sum_mem fun c _ => ?_
  rw [← map_map]
  exact hq _ _ (hy c)

end Supplements.HilbertKTheory

end
