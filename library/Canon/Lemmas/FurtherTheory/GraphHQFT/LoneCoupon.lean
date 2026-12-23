/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns

/-!
# A coupon without arcs

## Main definitions

* `FurtherTheory.GraphHQFT.loneCoupon`: the graph with one coupon in the middle of a column.

## Main results

* `FurtherTheory.GraphHQFT.exists_loneCoupon`: in a cylinder over a connected surface its parallel
  copy is joined to both ends off the graph.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {f : ℝ × ℝ × ℝ → W.W}

/-- The graph with one coupon, in the middle of a column, and no arcs. -/
def loneCoupon (hf : IsThick W univ f) : RibbonGraph W where
  arcs := 0
  coupons := 1
  legs _ _ := []
  arc := Fin.elim0
  coupon _ := f ∘ subBox 0 1 (3 / 7) (1 / 7)
  isThick_arc r := r.elim0
  isThick_coupon _ := isThick_middle hf
  arc_eq_coupon _ _ i := i.elim0
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r := r.elim0
  arc_coupon r := r.elim0
  end_notMem r := r.elim0

theorem support_loneCoupon (hf : IsThick W univ f) :
    (loneCoupon hf).support ⊆ f '' {p ∈ box | p.2.1 ∈ Ioo 0 1 ∧ p.2.2 = 0} := by
  rintro _ (h | h)
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
    have ht' : 3 / 7 + 1 / 7 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨_, ⟨mapsTo_middle ⟨hs, ht, by norm_num⟩, ht', rfl⟩, rfl⟩
  · exact (mem_iUnion.1 h).choose.elim0

/-- In a cylinder over a connected surface there is a coupon whose parallel copy is joined to the
points of both ends. -/
theorem exists_loneCoupon (M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2) [PathConnectedSpace M.M]
    (a : M.M) : ∃ f : ℝ × ℝ × ℝ → M.cylinderCobordism.toCobordism.W,
      ∃ hf : IsThick M.cylinderCobordism.toCobordism univ f, ∀ e : Icc (0 : ℝ) 1, e = ⊥ ∨ e = ⊤ →
        JoinedIn (loneCoupon hf).supportᶜ (M.slice e a)
          ((loneCoupon hf).copy (.inr (0 : Fin 1))) := by
  obtain ⟨f, hf, -, hs⟩ := exists_column M a Filter.univ_mem
  refine ⟨f, hf, fun e he => ?_⟩
  obtain ⟨m, -, hm⟩ := hs (1 / 2, e, 1)
  rw [projIcc_val] at hm
  have h₁ : range (M.slice e) ⊆ (loneCoupon hf).supportᶜ := by
    rintro _ ⟨m, rfl⟩ h
    obtain ⟨p, ⟨-, hp, -⟩, h⟩ := support_loneCoupon hf h
    obtain ⟨m', -, hm'⟩ := hs p
    have h' := (Prod.ext_iff.1 (congrArg Manifold.ProdOverHalfSpace.toProd (hm'.symm.trans h))).1
    have h'' : p.2.1 = e := (congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp))).symm.trans (congrArg Subtype.val h')
    rcases he with rfl | rfl
    exacts [hp.1.ne' h'', hp.2.ne h'']
  have h₂ : (fun t : ℝ => f (1 / 2, t, 1)) '' Icc 0 1 ⊆ (loneCoupon hf).supportᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    obtain ⟨p, ⟨hp, -, hz⟩, h⟩ := support_loneCoupon hf h
    have := hf.injOn_box hp ⟨by norm_num, ht, by norm_num⟩ h
    rw [this] at hz
    exact one_ne_zero hz
  have hc : ContinuousOn (fun t : ℝ => f (1 / 2, t, 1)) (Icc 0 1) := by
    obtain ⟨U, -, hU, hf, -⟩ := hf
    exact hf.continuousOn.comp (by fun_prop) fun t ht =>
      ⟨hU ⟨by norm_num, ht, by norm_num⟩, fun _ => ht.1, fun _ => ht.2⟩
  refine ((isPathConnected_range (M.continuous_slice e)).joinedIn _ ⟨a, rfl⟩ _ ⟨m, rfl⟩).mono h₁
    |>.trans (((((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image' hc).joinedIn _
      ⟨e, e.2, hm⟩ _ ⟨1 / 2, by norm_num, ?_⟩).mono h₂)
  change _ = f (subBox 0 1 (3 / 7) (1 / 7) (1 / 2, 1 / 2, 1))
  norm_num [subBox]

end FurtherTheory.GraphHQFT
