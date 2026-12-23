/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Lines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.FaceSide

/-!
# The tetrahedra on the two sides of the last triangle of a strip

The last triangle of a strip has an edge in the middle of the arc.  A tetrahedron with this triangle
is on the side of the strip that its sign gives.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.exists_side`
-/

open Set Filter Topology RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph

/-- The arcs without their ends are positive charts. -/
theorem RibbonGraph.exists_chart_arc {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (r : Fin Γ.arcs) :
    ∃ S : Set (ℝ × ℝ × ℝ), IsOpen S ∧ S ⊆ {p | p.1 ∈ Ioo 0 1 ∧ p.2.1 ∈ Ioo 0 1} ∧
      (∀ p ∈ box, p.1 ∈ Ioo (0 : ℝ) 1 → p.2.1 ∈ Ioo (0 : ℝ) 1 → p ∈ S) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Γ.arc r) S ∧ InjOn (Γ.arc r) S ∧
      ∀ p ∈ S, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation.toOrientation (Γ.arc r) p := by
  obtain ⟨U, hU, hbox, hs, hi, H⟩ := Γ.isThick_arc r
  set S : Set (ℝ × ℝ × ℝ) := U ∩ {p | p.1 ∈ Ioo 0 1 ∧ p.2.1 ∈ Ioo 0 1} with hS
  have hSU : S ⊆ U ∩ within {e | ∀ c top, (r, e) ∉ Γ.legs c top} := fun p hp =>
    ⟨hp.1, fun _ => hp.2.2.1.le, fun _ => hp.2.2.2.le⟩
  refine ⟨S, hU.inter ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage continuous_snd.fst)), inter_subset_right, fun p hp h h' =>
      ⟨hbox hp, h, h'⟩, hs.mono hSU, hi.mono hSU, fun p hp => ?_⟩
  obtain ⟨-, hb, ho⟩ := H p (hSU hp)
  refine preservesAt_swap_iff.1 (ho ?_)
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hb]
  rintro ⟨e, -, he⟩
  have := hp.2.2
  rw [he] at this
  cases e <;> simp [level] at this

/-- The last triangle of a row has an edge from the middle of the arc, in front of the graph or
behind it.  An edge in front, followed by the third corner, has the orientation of the triangle, and
an edge behind has the opposite one. -/
theorem RibbonGraph.Row.exists_perm {n : ℕ} {t : Fin n → Bool} (x : Row t) {j : Fin n}
    (hj : j.succ = Fin.last n) : ∃ (σ : Equiv.Perm (Fin 3)) (r : ℝ), 0 < r ∧
      x.corner j (σ 0) = (0, outward (t j)) ∧ x.corner j (σ 1) = (r, outward (t j)) ∧
        σ.sign = if t j then 1 else -1 := by
  have h₁ := x.line_lt j
  rw [hj, x.line_last] at h₁
  cases ht : t j <;> rw [ht] at h₁
  · refine ⟨.swap 0 1, _, h₁, ?_, ?_, by decide⟩ <;> simp [corner, ht, hj, x.line_last]
  · refine ⟨finRotate 3, _, h₁, ?_, ?_, by decide⟩ <;> simp [corner, ht, hj, x.line_last]

namespace PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : PlexusPresentation P}

/-- **The side of a tetrahedron at a strip**: near an inner point of its triangle at the middle of
the arc there are points of the open tetrahedron in the box of the arc, on the side of the strip
from which the triangle is seen. -/
theorem IsStripMap.exists_side {x : ∀ l, Row (Q.mark l)} {A : P.graph.StripMap}
    (hA : Q.IsStripMap x A) (t : Q.T.Simplex 3) (i : Fin 4) {l : P.graph.Leg}
    {j : Fin (Q.number l)} (hj : j.succ = Fin.last _) (h : t.face i = (Q.strip l j).1) :
    ∃ q : stdSimplex ℝ (Fin 3), (∀ j, 0 < q j) ∧
      ∃ᶠ y in 𝓝 (stdSimplex.map i.succAbove q), (∀ j, 0 < y j) ∧
        ∃ p ∈ box, P.graph.arc l.tip.1 p = t.toSingular y ∧
          0 < outward ((Q.side t i).2 != l.tip.2) * (p.1 - 1 / 2) := by
  obtain ⟨S, hS, hS', hbox, hf, hinj, hpos⟩ := P.graph.exists_chart_arc l.tip.1
  obtain ⟨σ, r, hr, h₀, h₁, hσ⟩ := (x l).exists_perm hj
  set z := Q.mark l j
  set α : stdSimplex ℝ (Fin 3) → ℝ × ℝ := fun q => A.map l.tip (∑ i, q i • (x l).corner j i) with hα
  have hm := (x l).sum_corner_mem j
  have hαm : ∀ q, α q ∈ stripBox := fun q => (A.bijOn _).mapsTo (hm q)
  have hαc : Continuous α := (A.continuousOn _).comp_continuous
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) hm
  -- the edge in front or behind
  have hedge : ∀ q : stdSimplex ℝ (Fin 3), q (σ 2) = 0 →
      ∑ i, q i • (x l).corner j i = (q (σ 1) * r, outward z) := fun q h => by
    have hs := q.2.2
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at hs ⊢
    have hs : q (σ 0) + q (σ 1) + q (σ 2) = 1 := hs
    rw [h] at hs ⊢
    rw [h₀, h₁]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination outward z * hs
  have hv : (stdSimplex.vertex (σ 0) : stdSimplex ℝ (Fin 3)) (σ 2) = 0 ∧
      (stdSimplex.vertex (σ 0) : stdSimplex ℝ (Fin 3)) (σ 1) = 0 := by
    simp [σ.injective.eq_iff]
  have hα₀ : α (stdSimplex.vertex (σ 0)) = (0, outward z) := by
    rw [hα]
    dsimp only
    rw [hedge _ hv.1, hv.2, zero_mul]
    exact A.map_corner l.tip false z
  obtain ⟨q, -, hq, hfreq⟩ := FieldTheoryResults.Orbifold.Dual.exists_frequently_toSingular Q.isOfClass
    Q.isFundamentalCycle t hS hf hinj hpos i σ (N := {q | (α q).1 < 1 / 2})
    (isOpen_lt (continuous_fst.comp hαc) continuous_const) (by
      rw [mem_ofPred_eq, hα₀]
      norm_num)
    (c := fun q => (AffineMap.lineMap (1 / 2) (level l.tip.2) (2 * (α q).1), (α q).2))
    (u := -outward l.tip.2) (ζ := outward z) (by cases z <;> simp [outward]) (fun q hq => by
      have hq : (α q).1 < 1 / 2 := hq
      have hlevel : ∀ s, AffineMap.lineMap (1 / 2) (level l.tip.2) (2 * s) =
          1 / 2 + outward l.tip.2 * s := fun s => by
        cases l.tip.2 <;> simp [AffineMap.lineMap_apply, level, outward] <;> ring
      have hIoo : 1 / 2 + outward l.tip.2 * (α q).1 ∈ Ioo (0 : ℝ) 1 := by
        have := (hαm q).1.1
        cases l.tip.2 <;> simp only [outward] <;> constructor <;> norm_num <;> linarith
      simp only [hlevel]
      refine ⟨hbox _ ⟨by norm_num, Ioo_subset_Icc_self hIoo, (hαm q).2⟩ (by norm_num) hIoo, ?_,
        abs_le.2 (hαm q).2, fun h => ?_⟩
      · rw [h, hA l j q true, block_zero_arm l true hq.le, hlevel]
      · have hq' := hedge q h
        have h₂ : (α q).2 = outward z := by
          have hm' := hm q
          rw [hq'] at hm'
          rw [hα]
          dsimp only
          rw [hq']
          exact (sides_of_corners (A.continuousOn _) (A.bijOn _) (A.map_corner _)).1 z _ hm'.1
        refine ⟨h₂, fun hne => ?_⟩
        rw [hα₀]
        have h₃ : 0 < (α q).1 := by
          refine lt_of_le_of_ne (hαm q).1.1 fun h₃ => hne ?_
          have h₄ := (A.bijOn l.tip).injOn (hm q) (hm (stdSimplex.vertex (σ 0)))
            ((Prod.ext h₃.symm h₂ : α q = _).trans hα₀.symm)
          rw [hq', hedge _ hv.1, hv.2, zero_mul] at h₄
          have h₅ : q (σ 1) = 0 := (mul_eq_zero.1 (congrArg Prod.fst h₄)).resolve_right hr.ne'
          have hs := q.2.2
          rw [← Equiv.sum_comp σ, Fin.sum_univ_three] at hs
          have hs : q (σ 0) + q (σ 1) + q (σ 2) = 1 := hs
          refine Subtype.ext (funext fun k => ?_)
          obtain ⟨k, rfl⟩ := σ.surjective k
          fin_cases k
          · rw [h, h₅, add_zero, add_zero] at hs
            exact Eq.trans (b := (1 : ℝ)) hs (by simp)
          · exact h₅.trans hv.2.symm
          · exact h.trans hv.1.symm
        cases l.tip.2 <;> simp only [outward] <;> norm_num <;> linarith)
  refine ⟨q, hq, hfreq.mono ?_⟩
  rintro y ⟨hy, p, hp, hp3, hpy, hsign⟩
  refine ⟨hy, p, ⟨Ioo_subset_Icc_self (hS' hp).1, Ioo_subset_Icc_self (hS' hp).2, abs_le.1 hp3.le⟩,
    hpy, hsign.trans_eq ?_⟩
  congr 1
  have h₂ : (σ.sign : ℤ) * outward z = 1 := by
    rw [hσ]
    cases z <;> simp [outward]
  have h₃ : outward ((Q.side t i).2 != l.tip.2) =
      (-1) ^ (i : ℕ) * ((Q.sign t : ℤ) : ℝ) * outward l.tip.2 := by
    have h₄ : (-1) ^ (i : ℕ) * ((Q.sign t : ℤ) : ℝ) =
        (((-1) ^ (i : ℕ) * Q.sign t : ℤˣ) : ℤ) := by push_cast; rfl
    rw [h₄]
    rcases Int.units_eq_one_or ((-1) ^ (i : ℕ) * Q.sign t) with h | h <;>
      cases l.tip.2 <;> simp [side, h, outward]
  rw [h₃]
  linear_combination (-1) ^ (i : ℕ) * ((Q.sign t : ℤ) : ℝ) * outward l.tip.2 * h₂

end PlexusPresentation

end FurtherTheory.GraphHQFT

end
