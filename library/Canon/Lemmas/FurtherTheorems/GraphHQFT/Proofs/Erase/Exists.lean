/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Cutting
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut

/-!
# Inserted coupons can be erased

A graph with cut arcs refines an upright graph each of whose arcs meets a coupon.  Then every
inserted coupon can be erased.

## Main results

* `FurtherTheorems.GraphHQFT.UprightCobordism.Cutting.exists_isErasable`
-/

open Set RibbonGraphB CategoryTheory TensorCat
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Legs

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2}

variable {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W} (F : Γ'.Refinement Γ j)
  {c : Γ'.Coupon} (hc : c ∉ range F.coupon)

include F hc in
/-- The arcs above and below an inserted coupon are different. -/
theorem UprightGraph.Refinement.leg_inserted_ne (i : Fin (Γ'.size c)) :
    Γ'.leg true ⟨c, i⟩ ≠ Γ'.leg false ⟨c, i⟩ := by
  intro h
  obtain ⟨θ, hθ⟩ := F.exists_middle hc i
  have h₀ := F.height_middle hc hθ false i rfl
  have h₁ := F.height_middle hc hθ true i (F.arc_inserted c hc i i)
  rw [h] at h₁
  set r := Γ'.leg false ⟨c, i⟩
  have hm : ∀ e, F.height r (unitLevel e) ∈ range θ := fun e => by
    cases e
    exacts [⟨_, h₁.symm⟩, ⟨_, h₀.symm⟩]
  have key : ∀ e e', ¬F.height r (unitLevel e) < F.height r (unitLevel e') := fun e e' hab => by
    obtain ⟨m, ha, hb⟩ := exists_between hab
    obtain ⟨t, ht⟩ := (isPreconnected_range (F.height r).continuous).Icc_subset
      (mem_range_self _) (mem_range_self _) ⟨ha.le, hb.le⟩
    obtain ⟨t', ht'⟩ := (isPreconnected_range θ.continuous).Icc_subset (hm e) (hm e') ⟨ha.le, hb.le⟩
    have h := F.front_eq r t
    rw [ht, ← ht', ← hθ] at h
    obtain ⟨top, -, -, h'⟩ := Γ'.arc_coupon r c _ ⟨by norm_num, t.2, by norm_num⟩ _
      ⟨by norm_num [unitHalf], t'.2, by norm_num⟩ h
    obtain rfl : t = unitLevel !top := Subtype.ext h'
    cases top <;> cases e <;> cases e' <;> simp_all
  have h := (F.front_eq r (unitLevel true)).trans ((congrArg (fun t => j (Γ.front _ t))
    (le_antisymm (not_lt.1 (key false true)) (not_lt.1 (key true false)))).trans
      (F.front_eq r (unitLevel false)).symm)
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((Γ'.isThick_arc r).injOn_box
    ⟨by norm_num, level_mem true, by norm_num⟩ ⟨by norm_num, level_mem false, by norm_num⟩ h)
  exact one_ne_zero this

end Legs

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

/-- The end of an arc at a marked point is free. -/
theorem UprightCobordism.arcAt_notMem (P : UprightCobordism M N) (i : Marks M N) :
    P.arcAt i ∉ range (P.graph.leg !markEnd i) :=
  (P.graph.arc_level_mem_boundary_iff _ _ mid_mem_unitTile).1
    (P.tile_eq i _ mid_mem_unitTile ▸ P.range_place ▸ mem_range_self _)

/-- **An inserted coupon can be erased** if each arc of the upright graph meets a coupon. -/
theorem UprightCobordism.Cutting.exists_isErasable {P : UprightCobordism M N}
    (hP : P.graph.IsTied) (D : P.Cutting) {c : Fin D.graph.coupons}
    (hc : c ∉ range D.refines.coupon) : ∃ e, D.graph.IsErasable c e := by
  have hs := D.refines.size_inserted c hc
  have hne := D.refines.leg_inserted_ne hc ⟨0, D.graph.size_pos c⟩
  by_contra! H
  have hcut : ∀ e, cond e (D.graph.above c) (D.graph.first c) ∈ D.graph.cut := fun e =>
    by_contra fun he => H e ⟨hs, fun ha => hne (D.graph.strand_eq_iff.2
      ⟨ha.trans (D.graph.strand_eq_iff.1 rfl).1, fun h' => (he ?_).elim⟩), he⟩
  · obtain ⟨h₀, h₀'⟩ := D.graph.strand_eq_iff.1
      (rfl : D.graph.strand (D.graph.first c) false = D.graph.legStrand false (D.graph.first c))
    obtain ⟨h₁, h₁'⟩ := D.graph.strand_eq_iff.1
      (rfl : D.graph.strand (D.graph.above c) true = D.graph.legStrand true (D.graph.first c))
    obtain ⟨i₀, hi₀, e₀⟩ := D.exists_mark _ (h₀ ▸ hcut false)
    obtain ⟨i₁, hi₁, e₁⟩ := D.exists_mark _ (h₁ ▸ hcut true)
    have n₀ := P.arcAt_notMem i₀
    have n₁ := P.arcAt_notMem i₁
    rw [e₀, ← h₀' (hcut false)] at n₀
    rw [e₁, ← h₁' (hcut true), hi₁.trans ((D.refines.arc_inserted c hc _ _).trans hi₀.symm)] at n₁
    obtain ⟨top, h⟩ := hP (P.arcAt i₀)
    cases top
    exacts [n₁ h, n₀ h]
  · cases e
    exacts [ha ▸ h', h']

end FurtherTheorems.GraphHQFT

end
