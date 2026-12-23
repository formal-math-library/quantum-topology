/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Divisor

/-!
# A line bundle without cohomology

A smooth projective curve over `ℂ` with a rational point `x` is covered by two affine charts, the
first of which is the complement of `x`, such that a line bundle without cohomology is trivial on
the second: the line bundle of a divisor without cohomology, and the charts of a rational function
with its only pole at `x` and zeros on the divisor.

## Main results

* `BasicBundle.Theta.exists_twoChartCover_line`: the cover and the line bundle.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicSet TopologicalSpace
open ClassicalLanglands ClassicalLanglands.CurveBridge StackVerlinde.Bridge
open ClassicalLanglands.Picard (TwoChartCover exists_twoChartCover_regular_iff)

namespace CurveField

/-- If some function has its only pole at a place, then so has one with zeros at given other
places. -/
theorem exists_pole_zeros {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
    [IsCurveField k K] {x : Place k K} {f : K} (hx : f ∉ x.ring)
    (hf : ∀ y : Place k K, y ≠ x → f ∈ y.ring) (s : Finset (Place k K)) (hs : x ∉ s) :
    ∃ g : K, g ∉ x.ring ∧ (∀ y : Place k K, y ≠ x → g ∈ y.ring) ∧ ∀ y ∈ s, g⁻¹ ∉ y.ring := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hx, hf, by simp⟩
  | insert y s hy ih =>
    obtain ⟨g, hgx, hg, hgs⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have hyx : y ≠ x := fun h => hs (h ▸ Finset.mem_insert_self y s)
    have hg0 : g ≠ 0 := fun h => hgx (h ▸ zero_mem _)
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos (k := k) y (hg y hyx)
    have hga : g ≠ algebraMap k K a := fun h => hgx (h ▸ x.algebraMap_mem a)
    have hga0 := sub_ne_zero.2 hga
    have hord (z : Place k K) : (g * (g - algebraMap k K a))⁻¹ ∈ z.ring ↔
        ord z g + ord z (g - algebraMap k K a) ≤ 0 := by
      rw [mem_ring_iff _ (inv_ne_zero (mul_ne_zero hg0 hga0)), ord_inv, ord_mul _ hg0 hga0]
      omega
    refine ⟨g * (g - algebraMap k K a), fun h => hgx ?_,
      fun z hz => mul_mem (hg z hz) (sub_mem (hg z hz) (z.algebraMap_mem a)), fun z hz h => ?_⟩
    · have hinv := (x.ring.mem_or_inv_mem g).resolve_left hgx
      have := add_mem (mul_mem hinv h) (x.algebraMap_mem a)
      rwa [inv_mul_cancel_left₀ hg0, sub_add_cancel] at this
    · rw [hord] at h
      have hz0 : 0 ≤ ord z g ∧ 0 ≤ ord z (g - algebraMap k K a) := by
        have hzx : z ≠ x := fun h => hs (h ▸ hz)
        exact ⟨(mem_ring_iff _ hg0).1 (hg z hzx),
          (mem_ring_iff _ hga0).1 (sub_mem (hg z hzx) (z.algebraMap_mem a))⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · have := ha.resolve_left hga
        omega
      · have := hgs z hz
        rw [mem_ring_iff _ (inv_ne_zero hg0), ord_inv] at this
        omega

end CurveField

namespace BasicBundle.Theta

open CurveField

/-- **A line bundle without cohomology**, trivial on the second chart. -/
theorem exists_twoChartCover_line {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    ∃ (C : TwoChartCover X.hom) (L : X.left.Modules) (l : Γ(L, C.U₁)), C.U₀ = puncture x ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 L ∧ Scheme.Modules.IsGenerator L l ∧
      ∀ s : Γ(L, C.U₀ ⊓ C.U₁), ∃! c : Γ(L, C.U₀) × Γ(L, C.U₁),
        L.res inf_le_left c.1 + L.res inf_le_right c.2 = s := by
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  let p : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  obtain ⟨D, hDx, hD⟩ := exists_divisor_existsUnique (toPlace X.hom p)
  obtain ⟨f, hfx, hf⟩ := CurveField.Complex.exists_pole_only_at (ratPlace x)
  obtain ⟨g, hgx, hg, hgD⟩ := exists_pole_zeros (x := toPlace X.hom p) (f := f) hfx hf D.support
    (by rwa [Finsupp.notMem_support_iff])
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff X.hom
    (IsAffineSet.transcendental_of_notMem hgx)
  have hgen {U : X.left.Opens} (h : Nonempty U) : genericPoint X.left ∈ U :=
    ((genericPoint_spec X.left).mem_open_set_iff U.2).2 (by simpa using h.elim fun w => ⟨w.1, w.2⟩)
  have hη := hgen C.nonempty_inf
  -- the complement of the first chart is the point
  have hp (y : closedPoints X.left) : y.1 ∈ C.U₀ ↔ y ≠ p :=
    (hC₀ y).trans ⟨fun h e => hgx (e ▸ h), fun h => hg _ fun e => h (toPlace_injective X.hom e)⟩
  have hU₀ : C.U₀ = puncture x := Opens.ext <| Set.ext fun y => by
    change y ∈ C.U₀ ↔ y ≠ p.1
    rcases eq_genericPoint_or_isClosed X.hom y with rfl | hy
    · exact iff_of_true hη.1 fun h => (hp p).1 (h ▸ hη.1) rfl
    · exact (hp ⟨y, hy⟩).trans (not_congr Subtype.ext_iff)
  -- the second chart does not meet the divisor
  have hlat (y : closedPoints X.left) (hy : y.1 ∈ C.U₁) (c : X.left.functionField) :
      c ∈ divisorLattice D (toPlace X.hom y) ↔ c ∈ (toPlace X.hom y).ring := by
    have : D (toPlace X.hom y) = 0 := Finsupp.notMem_support_iff.1 fun h => hgD _ h ((hC₁ y).1 hy)
    rw [divisorLattice, this, neg_zero, ordGE_zero, mem_regular]
  let l := divisorSection X.hom D C.U₁ 1 fun y hy => (hlat y hy 1).2 (one_mem _)
  refine ⟨C, (divisorFamily X.hom D).sheaf, l, hU₀, HasLineFrames.isLocallyFreeOfRank fun y => ?_,
    Scheme.Modules.isGenerator_iff_isFrame.2 ?_, fun s => ?_⟩
  · obtain ⟨U, c, hc, hy, -, -, h⟩ := exists_isFrame_divisorSection X.hom D y
    exact ⟨U, hy, _, h⟩
  · refine isFrame_divisorSection X.hom D one_ne_zero (fun y hy => ?_) _
    rw [ord_one, Finsupp.notMem_support_iff.1 fun h => hgD _ h ((hC₁ y).1 hy), neg_zero]
  · let η : ↑(C.U₀ ⊓ C.U₁) := ⟨_, hη⟩
    have hs := (show (divisorFamily X.hom D).sections (C.U₀ ⊓ C.U₁) from s).2
    obtain ⟨c, ⟨hc, hcp⟩, huniq⟩ := hD (divisorValue X.hom D s η)
    refine ⟨(divisorSection X.hom D C.U₀ c fun y hy => hc _ fun h =>
        (hp y).1 hy (toPlace_injective X.hom h),
      divisorSection X.hom D C.U₁ (divisorValue X.hom D s η - c) fun y hy => ?_), ?_, ?_⟩
    · rw [hlat y hy]
      by_cases hyp : y = p
      · exact hyp ▸ hcp
      · have h := hs.2 y ⟨(hp y).2 hyp, hy⟩
        rw [hs.1 _ η] at h
        exact sub_mem ((hlat y hy _).1 h)
          ((hlat y hy _).1 (hc _ fun h => hyp (toPlace_injective X.hom h)))
    · exact Subtype.ext (funext fun y => (add_sub_cancel c _).trans (hs.1 η y))
    · rintro ⟨a, b⟩ hab
      have ha := (show (divisorFamily X.hom D).sections C.U₀ from a).2
      have hb := (show (divisorFamily X.hom D).sections C.U₁ from b).2
      have hsum : divisorValue X.hom D a ⟨_, hη.1⟩ + divisorValue X.hom D b ⟨_, hη.2⟩ =
          divisorValue X.hom D s η := congrArg (fun s => divisorValue X.hom D s η) hab
      have hac : divisorValue X.hom D a ⟨_, hη.1⟩ = c := huniq _ ⟨fun y hy => ?_, ?_⟩
      · rw [hac] at hsum
        exact Prod.ext (Subtype.ext (funext fun y => (ha.1 y ⟨_, hη.1⟩).trans hac))
          (Subtype.ext (funext fun y => (hb.1 y ⟨_, hη.2⟩).trans (eq_sub_of_add_eq' hsum)))
      · obtain ⟨y, rfl⟩ := toPlace_surjective X.hom y
        have h := ha.2 y ((hp y).2 fun h => hy (h ▸ rfl))
        rwa [ha.1 _ ⟨_, hη.1⟩] at h
      · have hp₁ : p.1 ∈ C.U₁ := (Opens.mem_sup.1
          (C.sup_eq_top.ge (Opens.mem_top p.1))).resolve_left fun h => (hp p).1 h rfl
        have h := hb.2 p hp₁
        rw [hb.1 _ ⟨_, hη.2⟩] at h
        rw [← hsum, add_sub_cancel_left]
        exact (hlat p hp₁ _).1 h

end BasicBundle.Theta
