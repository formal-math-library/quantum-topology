/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.Topology.SimplyConnectedCover

/-!
# The loop around a marked point

An arc that ends on a surface has the same degree as the loop in this surface around its end.

## Main results

* `FurtherTheory.GraphHQFT.homotopic_trans_of_square`: the sides of a square of paths.
* `FurtherTheory.GraphHQFT.RibbonGraph.homotopic_meridian`: the meridian can be moved to an end.
* `FurtherTheory.GraphHQFT.GGraph.degree_of_end`: the degree along a track of an end.
-/

open Set Topology RibbonGraphB
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The sides of a square of paths are homotopic. -/
theorem homotopic_trans_of_square {Y : Type*} [TopologicalSpace Y] {u v u' v' : Y}
    {p : Path u v} {p' : Path u' v'} {q : Path u u'} {q' : Path v v'} (F : C(I × I, Y))
    (h₀ : ∀ s, F (0, s) = p s) (h₁ : ∀ s, F (1, s) = p' s) (h : ∀ t, F (t, 0) = q t)
    (h' : ∀ t, F (t, 1) = q' t) : (p.trans q').Homotopic (q.trans p') := by
  let H : (F.comp ⟨fun s => (0, s), by fun_prop⟩).Homotopy
      (F.comp ⟨fun s => (1, s), by fun_prop⟩) := ⟨F, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H Path.id
  have e : ∀ s, ((Path.id.map (map_continuous _)).trans (H.evalAt 1)) s = (p.trans q') s :=
    fun s => by
      simp only [Path.trans_apply]
      split_ifs
      exacts [h₀ _, h' _]
  have e' : ∀ s, ((H.evalAt 0).trans (Path.id.map (map_continuous _))) s = (q.trans p') s :=
    fun s => by
      simp only [Path.trans_apply]
      split_ifs
      exacts [h _, h₁ _]
  exact ⟨⟨⟨K.toContinuousMap, fun s => (K.apply_zero s).trans (e s),
    fun s => (K.apply_one s).trans (e' s)⟩, fun t s hs => (K.eq_fst t hs).trans (e s)⟩⟩

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The meridian of an arc is homotopic to the loop around one of its ends. -/
theorem homotopic_meridian {r : Fin Γ.arcs} {e : Bool}
    (m : Path (Γ.copyPoint (.inl r) (endPlace e)) (Γ.copyPoint (.inl r) (endPlace e)))
    (hm : ∀ s : I, (m s : W.W) = Γ.arc r
      (1 / 2 - Real.sin (2 * Real.pi * s) / 2, level e, Real.cos (2 * Real.pi * s))) :
    (m.trans (Γ.copyPath (.inl r) (endPlace e) centre)).Homotopic
      ((Γ.copyPath (.inl r) (endPlace e) centre).trans (Γ.meridian r)) := by
  let f : I × I → ℝ × ℝ × ℝ := fun p => (1 / 2 - Real.sin (2 * Real.pi * p.2) / 2,
    AffineMap.lineMap (level e) (1 / 2) (p.1 : ℝ), Real.cos (2 * Real.pi * p.2))
  have hl : ∀ t : I, t = 0 ∨ AffineMap.lineMap (level e) (1 / 2) (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      fun t => by
    refine or_iff_not_imp_left.2 fun ht => ?_
    have h₀ : 0 < (t : ℝ) := t.2.1.lt_of_ne' fun h => ht (Subtype.ext h)
    have h₁ := t.2.2
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    have hv : level e = 0 ∨ level e = 1 := by cases e <;> simp [level]
    rcases hv with hv | hv <;> rw [hv] <;> constructor <;> linarith
  have hb : ∀ p, f p ∈ box := fun p => by
    have h := meridian_mem_box p.2
    refine ⟨h.1, ?_, h.2.2⟩
    obtain h | h := hl p.1
    · simpa [f, h] using level_mem e
    · exact Ioo_subset_Icc_self h
  have hΓ : ∀ p, Γ.arc r (f p) ∈ Γ.supportᶜ := fun p => by
    obtain h | h := hl p.1
    · have h' : f p = (1 / 2 - Real.sin (2 * Real.pi * p.2) / 2, level e,
          Real.cos (2 * Real.pi * p.2)) := by simp [f, h]
      rw [h', ← hm]
      exact (m p.2).2
    · refine Γ.arc_notMem r (hb p) h fun h => ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : Real.sin (2 * Real.pi * p.2) = 0 := by simpa [f] using h₁
      have h₂ : Real.cos (2 * Real.pi * p.2) = 0 := h₂
      simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
  have hk : ∀ p : I × I, p.2 = 0 ∨ p.2 = 1 → Γ.arc r (f p) =
      Γ.copyPath (.inl r) (endPlace e) centre p.1 := by
    rintro ⟨t, s⟩ hs
    refine congrArg (Γ.arc r) ?_
    rcases hs with rfl | rfl <;> simp [f, AffineMap.lineMap_apply, endPlace, centre]
  refine homotopic_trans_of_square ⟨fun p => ⟨Γ.arc r (f p), hΓ p⟩,
    ((Γ.continuousOn_thick (.inl r)).comp_continuous (f := f) ?_ hb).subtype_mk _⟩
    (fun s => Subtype.ext ?_) (fun s => Subtype.ext ?_)
    (fun t => Subtype.ext (hk (t, 0) (.inl rfl))) fun t => Subtype.ext (hk (t, 1) (.inr rfl))
  · simp only [f, AffineMap.lineMap_apply]
    fun_prop
  · exact (congrArg (Γ.arc r) (by simp [f])).trans (hm s).symm
  · exact congrArg (Γ.arc r) (by simp [f])

end RibbonGraph

namespace GGraph

variable {X : Type*} [TopologicalSpace X] {x : X} {P : GGraph X x} {G : Type*} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- Along a track of one of its ends an arc has the degree of the loop around this end. -/
theorem degree_of_end {p : P.Point} {r : Fin P.graph.arcs} {e : Bool}
    (γ : Path p.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e)))
    (m : Path (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e))
      (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e)))
    (hm : ∀ s : I, (m s : P.space.W) = P.graph.arc r
      (1 / 2 - Real.sin (2 * Real.pi * s) / 2, level e, Real.cos (2 * Real.pi * s))) :
    degree φ (p := p) (r := r) (.mk (γ.trans (P.graph.copyPath _ _ RibbonGraph.centre))) =
      elem φ (p := p) (q := p) (.mk ((γ.trans m).trans γ.symm)) := by
  refine congrArg (elem φ (p := p) (q := p)) ?_
  have h := Path.Homotopic.Quotient.eq.2 (P.graph.homotopic_meridian m hm)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  rw [Path.Homotopic.Quotient.trans_assoc (.mk γ), ← h]
  simp only [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (P.graph.copyPath _ _ _))]
  simp

end GGraph

end FurtherTheory.GraphHQFT
