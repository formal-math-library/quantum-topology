/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Refinements without new coupons

An upright graph with cut arcs refines another one without new coupons, seen through a
diffeomorphism.  Then the other graph is embedded onto it.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.part`: the other graph as a part.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.embedding`: the embedding.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.isWhole_embedding`: it is onto.
-/

open Function Set AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open RibbonGraphB (level)
open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- **Where a box of an arc meets the boundary**: at the end of a cut arc. -/
theorem arc_mem_boundary_iff (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.arc a e p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ a ∈ Γ.cut ∧ p.2.1 = level e := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  rw [D.mem_boundary _ ⟨D.box_subset hp, box_subset_within _ hp⟩]
  exact ⟨fun ⟨i, ⟨ha, hi⟩, h⟩ => ⟨ha, hi ▸ h⟩, fun ⟨ha, h⟩ => ⟨e, ⟨ha, rfl⟩, h⟩⟩

theorem arc_congr {a : Γ.Arc} (ha : a ∉ Γ.cut) : ∀ e e', Γ.arc a e = Γ.arc a e'
  | false, false | true, true => rfl
  | false, true => Γ.arc_eq a ha
  | true, false => (Γ.arc_eq a ha).symm

theorem legStrand_fst (a : Γ.Arc) (top : Bool) :
    (Γ.legStrand top a).1.1 = cond top (Γ.perm.symm a) a := by
  cases top <;> exact Γ.strand_fst _ _

/-- A strand is attached at its foot. -/
theorem legStrand_foot (a : Γ.Arc) (e : Bool) : Γ.legStrand e (Γ.foot a e) = Γ.strand a e := by
  cases e
  · rfl
  · exact congrArg (Γ.strand · true) (Γ.perm.symm_apply_apply a)

/-- The foot of an arc is on its coupon. -/
theorem arc_level (a : Γ.Arc) (e : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : Γ.arc a e (s, level (!e), z) = Γ.coupon (Γ.foot a e).1
      (portPlace (Γ.size (Γ.foot a e).1) (Γ.foot a e).2 s, level e, z) := by
  obtain ⟨δ, hδ, H⟩ := Γ.arc_foot a e
  simpa using H s hs z hz 0 (by simpa using hδ)

end CutGraph

namespace UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W}
  {f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} (R : Δ.toUpright.Refinement Γ.toUpright f)

/-- The slot of a coupon in the refinement. -/
def slot (a : Γ.Arc) : Δ.Arc :=
  ⟨R.coupon a.1, a.2.cast (R.size_eq a.1).symm⟩

theorem arc_legStrand (top : Bool) (a : Γ.Arc) :
    R.arc (Δ.legStrand top (R.slot a)) = Γ.legStrand top a :=
  R.arc_leg top a.1 _

variable (hR : Surjective R.coupon)

include hR

theorem exists_slot_eq (b : Δ.Arc) : ∃ a, R.slot a = b := by
  obtain ⟨c, i⟩ := b
  obtain ⟨c, rfl⟩ := hR c
  exact ⟨⟨c, i.cast (R.size_eq c)⟩, rfl⟩

/-- Cut strands run on cut strands, and uncut ones on uncut ones. -/
theorem mem_cut_arc_iff {r : Δ.Strand} : (R.arc r).1.1 ∈ Γ.cut ↔ r.1.1 ∈ Δ.cut := by
  constructor
  · intro h
    by_contra hr
    obtain ⟨b, hb⟩ := (Δ.exists_legStrand_iff (e := (R.arc r).1.2)).2 fun h' => (hr h').elim
    obtain ⟨a, rfl⟩ := R.exists_slot_eq hR b
    have ha := (R.arc_legStrand _ a).symm.trans (congrArg R.arc hb)
    exact Γ.exists_legStrand_iff.1 ⟨a, ha⟩ h rfl
  · intro hr
    have hb : ((1 / 2 : ℝ), level r.1.2, (0 : ℝ)) ∈ box :=
      ⟨by norm_num, level_mem _, by norm_num⟩
    obtain ⟨t, ht, h⟩ := R.arc_eq r _ hb
    have h₁ : f (Γ.thick (R.arc r) (1 / 2, t, 0)) ∈ (𝓡∂ (2 + 1)).boundary W.W :=
      h ▸ (Δ.arc_mem_boundary_iff _ _ hb).2 ⟨hr, rfl⟩
    have h₂ := (f.isLocalDiffeomorph.preimage_boundary (by simp)).subset h₁
    exact ((Γ.arc_mem_boundary_iff _ _ ⟨by norm_num, ht, by norm_num⟩).1 h₂).1

theorem slot_mem_cut_iff {a : Γ.Arc} : R.slot a ∈ Δ.cut ↔ a ∈ Γ.cut := by
  have h := R.mem_cut_arc_iff hR (r := Δ.legStrand false (R.slot a))
  rw [R.arc_legStrand, Γ.legStrand_fst, Δ.legStrand_fst] at h
  exact h.symm

/-- **The graph as a part of a refinement without new coupons.** -/
def part : Γ.Part Δ where
  coupon := R.coupon
  size_eq c := (R.size_eq c).symm
  notMem_cut a ha := mt (R.slot_mem_cut_iff hR).1 ha
  perm_eq a ha := by
    obtain ⟨b, hb⟩ := R.exists_slot_eq hR (Δ.perm (R.slot a))
    have h : Δ.legStrand true (R.slot b) = Δ.legStrand false (R.slot a) := by
      have e : Δ.perm.symm (R.slot b) = R.slot a := Δ.perm.symm_apply_eq.2 hb
      refine Δ.strand_eq_iff.2 ⟨e.trans (Δ.strand_fst _ _).symm, fun h => ?_⟩
      exact (ha ((R.slot_mem_cut_iff hR).1 (e ▸ h))).elim
    have h' := (R.arc_legStrand true b).symm.trans ((congrArg R.arc h).trans (R.arc_legStrand _ a))
    have h'' := congrArg (fun r : Γ.Strand => r.1.1) h'
    rw [Γ.legStrand_fst, Γ.legStrand_fst] at h''
    exact hb.symm.trans (congrArg R.slot ((Γ.perm.symm_apply_eq).1 h''))

/-- The strand of the refinement with the half of an arc runs on that of the half. -/
theorem arc_strand (a : Γ.Arc) (e : Bool) :
    R.arc (Δ.strand ((R.part hR).arc a e) e) = Γ.strand a e := by
  rw [← Δ.legStrand_foot, (R.part hR).foot_arc, ← Γ.legStrand_foot]
  exact R.arc_legStrand e _

theorem arc_mem_cut_iff {a : Γ.Arc} {e : Bool} : (R.part hR).arc a e ∈ Δ.cut ↔ a ∈ Γ.cut := by
  have h := R.mem_cut_arc_iff hR (r := Δ.strand ((R.part hR).arc a e) e)
  rw [R.arc_strand, Γ.strand_fst, Δ.strand_fst] at h
  exact h.symm

/-- A half of an arc of the refinement runs on the half of the arc. -/
theorem exists_arc_eq_arc (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, Δ.arc ((R.part hR).arc a e) e p = f (Γ.arc a e (p.1, t, p.2.2)) := by
  obtain ⟨t, ht, h⟩ := R.arc_eq (Δ.strand ((R.part hR).arc a e) e) p hp
  rw [R.arc_strand] at h
  exact ⟨t, ht, (congrFun (Δ.thick_strand _ _).symm p).trans
    (h.trans (congrArg f (congrFun (Γ.thick_strand a e) _)))⟩

/-- Both have the same ends on the boundary. -/
theorem arc_tile (a : Γ.Arc) (e : Bool) (ha : a ∈ Γ.cut) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    Δ.arc ((R.part hR).arc a e) e (s, level e, z) = f (Γ.arc a e (s, level e, z)) := by
  have hb : (s, level e, z) ∈ box := ⟨hs, level_mem _, hz⟩
  obtain ⟨t, ht, h⟩ := R.exists_arc_eq_arc hR a e hb
  have h₁ : f (Γ.arc a e (s, t, z)) ∈ (𝓡∂ (2 + 1)).boundary W.W :=
    h ▸ (Δ.arc_mem_boundary_iff _ _ hb).2 ⟨(R.arc_mem_cut_iff hR).2 ha, rfl⟩
  have h₂ := (f.isLocalDiffeomorph.preimage_boundary (by simp)).subset h₁
  obtain rfl : t = level e := ((Γ.arc_mem_boundary_iff a e ⟨hs, ht, hz⟩).1 h₂).2
  exact h

/-- Both have the same feet. -/
theorem arc_foot (a : Γ.Arc) (e : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    Δ.arc ((R.part hR).arc a e) e (s, level (!e), z) = f (Γ.arc a e (s, level (!e), z)) := by
  have hp : (portPlace (Γ.size (Γ.foot a e).1) (Γ.foot a e).2 s, level e, z) ∈ box :=
    ⟨portPlace_mem _ hs, level_mem e, hz⟩
  rw [Γ.arc_level a e hs hz, Δ.arc_level _ e hs hz, (R.part hR).foot_arc]
  refine Eq.trans ?_ (R.coupon_eq (Γ.foot a e).1 hp)
  simp only [CutGraph.Part.slot, portPlace, Fin.val_cast, ← (R.part hR).size_eq]
  rfl

/-- Both have the same ends. -/
theorem arc_end (a : Γ.Arc) (e i : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    Δ.arc ((R.part hR).arc a e) e (s, level i, z) = f (Γ.arc a e (s, level i, z)) := by
  by_cases he : e = !i
  · have := R.arc_foot hR a e hs hz
    rwa [he, Bool.not_not, ← he] at this
  obtain rfl : e = i := Bool.ne_not.1 he
  by_cases ha : a ∈ Γ.cut
  · exact R.arc_tile hR a e ha hs hz
  · have h := R.arc_foot hR a (!e) hs hz
    have he : (R.part hR).arc a (!e) = (R.part hR).arc a e := by
      rw [(R.part hR).arc_of_notMem ha, (R.part hR).arc_of_notMem ha]
    rwa [Bool.not_not, he, Γ.arc_congr ha (!e) e,
      Δ.arc_congr (mt (R.arc_mem_cut_iff hR).1 ha) (!e) e] at h

/-- **The embedding of the graph onto its refinement.** -/
def embedding (hf : V.orientation.IsPreserving W.orientation f) : CutGraph.Embedding Γ Δ where
  toPart := R.part hR
  map := ⟨f, f.continuous⟩
  injective_map := f.injective
  isLocalCycleAt v hv c hc := by
    exact hc.push finrank_euclideanSpace_fin ⟨f, f.continuous⟩ hv
      ((f.isLocalDiffeomorph.preimage_interior (by simp)).superset hv)
      ((f.contMDiff v).mdifferentiableAt (by simp))
      ((V.orientation.preservesAt_toOrientation_iff W.orientation v).2 (hf v))
      fun y hy => f.injective hy
  map_coupon c p hp := (R.coupon_eq c hp).symm
  exists_map_arc a e p hp := by
    obtain ⟨t, ht, h⟩ := exists_eq_of_line (j := f ∘ Γ.arc a e)
      (f.continuous.comp_continuousOn (Γ.continuousOn_arc a e))
      (f.injective.comp_injOn (Γ.injOn_arc a e)) (Δ.continuousOn_arc _ e)
      (fun p hp => R.exists_arc_eq_arc hR a e hp) (by
        rintro ⟨s, t, z⟩ hp (rfl | rfl)
        exacts [R.arc_end hR a e false hp.1 hp.2.2, R.arc_end hR a e true hp.1 hp.2.2]) hp
    exact ⟨t, ht, h.symm⟩
  map_tile a e ha s hs z hz := (R.arc_tile hR a e ((R.arc_mem_cut_iff hR).1 ha) hs hz).symm

theorem isWhole_embedding (hf : V.orientation.IsPreserving W.orientation f) :
    (R.embedding hR hf).IsWhole where
  surjective_map := f.surjective
  bijective_coupon := ⟨R.injective_coupon, hR⟩
  mem_cut _ ha _ := (R.arc_mem_cut_iff hR).2 ha

end UprightGraph.Refinement

end FurtherTheorems.GraphHQFT

end
