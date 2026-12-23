/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Glued
import Canon.Lemmas.FundamentalGroup.OpenCover

/-!
# Paths that are moved along ways

A map moves points along given ways.  A path is carried along if its image is, up to homotopy, the
path between the ways of its ends.  If two sides of a triangle are carried along, so is the third.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsCarriedAlong`

## Main results

* `FurtherTheorems.GraphHQFT.equivalence_isCarriedAlong`: the sides of a triangle.
-/

open Set Topology
open DefectTQFT.TetraSystem (edgeCurve)
open Path.Homotopic.Quotient (mk)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {S : Type*} [TopologicalSpace S] {h : C(S, S)} (τ : ∀ q, Path q (h q))

/-- A path whose image is the path between the ways of its ends. -/
def IsCarriedAlong {a b : S} (p : Path a b) : Prop :=
  (p.trans (τ b)).Homotopic ((τ a).trans (p.map h.continuous))

variable {τ} {a b c : S}

theorem isCarriedAlong_iff {p : Path a b} : IsCarriedAlong τ p ↔
    (mk p).trans (mk (τ b)) = (mk (τ a)).trans (mk (p.map h.continuous)) :=
  Path.Homotopic.Quotient.eq.symm

theorem IsCarriedAlong.of_homotopic {p p' : Path a b} (hp : IsCarriedAlong τ p)
    (e : p.Homotopic p') : IsCarriedAlong τ p' := by
  rw [isCarriedAlong_iff] at hp ⊢
  rw [← Path.Homotopic.Quotient.eq.2 e, hp, Path.Homotopic.Quotient.eq.2 (e.map h)]

theorem IsCarriedAlong.refl (a : S) : IsCarriedAlong τ (.refl a) :=
  (Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _).symm

theorem IsCarriedAlong.symm {p : Path a b} (hp : IsCarriedAlong τ p) : IsCarriedAlong τ p.symm := by
  rw [isCarriedAlong_iff] at hp ⊢
  have e := congrArg (fun r => (mk p).symm.trans (r.trans (mk (p.map h.continuous)).symm)) hp
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at e
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at e
  rw [← Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, e]

theorem IsCarriedAlong.trans {p : Path a b} {q : Path b c} (hp : IsCarriedAlong τ p)
    (hq : IsCarriedAlong τ q) : IsCarriedAlong τ (p.trans q) := by
  rw [isCarriedAlong_iff] at hp hq ⊢
  rw [Path.map_trans]
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.trans_assoc, hq, ← Path.Homotopic.Quotient.trans_assoc, hp,
    Path.Homotopic.Quotient.trans_assoc]

/-- The same path between other names of its ends. -/
theorem IsCarriedAlong.congr {a' b' : S} {p : Path a b} (hp : IsCarriedAlong τ p) {p' : Path a' b'}
    (e : ∀ t, p' t = p t) : IsCarriedAlong τ p' := by
  obtain rfl : a' = a := by simpa using e 0
  obtain rfl : b' = b := by simpa using e 1
  obtain rfl : p' = p := Path.ext (funext e)
  exact hp

/-- **A path in a simply connected part** with its image and the ways of its ends. -/
theorem IsCarriedAlong.of_isSimplyConnected {Y : Type*} [TopologicalSpace Y] {i : S → Y}
    (hi : IsEmbedding i) {D : Set Y} (hD : D ⊆ range i) (hs : IsSimplyConnected D) {p : Path a b}
    (hp : ∀ t, i (p t) ∈ D ∧ i (h (p t)) ∈ D) (hτ : ∀ t, i (τ a t) ∈ D ∧ i (τ b t) ∈ D) :
    IsCarriedAlong τ p := by
  have hs' : IsSimplyConnected (i ⁻¹' D) := by
    rwa [← hi.isSimplyConnected_image, image_preimage_eq_of_subset hD]
  refine .of_forall_mem_of_isSimplyConnected hs' _ _ (fun t => ?_) fun t => ?_ <;>
    rw [Path.trans_apply] <;> split_ifs
  exacts [(hp _).1, (hτ _).2, (hτ _).1, (hp _).2]

/-- **The sides of a triangle**: if two of them are carried along, so is the third. -/
theorem equivalence_isCarriedAlong (f : C(stdSimplex ℝ (Fin 3), S)) :
    Equivalence fun l l' : Fin 3 => IsCarriedAlong τ ((edgeCurve l l').map f.continuous) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  have key {l l' : Fin 3} (p : Path (stdSimplex.vertex (S := ℝ) l) (stdSimplex.vertex l')) :
      (p.map f.continuous).Homotopic ((edgeCurve l l').map f.continuous) :=
    (SimplyConnectedSpace.paths_homotopic p _).map f
  refine ⟨fun l => ?_, fun h => h.symm.of_homotopic ?_, fun h h' => (h.trans h').of_homotopic ?_⟩
  · exact (IsCarriedAlong.refl _).of_homotopic (key (.refl _))
  · exact key (edgeCurve _ _).symm
  · exact (Path.map_trans _ _ f.continuous) ▸ key ((edgeCurve _ _).trans (edgeCurve _ _))

end FurtherTheorems.GraphHQFT

end
