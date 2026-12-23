/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Union

/-!
# Marked points of parts of coloured surfaces

The marked points of a part of a coloured surface are marked points of the surface, and the images
in the target of the chosen tracks are the same.  The marked points of a disjoint union are those of
the two parts.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.IsPart.mark`: a marked point of a part in the surface.
* `FurtherTheorems.GraphHQFT.LabelledSurface.DisjointUnion.place`: the two parts of a disjoint union.
* `FurtherTheorems.GraphHQFT.LabelledSurface.DisjointUnion.marks`: its marked points.

## Main results

* `FurtherTheorems.GraphHQFT.LabelledSurface.IsPart.image_track_heq`: the images of the chosen tracks.
* `FurtherTheorems.GraphHQFT.LabelledSurface.DisjointUnion.exists_equiv`: the marked points of a
  disjoint union, with their signs, colours and degrees.
-/

open Set Function CategoryTheory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Paths with the same points have the same class. -/
theorem mk_heq {y y' z z' : X} {p : Path y z} {p' : Path y' z'} (h : ∀ s, p s = p' s) :
    Path.Homotopic.Quotient.mk p ≍ Path.Homotopic.Quotient.mk p' := by
  obtain rfl : y = y' := by simpa using h 0
  obtain rfl : z = z' := by simpa using h 1
  rw [Path.ext (funext h)]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

namespace LabelledSurface

open TiledSurface (centre_mem degree degree_eq_of_carries)

namespace IsPart

variable {i : M.M → L.M} (H : M.IsPart L i)

/-- A marked point of a part, in the surface. -/
def mark (a : Fin M.marks) : Fin L.marks :=
  (H.2.2 a).choose

include H

theorem tile_mark (a : Fin M.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    L.tile (H.mark a) q = i (M.tile a q) :=
  (H.2.2 a).choose_spec.1 hq

theorem sign_mark (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ i) (hi : Injective i)
    (ho : M.orientation.IsPreserving L.orientation i) (a : Fin M.marks) :
    L.sign (H.mark a) = M.sign a :=
  (L.isTile (H.mark a)).eq_sign ((M.isTile a).comp hs hi ho) (H.2.2 a).choose_spec.1

/-- The chosen tracks are given by the same path. -/
theorem carries_track (a : Fin M.marks) : Carries i (M.track a).2 (L.track (H.mark a)).2 :=
  (H.2.2 a).choose_spec.2.1

theorem colour_mark (a : Fin M.marks) : L.colour (H.mark a) = M.colour a :=
  (H.2.2 a).choose_spec.2.2

theorem degree_mark (a : Fin M.marks) :
    degree φ (L.track (H.mark a)).2 = degree φ (M.track a).2 :=
  degree_eq_of_carries φ H.1 (fun _ => H.tile_mark a) (H.carries_track a)

theorem eq_mark {a : Fin M.marks} {b : Fin L.marks}
    (h : L.tile b (1 / 2, 0) = i (M.tile a (1 / 2, 0))) : b = H.mark a :=
  L.injective_mark (h.trans (H.tile_mark a centre_mem).symm)

/-- The points of a part off the marked points of the surface. -/
theorem exists_off {q : L.Off} (hq : q.1 ∈ range i) : ∃ m : M.Off, q.1 = i m := by
  obtain ⟨m, hm⟩ := hq
  exact ⟨⟨m, fun a h => q.2 (H.mark a) ((H.tile_mark a centre_mem).trans
    ((congrArg i h).trans hm))⟩, hm.symm⟩

/-- Points off the marked points are off them in the surface. -/
theorem notMem (hi : Injective i) (m : M.Off) : ∀ b, L.tile b (1 / 2, 0) ≠ i m := fun b h => by
  obtain ⟨a, ha⟩ := H.2.1 b (h ▸ mem_range_self _)
  exact m.2 a (hi (ha.symm.trans h))

/-- The images of the chosen tracks are the same. -/
theorem image_track_heq (hi : Injective i) (a : Fin M.marks) :
    TiledSurface.image (L.track (H.mark a)).2 ≍ TiledSurface.image (M.track a).2 := by
  have key : ∀ {p : M.Point} {w : M.Off} {p' : L.Point} {w' : L.Off}
      {γ : Path.Homotopic.Quotient p.1 w} {γ' : Path.Homotopic.Quotient p'.1 w'}, Carries i γ γ' →
        TiledSurface.image (p := p') γ' ≍ TiledSurface.image (p := p) γ := by
    rintro p w p' w' _ _ ⟨δ, δ', rfl, rfl, hδ⟩
    refine mk_heq fun s => ?_
    have hs : δ' s = ⟨i (δ s), H.notMem hi (δ s)⟩ := Subtype.ext (hδ s)
    exact (congrArg L.charMap.1 hs).trans (H.1 _ _)
  exact key (H.carries_track a)

end IsPart

namespace DisjointUnion

variable (D : M.DisjointUnion N L)

/-- The two parts of a disjoint union. -/
def place : C(M.M ⊕ N.M, L.M) :=
  ⟨Sum.elim D.i D.j, (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_i).continuous.sumElim
    (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_j).continuous⟩

theorem bijective_place : Bijective D.place :=
  ⟨D.injective_i.sumElim D.injective_j fun m n =>
      D.isCompl_range.disjoint.ne_of_mem (mem_range_self m) (mem_range_self n),
    range_eq_univ.1 ((Sum.elim_range _ _).trans D.isCompl_range.sup_eq_top)⟩

theorem bijective_mark : Bijective (Sum.elim D.isPart_i.mark D.isPart_j.mark) := by
  have h₀ := fun a => D.isPart_i.tile_mark a centre_mem
  have h₁ := fun a => D.isPart_j.tile_mark a centre_mem
  constructor
  · refine Injective.sumElim (fun a b h => M.injective_mark (D.injective_i ?_))
      (fun a b h => N.injective_mark (D.injective_j ?_)) fun a b h =>
        D.isCompl_range.disjoint.ne_of_mem (mem_range_self (M.tile a (1 / 2, 0)))
          (mem_range_self (N.tile b (1 / 2, 0))) ?_
    · exact (h₀ a).symm.trans ((congrArg (L.tile · _) h).trans (h₀ b))
    · exact (h₁ a).symm.trans ((congrArg (L.tile · _) h).trans (h₁ b))
    · exact (h₀ a).symm.trans ((congrArg (L.tile · _) h).trans (h₁ b))
  · intro b
    rcases D.isCompl_range.codisjoint.top_le (mem_univ (L.tile b (1 / 2, 0))) with h | h
    · obtain ⟨a, ha⟩ := D.isPart_i.2.1 b h
      exact ⟨.inl a, (D.isPart_i.eq_mark ha).symm⟩
    · obtain ⟨a, ha⟩ := D.isPart_j.2.1 b h
      exact ⟨.inr a, (D.isPart_j.eq_mark ha).symm⟩

/-- **The marked points of a disjoint union** are those of the two surfaces. -/
def marks : Fin M.marks ⊕ Fin N.marks ≃ Fin L.marks :=
  .ofBijective _ D.bijective_mark

theorem sign_mark_i (a : Fin M.marks) : L.sign (D.isPart_i.mark a) = M.sign a :=
  D.isPart_i.sign_mark (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_i) D.injective_i
    D.isPreserving_i a

theorem sign_mark_j (a : Fin N.marks) : L.sign (D.isPart_j.mark a) = N.sign a :=
  D.isPart_j.sign_mark (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_j) D.injective_j
    D.isPreserving_j a

theorem sign_eq (b : Fin L.marks) : L.sign b = Sum.elim M.sign N.sign (D.marks.symm b) := by
  obtain ⟨a | a, rfl⟩ := D.marks.surjective b <;> rw [Equiv.symm_apply_apply]
  exacts [D.sign_mark_i a, D.sign_mark_j a]

theorem colour_eq (b : Fin L.marks) :
    L.colour b = Sum.elim M.colour N.colour (D.marks.symm b) := by
  obtain ⟨a | a, rfl⟩ := D.marks.surjective b <;> rw [Equiv.symm_apply_apply]
  exacts [D.isPart_i.colour_mark a, D.isPart_j.colour_mark a]

theorem degree_eq (b : Fin L.marks) : degree φ (L.track b).2 = Sum.elim
    (fun a => degree φ (M.track a).2) (fun a => degree φ (N.track a).2) (D.marks.symm b) := by
  obtain ⟨a | a, rfl⟩ := D.marks.surjective b <;> rw [Equiv.symm_apply_apply]
  exacts [D.isPart_i.degree_mark a, D.isPart_j.degree_mark a]

include D in
/-- A disjoint union has the marked points of both surfaces, with their signs, colours and
degrees. -/
theorem exists_equiv : ∃ e : Fin M.marks ⊕ Fin N.marks ≃ Fin L.marks,
    (∀ a, L.sign (e a) = Sum.elim M.sign N.sign a) ∧
    (∀ a, L.colour (e a) = Sum.elim M.colour N.colour a) ∧
    ∀ a, degree φ (L.track (e a)).2 =
      Sum.elim (fun a => degree φ (M.track a).2) (fun a => degree φ (N.track a).2) a := by
  refine ⟨D.marks, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [D.sign_eq, Equiv.symm_apply_apply]
  · rw [D.colour_eq, Equiv.symm_apply_apply]
  · rw [D.degree_eq, Equiv.symm_apply_apply]

end DisjointUnion

end LabelledSurface

end FurtherTheorems.GraphHQFT

end
