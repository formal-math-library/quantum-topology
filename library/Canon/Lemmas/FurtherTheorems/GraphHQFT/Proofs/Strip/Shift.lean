/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ChartSign
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TwoThickenings

/-!
# Shifts of sets in a cobordism

The spaces outside the blocks of two thickenings of the same slits are homeomorphic by a shift,
which is homotopic to the inclusion off a graph in the slits.

## Main definitions

* `FurtherTheorems.GraphHQFT.Shift`: shifts of a set in a cobordism.
* `FurtherTheorems.GraphHQFT.Shift.follow`: a map into a cobordism, followed by a shift.

## Main results

* `FurtherTheorems.GraphHQFT.exists_shift`: two thickenings of the same slits give a shift.
-/

open Set AlgebraicTopology
open FieldTheoryResults.CutOpen (Clear before after Thickening)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **A shift** of a set in a cobordism to another one: a homeomorphism that preserves the
orientation.  Off the graph `S` it is homotopic to the inclusion; up to homotopy the points of `K`
do not move. -/
structure Shift (W : HQFT.Cobordism.{0} 2) (S K Y Y' : Set W.W) where
  /-- The homeomorphism. -/
  map : Y ≃ₜ Y'
  isLocalCycleAt : ∀ y : Y, (𝓡∂ (2 + 1)).IsInteriorPoint (y : W.W) → ∀ c : singularChain Y 3,
    Manifold.IsLocalCycleAt W.orientation.toOrientation
        (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) y →
      Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3
        ⟨fun y => (map y : W.W), continuous_subtype_val.comp map.continuous⟩ c) (map y)
  /-- The homotopy from the inclusion. -/
  homotopy : (before map S).Homotopy (after map S)
  map_eq : ∀ y : Y, (y : W.W) ∈ K → (map y : W.W) = y
  homotopic_refl : ∀ y : Clear map S, (y.1 : W.W) ∈ K →
    ∃ e, ((homotopy.evalAt y).cast rfl e).Homotopic (.refl _)

/-- **Two thickenings of the same slits give a shift**, which keeps the boundary and the ends of the
slits. -/
theorem exists_shift {W : HQFT.Cobordism.{0} 2} {ι ι' : Type*} [Finite ι] [Finite ι']
    {T : Thickening W.W ι} {T' : Thickening W.W ι'} {Θ : T.exterior ≃ₜ T'.exterior}
    (hΘ : ∀ y, T'.close (Θ y) = T.close y) (h : T.slits = T'.slits)
    (hA : T.Agree T' ((𝓡∂ (2 + 1)).boundary W.W))
    (hf : ∀ t w, T.flow t w ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary W.W)
    (hp : ∀ (y : T.exterior) l, T.press (y, l) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      (y : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W)
    (hp' : ∀ (y : T'.exterior) l, T'.press (y, l) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      (y : W.W) ∈ (𝓡∂ (2 + 1)).boundary W.W) {S : Set W.W} (hS : S ⊆ T.body) (hS' : S ⊆ T'.body)
    (hb : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      T'.block a (s, u) ∈ S ↔ u.2 = 0) ∨ ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        T'.block a (s, u) ∈ S ↔ u = 0) :
    ∃ s : Shift W S (T.slits ∩ T'.exterior ∪ (𝓡∂ (2 + 1)).boundary W.W) T.exterior T'.exterior,
      s.map = Θ := by
  obtain ⟨H, hH⟩ := Thickening.exists_shift hΘ hS hS' hb hA h
  exact ⟨⟨Θ, fun y hy _ hc => Thickening.isLocalCycleAt_apply hΘ h hf hp hp' (by simp) hy hc, H,
    fun y hy => hy.elim (fun hy => Thickening.apply_of_mem_slits hΘ h hy.1 hy.2)
      (hA.apply_eq hΘ h), hH⟩, rfl⟩

section Follow

variable {W : HQFT.Cobordism.{0} 2} {S K Y Y' : Set W.W} (s : Shift W S K Y Y') {V : Type*}
  (j : V → W.W)

open scoped Classical in
/-- A map into a cobordism, followed by a shift. -/
def Shift.follow (q : V) : W.W :=
  if h : j q ∈ Y then s.map ⟨j q, h⟩ else j q

variable {j}

theorem Shift.follow_of_mem {q : V} (h : j q ∈ Y) : s.follow j q = s.map ⟨j q, h⟩ :=
  dif_pos h

theorem Shift.follow_eq_self {q : V} (h : j q ∈ K) : s.follow j q = j q := by
  by_cases h' : j q ∈ Y
  · exact (s.follow_of_mem h').trans (s.map_eq ⟨j q, h'⟩ h)
  · exact dif_neg h'

theorem Shift.follow_congr {V' : Type*} {j' : V' → W.W} {q : V} {q' : V'} (h : j q = j' q') :
    s.follow j q = s.follow j' q' := by
  unfold follow
  generalize j q = w at h
  subst h
  rfl

end Follow

end FurtherTheorems.GraphHQFT

end
