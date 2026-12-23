/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring

/-!
# The annulus of triangles around half an arc

The two sheets of half an arc make an annulus, which may be folded at the end of the arc.  Its four
triangles, read backwards, are those of the standard annulus.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.exists_band`: the annulus.
* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.backwards_ringSheet`: its triangles.
-/

open Function Set RibbonGraphB
open FurtherTheorems.GraphHQFT (backwards ring ringHeight ringAngle ringSign ring_eq_ring_iff
  ringHeight_mem ringAngle_mem exists_ring_eq exists_map_of_faces exp_mul_pi_eq_iff ringSign_eq)
open scoped unitInterval Real

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The triangles of the standard annulus that are on the left of the arc. -/
def ringLeft : Fin 4 → Bool :=
  ![true, true, false, false]

/-- The triangles of the standard annulus that have a side at the end of the arc. -/
def ringNear : Fin 4 → Bool :=
  ![true, false, false, true]

/-- **The triangles of the sheets around half an arc**, by their numbers in the standard annulus. -/
def ringSheet (h : Fin Γ.arcs × Bool) (m : Fin 4) : Γ.Flank × Bool :=
  ((h, ringLeft m != h.2), ringNear m)

theorem exists_ringLeft (left near : Bool) : ∃ m, ringLeft m = left ∧ ringNear m = near := by
  cases left <;> cases near
  exacts [⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]

/-- A triangle of a sheet is in the annulus of its half of an arc. -/
theorem exists_ringSheet (c : Γ.Flank × Bool) : ∃ m, ringSheet c.1.1 m = c := by
  obtain ⟨m, h₁, h₂⟩ := exists_ringLeft (c.1.2 != c.1.1.2) c.2
  exact ⟨m, Prod.ext (Prod.ext rfl (by simp [ringSheet, h₁])) h₂⟩

/-- Triangles with one sense of rotation are on one side. -/
theorem ringLeft_eq_iff {m m' : Fin 4} : ringLeft m = ringLeft m' ↔ ringSign m = ringSign m' := by
  fin_cases m <;> fin_cases m' <;> norm_num [ringSign, ringLeft]

theorem ringPoint_mem (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    (ringHeight m q, 1 - 2 * ringAngle m q) ∈ stripBox := by
  have h := ringAngle_mem m q
  exact ⟨ringHeight_mem m q, by constructor <;> linarith [h.1, h.2]⟩

/-- The sheets on both sides of half an arc have the same front and back. -/
theorem sheet_eq_of_outward {a b : Γ.Flank} (hab : a.1 = b.1) {p : ℝ × ℝ} (hp : p ∈ stripBox)
    (h : p.2 = 1 ∨ p.2 = -1) : sheet a p = sheet b p := by
  obtain ⟨z, hz⟩ : ∃ z, p.2 = outward z := h.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨s, ζ⟩ := p
  obtain rfl : ζ = outward z := hz
  obtain ⟨h, o⟩ := a
  obtain ⟨h', o'⟩ := b
  obtain rfl : h = h' := hab
  rw [sheet_outward, sheet_outward]
  exact block_zero_eq h o o' hp

/-- **Where the sheets of half an arc meet**: in front, behind, or at the end of the arc. -/
theorem sheet_half_cases {a b : Γ.Flank} (hab : a.1 = b.1) {p q : ℝ × ℝ} (hp : p ∈ stripBox)
    (hq : q ∈ stripBox) (h : sheet a p = sheet b q) :
    (p.1 = 1 ∧ q.1 = 1) ∨ p = q ∧ (a.2 = b.2 ∨ p.2 = 1 ∨ p.2 = -1) := by
  obtain ⟨h₂, H⟩ := sheet_cases hp hq h
  have key : (p.1 = 1 ∧ q.1 = 1) ∨ p.1 = q.1 := by
    rcases H with ⟨-, h, -⟩ | ⟨e, h, h', -⟩
    · exact .inr h
    · exact .inr (h.trans h'.symm)
  rcases key with h₁ | h₁
  · exact .inl h₁
  rcases block_eq_cases (p := (p.1, FieldTheoryResults.CutOpen.edge p.2))
    (q := (q.1, FieldTheoryResults.CutOpen.edge q.2)) ⟨hp.1, FieldTheoryResults.CutOpen.edge_mem hp.2⟩
    ⟨hq.1, FieldTheoryResults.CutOpen.edge_mem hq.2⟩ h with
    ⟨-, h₃⟩ | ⟨-, -, h₃, -⟩ | ⟨h₃, h₄, -⟩
  · refine .inr ⟨Prod.ext h₁ h₂, h₃.imp Eq.symm fun h₃ => ?_⟩
    have h₃ : min 1 (2 - 2 * |p.2|) = 0 := h₃
    have : |p.2| = 1 := by
      rcases min_choice 1 (2 - 2 * |p.2|) with h | h <;> rw [h] at h₃ <;> linarith
    exact (abs_eq zero_le_one).1 this
  · rw [← hab] at h₃
    have := congrArg Prod.snd h₃
    cases h : a.1.2 <;> simp [h] at this
  · exact .inl ⟨h₃, h₄⟩

namespace StripMap

variable (A : Γ.StripMap) (h : Fin Γ.arcs × Bool)

/-- **The annulus around half an arc** in coordinates of its strip. -/
theorem exists_band : ∃ β : C(Circle × I, W.W), ∀ m, ∀ a ∈ I, ∀ u : I,
    β (Circle.exp (ringSign m * a * π), u) = sheet (ringSheet h m).1 (A.map h (u, 1 - 2 * a)) := by
  have hs := (sides_of_corners (A.continuousOn h) (A.bijOn h) (A.map_corner h)).1
  have hc : ∀ m m', ∀ a ∈ I, ∀ u ∈ I, (ringSign m = ringSign m' ∨ a = 0 ∨ a = 1) →
      sheet (ringSheet h m).1 (A.map h (u, 1 - 2 * a)) =
        sheet (ringSheet h m').1 (A.map h (u, 1 - 2 * a)) := fun m m' a ha u hu H => by
    rcases H with H | H
    · rw [ringSheet, ringSheet, ringLeft_eq_iff.2 H]
    · have hp : ((u, 1 - 2 * a) : ℝ × ℝ) ∈ stripBox :=
        ⟨hu, by constructor <;> linarith [ha.1, ha.2]⟩
      refine sheet_eq_of_outward (a := (ringSheet h m).1) (b := (ringSheet h m').1) rfl
        ((A.bijOn h).mapsTo hp) ?_
      rcases H with rfl | rfl
      · exact .inl ((congrArg (fun ζ => (A.map h (u, ζ)).2) (by norm_num [outward])).trans
          (hs true u hu))
      · exact .inr ((congrArg (fun ζ => (A.map h (u, ζ)).2) (by norm_num [outward])).trans
          (hs false u hu))
  let g (m : Fin 4) : C(stdSimplex ℝ (Fin 3), W.W) :=
    ⟨fun q => sheet (ringSheet h m).1 (A.map h (ringHeight m q, 1 - 2 * ringAngle m q)),
      ((continuousOn_sheet _).comp (A.continuousOn h) (A.bijOn h).mapsTo).comp_continuous (by
        have h := FurtherTheorems.GraphHQFT.continuous_ringWeight m
        exact ((h 0).add (h 3)).prodMk (continuous_const.sub (continuous_const.mul
          ((h 2).add (h 3))))) (ringPoint_mem m)⟩
  obtain ⟨β, hβ⟩ := exists_map_of_faces (g := g) exists_ring_eq fun m m' q q' e => by
    obtain ⟨h₁, h₂, h₃⟩ := ring_eq_ring_iff.1 e
    show sheet _ _ = sheet _ _
    rw [← h₁, ← h₂]
    exact hc m m' _ (ringAngle_mem m q) _ (ringHeight_mem m q) h₃
  refine ⟨β, fun m a ha u => ?_⟩
  obtain ⟨m', q, e⟩ := exists_ring_eq (Circle.exp (ringSign m * a * π), u)
  rw [← e, hβ]
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  obtain ⟨h₃, h₄⟩ :=
    (exp_mul_pi_eq_iff (ringSign_eq m') (ringSign_eq m) (ringAngle_mem m' q) ha).1 h₁
  have h₂ : ringHeight m' q = u := congrArg Subtype.val h₂
  show sheet _ (A.map h (ringHeight m' q, 1 - 2 * ringAngle m' q)) = _
  rw [h₂, h₃]
  exact hc m' m a ha u u.2 (h₃ ▸ h₄)

variable {ρ : Γ.Flank → Bool}

/-- **The triangles of the sheets, read backwards**, are those of the standard annulus. -/
theorem backwards_ringSheet (hρ : ∀ o, ρ (h, o) = (o != h.2)) (m : Fin 4)
    (q : stdSimplex ℝ (Fin 3)) : backwards (A.face ρ (ringSheet h m)) q =
      sheet (ringSheet h m).1 (A.map h (ringHeight m q, 1 - 2 * ringAngle m q)) := by
  have key : ∑ i, stdSimplex.map Fin.rev q i • corner (ρ (ringSheet h m).1) (ringSheet h m).2 i =
      (ringHeight m q, 1 - 2 * ringAngle m q) := by
    have h₁ := stdSimplex.sum_eq_one q
    rw [Fin.sum_univ_three] at h₁
    obtain ⟨r, e⟩ := h
    simp only [FurtherTheorems.GraphHQFT.map_rev_apply, Fin.sum_univ_three]
    fin_cases m <;> cases e <;> simp [ringSheet, ringLeft, ringNear, hρ, corner, cornerBit, level,
      outward, ringHeight, ringAngle, FurtherTheorems.GraphHQFT.ringWeight, Fin.rev] <;>
          first | linarith | exact ⟨by linarith, by linarith⟩
  exact congrArg (fun p => sheet _ (A.map _ p)) key

end StripMap

end FurtherTheory.GraphHQFT.RibbonGraph

end
