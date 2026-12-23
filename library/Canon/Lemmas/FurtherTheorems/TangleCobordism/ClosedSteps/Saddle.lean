/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Disc
import Canon.FurtherTheorems.TangleMovie

/-!
# Closed saddles

A saddle of a tangle, closed outside the box, is a saddle of links.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isSaddleStep`.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv vertProj_toDiagramSpace)
open FurtherTheorems.TangleMovie (Frame AgreeOff)

/-- An affine bijection of the plane, in the coordinates of Euclidean space. -/
noncomputable def euclideanAffine (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeEquiv.symm.toLinearEquiv.toAffineEquiv.trans e).trans planeEquiv.toLinearEquiv.toAffineEquiv

theorem euclideanAffine_planeEquiv (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ) :
    euclideanAffine e (planeEquiv p) = planeEquiv (e p) := by
  simp [euclideanAffine]

/-- The vertical cylinder over an affine square. -/
theorem toDiagramSpace_mem_vertCylinder_square_iff (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ × ℝ) :
    toDiagramSpace x ∈ Knot.vertCylinder (euclideanAffine e '' Knot.unitSquare) ↔
      proj x ∈ e '' Icc (-1, -1) (1, 1) := by
  have h : ∀ p : ℝ × ℝ, planeEquiv p ∈ Knot.unitSquare ↔ p ∈ Icc ((-1, -1) : ℝ × ℝ) (1, 1) :=
    fun p => by
      simp only [Knot.unitSquare, mem_ofPred_eq, TangleB.planeEquiv_apply_zero,
        TangleB.planeEquiv_apply_one, abs_le, mem_Icc, Prod.le_def]
      tauto
  rw [Knot.vertCylinder, mem_preimage, vertProj_toDiagramSpace]
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨p, rfl⟩ := planeEquiv.surjective z
    rw [euclideanAffine_planeEquiv] at hzx
    exact ⟨p, (h p).1 hz, planeEquiv.injective hzx⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨planeEquiv p, (h p).2 hp, by rw [euclideanAffine_planeEquiv, hpx]⟩

variable {a b k₀ l₀ : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}
  {T₀ : TangleB k₀ l₀} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {G H : Frame ε} {r t : ℝ}
  {R : G.diagram.Mark → H.diagram.Mark → Prop} {F : Knot.Frame X} {F' : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link F'.link}

/-- **The closed saddle is a saddle**, in the square of the saddle, off which the frames agree. -/
theorem exists_isSaddleStep (h₀ : HasRays T₀) (hA : StaysInBox T₀.width T₀.height A)
    (hw : G.tangle.width = T₀.width) (hh : G.tangle.height = T₀.height)
    (hE : IsClosedPart T₀ A r t E) (h : FurtherTheorems.TangleMovie.IsSaddleStep A G H r t R) :
    ∃ (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) (s : Knot.MovieStep X Y), s.kind = .saddle ∧
      IsSaddleStepIn F F' E s (euclideanAffine e) ∧ e '' Icc (-1, -1) (1, 1) ⊆ G.rectangle ∧
      AgreeOff G H R (e '' Icc (-1, -1) (1, 1)) (e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) ∧
      G.HasFewMarks (e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) ∧
      H.HasFewMarks (e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) := by
  obtain ⟨e, y, t₀, γ, ht₀, ⟨hU, hoff⟩, hon, hlt, hγ, h7⟩ := h
  obtain ⟨s, hs, hs'⟩ := exists_tracksStatic .saddle F F'
  have hrt : 0 < t - r := sub_pos.2 (ht₀.1.trans ht₀.2)
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, r + (t - r) * u ∈ Icc r t := fun u hu =>
    ⟨le_add_of_nonneg_right (mul_nonneg hrt.le hu.1), by
      linarith [mul_le_of_le_one_right hrt.le hu.2]⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, r + (t - r) * τ = t₀ := ⟨(t₀ - r) / (t - r), by
    rw [mul_div_cancel₀ _ hrt.ne']
    ring⟩
  have hlt' : ∀ u v : ℝ, u < v → r + (t - r) * u < r + (t - r) * v := fun u v huv =>
    add_lt_add_right (mul_lt_mul_of_pos_left huv hrt) r
  refine ⟨e, s, hs, ⟨-y, τ, fun q u => γ q (r + (t - r) * u), ?_, ?_, ?_, ?_,
    fun u hu q hq => hlt _ (hI u hu) q hq, ?_, hs'⟩, hU, h7⟩
  · exact (mul_pos_iff_of_pos_left hrt).1 (by linarith [ht₀.1])
  · exact lt_of_mul_lt_mul_left (by linarith [ht₀.2]) hrt.le
  · intro u hu x hx
    obtain ⟨x, rfl⟩ := exists_toDiagramSpace_eq x
    rw [toDiagramSpace_mem_vertCylinder_square_iff] at hx
    exact hE.mem_carrier_iff_of_still (fun u hu => hoff _ (hI u hu) x hx) hu
  · intro u hu x hx
    obtain ⟨x, rfl⟩ := exists_toDiagramSpace_eq x
    rw [toDiagramSpace_mem_vertCylinder_square_iff] at hx
    have hR : proj x ∈ Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height := by
      have := hU hx
      rwa [Frame.rectangle, hw, hh] at this
    obtain ⟨p, hp, hpx⟩ := hx
    rw [hE.mem_carrier_iff h₀ hA hu hR, hon _ (hI u hu) p hp x hpx.symm, vertProj_toDiagramSpace]
    refine and_congr (by simp [toDiagramSpace]) ⟨fun h => ⟨planeEquiv p, ?_, by simpa using h⟩, ?_⟩
    · rw [euclideanAffine_planeEquiv, hpx]
    · rintro ⟨z, hz, hz'⟩
      rw [← hpx, ← euclideanAffine_planeEquiv] at hz
      obtain rfl := (euclideanAffine e).injective hz
      simpa using hz'
  · exact hγ.imp (fun h u hu => ⟨fun h1 => (h _ (hI u hu)).1 (hlt' _ _ h1),
      fun h1 => (h _ (hI u hu)).2 (hlt' _ _ h1)⟩) fun h u hu =>
        ⟨fun h1 => (h _ (hI u hu)).1 (hlt' _ _ h1), fun h1 => (h _ (hI u hu)).2 (hlt' _ _ h1)⟩

end FurtherTheorems.TangleCobordism
