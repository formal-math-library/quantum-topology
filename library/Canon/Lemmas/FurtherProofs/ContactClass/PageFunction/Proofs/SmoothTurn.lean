/-
Smooth turns of the pages of an open book and its book function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Smooth turns of the pages

A smooth turn of the pages of an open book is a smooth one-parameter group which moves each page to
the page whose angle is larger by the time, and which is the rotation of the disc in the closed
tubes about the binding.  It turns the values of the book function.

## Main definitions

* `FurtherProofs.ContactClass.IsSmoothTurn π T H`: the group `H` turns the pages smoothly.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.bookFunction_turn`: the book function turns.
-/

noncomputable section

open Set Function Filter ContactClass HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The one-parameter group `H` is a smooth turn of the pages with binding `L` and angle `π`, the
angle of the disc coordinate in the tubes `T`, where the group is the rotation. -/
structure IsSmoothTurn (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  /-- Off the binding the angle is smooth, of norm one and without critical points. -/
  angle : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0
  /-- In the tubes it is the angle of the disc coordinate. -/
  angle_tube : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)
  /-- The group is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2
  /-- It is a one-parameter group. -/
  add : ∀ s t x, H (s + t) x = H s (H t x)
  /-- It turns the pages. -/
  isPageTurn : IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph
  /-- It is the rotation in the closed tubes. -/
  rotation : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ, H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)

namespace IsSmoothTurn

variable (h : IsSmoothTurn π T H)
include h

/-- At time zero nothing moves. -/
theorem turn_zero (x : M) : H 0 x = x := h.isPageTurn.2.1 x

/-- The binding is fixed. -/
theorem turn_binding (t : ℝ) {x : M} (hx : x ∈ ⋃ i, range (L i)) : H t x = x :=
  h.isPageTurn.2.2.1 t x hx

/-- Off the binding the angle turns. -/
theorem angle_turn (t : ℝ) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    π (H t x) = Circle.exp t * π x := h.isPageTurn.2.2.2 t x hx

/-- The angle of a turned point of the page of angle `π`, measured from that page. -/
theorem arg_neg_angle_turn {x : M} (hx : x ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi) : (-π (H s x)).arg = s := by
  rw [h.angle_turn _ hx.2, hx.1, mul_neg_one, neg_neg, Circle.arg_exp hs.1 hs.2]

/-- A point off the binding stays off it. -/
theorem turn_notMem (t : ℝ) {x : M} (hx : x ∉ ⋃ i, range (L i)) : H t x ∉ ⋃ i, range (L i) :=
  fun hb => hx <| by
    have e := h.turn_binding (-t) hb
    rw [← h.add, neg_add_cancel, h.turn_zero] at e
    exact e ▸ hb

/-- Off the binding each point is turned back to the page of angle `π`. -/
theorem turn_back {x : M} (hx : x ∉ ⋃ i, range (L i)) : H (-(-π x).arg) x ∈ openPage L π := by
  have h2 := Complex.norm_mul_exp_arg_mul_I (-π x)
  rw [norm_neg, (h.angle x hx).2.1, Complex.ofReal_one, one_mul] at h2
  refine ⟨?_, h.turn_notMem _ hx⟩
  change π (H (-(-π x).arg) x) = -1
  generalize (-π x).arg = τ at h2 ⊢
  rw [h.angle_turn _ hx, ← neg_eq_iff_eq_neg.2 h2, Circle.coe_exp, Complex.ofReal_neg, neg_mul,
    Complex.exp_neg, mul_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]

/-- **The book function turns** with the pages. -/
theorem bookFunction_turn (t : ℝ) (x : M) :
    bookFunction π T (H t x) = Circle.exp t * bookFunction π T x := by
  by_cases hx : x ∈ T.closedTube
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
    rw [h.rotation i p (by simpa using hp), bookFunction_apply, bookFunction_apply, Circle.coe_exp,
      radialMap_exp_mul]
  · have hx' : H t x ∉ T.closedTube := fun hx' => hx <| by
      obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hx'
      have e' := h.rotation i p (by simpa using hp) (-t)
      rw [e, ← h.add, neg_add_cancel, h.turn_zero] at e'
      exact mem_iUnion.2 ⟨i, _, ⟨mem_univ _, by simpa using hp⟩, e'.symm⟩
    have hb : x ∉ ⋃ i, range (L i) := fun hb => hx <| by
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨j, (s, 0), ⟨mem_univ _, by simp⟩, T.core j s⟩
    rw [bookFunction_of_notMem h.angle_tube hx, bookFunction_of_notMem h.angle_tube hx',
      h.angle_turn t hb]

/-- Off the binding the book function is a positive multiple of the angle. -/
theorem bookFunction_eq {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    bookFunction π T x = (‖bookFunction π T x‖ : ℂ) * π x ∧ bookFunction π T x ≠ 0 :=
  bookFunction_eq_norm_mul (fun y hy => (h.angle y hy).2.1) h.angle_tube hx

/-- On the binding the book function vanishes. -/
theorem bookFunction_eq_zero_iff {x : M} : bookFunction π T x = 0 ↔ x ∈ ⋃ i, range (L i) := by
  refine ⟨fun h0 => by_contra fun hx => (h.bookFunction_eq hx).2 h0, fun hx => ?_⟩
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
  rw [← T.core j s, bookFunction_apply, radialMap, smul_zero]

/-- The book function is smooth. -/
theorem contMDiff_bookFunction [T2Space M] : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (bookFunction π T) :=
  ContactClass.contMDiff_bookFunction (fun x hx => (h.angle x hx).1) h.angle_tube

/-- On the binding the book function has full rank. -/
theorem surjective_mfderiv_bookFunction [T2Space M] {x : M} (hx : x ∈ ⋃ i, range (L i)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookFunction π T) x) := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  rw [← T.core i s]
  intro w
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (s, 0) ((0 : ℝ), w), ?_⟩
  refine (mfderiv_bookFunction_apply (fun x hx => (h.angle x hx).1) h.angle_tube i (s, 0)
    ((0 : ℝ), w)).trans ?_
  rw [fderiv_radialMap_zero]
  rfl

end IsSmoothTurn

end FurtherProofs.ContactClass
