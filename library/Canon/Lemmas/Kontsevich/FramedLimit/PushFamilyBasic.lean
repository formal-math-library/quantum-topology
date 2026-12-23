/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamily
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic

/-!
# Basic properties of the family of push-offs

The pictures of a family of push-offs present its knots and are pictures of Morse knots.  The
critical levels do not move, so an edge has the same heights at all times.

## Main results

* `IsPushFamily.presentsBy`, `IsPushFamily.isMorseLike`, `IsPushFamily.isMorse`
* `IsPushFamily.lo_eq`, `IsPushFamily.hi_eq`, `IsPushFamily.alive_iff`: the heights of an edge.
-/

open Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- A number between `0` and `δ` lies between `-δ` and `δ`. -/
theorem mem_Ioo_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo 0 δ) : u ∈ Ioo (-δ) δ :=
  ⟨by linarith [hu.1, hu.2], hu.2⟩

namespace IsPushFamily

/-- The time `0` is one of the times of the family. -/
theorem zero_mem (h : IsPushFamily K G s up ξ δ) : (0 : ℝ) ∈ Ioo (-δ) δ :=
  ⟨neg_lt_zero.2 h.pos, h.pos⟩

/-- The pictures of the family present its knots. -/
theorem presentsBy (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) :
    (pushPicture G s up ξ u).PresentsBy (G u) s :=
  h.isArcData.presentsBy hu

/-- The pictures of the family are pictures of Morse knots. -/
theorem isMorseLike (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) :
    (pushPicture G s up ξ u).IsMorseLike :=
  h.isMorseLikeOn.pic isOpen_Ioo hu

/-- The knots of the family are Morse knots. -/
theorem isMorse (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) : (G u).IsMorse := by
  intro i t
  rw [Subsingleton.elim i 0]
  exact h.isArcData.nondeg u hu t

/-- The heights of the critical parameters do not move. -/
theorem height_eq_height_zero (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ)
    (j : Fin (c + 1)) : (G u).height 0 (s j) = (G 0).height 0 (s j) :=
  (h.height_eq u hu j).trans (h.height_eq 0 h.zero_mem j).symm

/-- The lower end of an edge does not move. -/
theorem lo_eq (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (e : Fin c) :
    (pushPicture G s up ξ u).lo e = (pushPicture G s up ξ 0).lo e :=
  ite_congr rfl (fun _ => h.height_eq_height_zero hu _) fun _ => h.height_eq_height_zero hu _

/-- The upper end of an edge does not move. -/
theorem hi_eq (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (e : Fin c) :
    (pushPicture G s up ξ u).hi e = (pushPicture G s up ξ 0).hi e :=
  ite_congr rfl (fun _ => h.height_eq_height_zero hu _) fun _ => h.height_eq_height_zero hu _

/-- An edge has the same heights at all times. -/
theorem alive_iff (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (e : Fin c)
    (t : ℝ) : (pushPicture G s up ξ u).Alive e t ↔ (pushPicture G s up ξ 0).Alive e t := by
  unfold Picture.Alive
  rw [h.lo_eq hu, h.hi_eq hu]

/-- A chord has a form only at the common heights of its two edges. -/
theorem form_eq_zero (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ)
    {q : Fin c × Fin c} {t : ℝ} (hq : ¬ ((pushPicture G s up ξ 0).Alive q.1 t ∧
      (pushPicture G s up ξ 0).Alive q.2 t)) : (pushChords G s up ξ u).form q t = 0 :=
  if_neg fun h' => hq ⟨h'.1, (h.alive_iff hu q.2 t).1 h'.2⟩

end IsPushFamily

end Kontsevich.FramedLimit

end
