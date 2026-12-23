/-
Meridians of the proofs and meridians of a punctured plane.
-/
import Canon.Lemmas.LinkHomotopy.Plane.Meridian
import Canon.Published2.PuncturedPlane

/-!
# Meridians along arcs

The proofs on link homotopy run along an arc `a` of the plane up to the parameter `τ`, once round
the circle through `a τ` with a given centre, and back.  This is the official meridian along the
part of the arc up to `τ`, run through with other speeds.

## Main results

* `Published2.Links.PuncturedPlane.meridianPath_apply`: the two loops up to the change of speed.
* `Published2.Links.PuncturedPlane.meridianPath_homotopicIn`: they are homotopic in the complement
  of the punctures.
-/

open Metric Set unitInterval
open LinkHomotopy.Plane (meridianPath)

noncomputable section

namespace Published2.Links.PuncturedPlane

open Published2.PuncturedPlane

/-- The change of speed: the arc, the circle and the way back take a third of the time each in the
proofs; in the official meridian the way back takes half of the time. -/
def meridianSpeed (t : I) : I :=
  ⟨max (3 * t / 4) ((3 * t - 1) / 2), le_max_of_le_left (by have := t.2.1; positivity),
    max_le (by linarith [t.2.2]) (by linarith [t.2.2])⟩

variable {V : Set ℂ} {b e : ↥Vᶜ} {c : ℂ} {a : C(I, ℂ)} {τ : I}

/-- **The meridian of the proofs is the official meridian** along the part `a'` of the arc `a` up to
the parameter `τ`, after a change of speed. -/
theorem meridianPath_apply (a' : Path b e) (h : closedBall c (dist (e : ℂ) c) ∩ V = {c})
    (ha : ∀ s, a (s * τ) = a' s) (h0 : a 0 = b) (t : I) :
    meridianPath a c τ h0 t = meridian a' h (meridianSpeed t) := by
  have he : a τ = e := by simpa using ha 1
  have key : ∀ {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1), a (projIcc 0 1 zero_le_one (x * τ)) = a' ⟨x, hx⟩ :=
    fun {x} hx => by
      rw [← ha, projIcc_of_mem _ ⟨mul_nonneg hx.1 τ.2.1, mul_le_one₀ hx.2 τ.2.1 τ.2.2⟩]
      rfl
  change DiscStringLink.meridianCurve a c τ t = _
  rw [DiscStringLink.meridianCurve]
  split_ifs with h1 h2
  · have hu : (meridianSpeed t : ℝ) = 3 * t / 4 := max_eq_left (by linarith)
    rw [key ⟨by linarith [t.2.1], by linarith⟩, meridian, Path.trans_apply, dif_pos (by linarith),
      Path.trans_apply, dif_pos (by simp only [hu]; linarith)]
    congr 3
    simp only [hu]
    ring
  · have hu : (meridianSpeed t : ℝ) = 3 * t / 4 := max_eq_left (by linarith)
    rw [meridian, Path.trans_apply, dif_pos (by linarith), Path.trans_apply,
      dif_neg (by simp only [hu]; linarith), he]
    show _ = c + Complex.exp (2 * Real.pi * ((2 * (2 * (meridianSpeed t : ℝ)) - 1 : ℝ) : ℂ) *
      Complex.I) * (e - c)
    rw [hu, Circle.coe_exp, mul_comm (e - c : ℂ)]
    congr 3
    push_cast
    ring
  · have hu : (meridianSpeed t : ℝ) = (3 * t - 1) / 2 := max_eq_right (by linarith)
    rw [key ⟨by linarith [t.2.2], by linarith⟩, meridian, Path.trans_apply, dif_neg (by linarith),
      Path.symm_apply]
    congr 3
    simp only [hu]
    ring

/-- The meridian of the proofs is homotopic to the official one in the punctured plane. -/
theorem meridianPath_homotopicIn (a' : Path b e) (h : closedBall c (dist (e : ℂ) c) ∩ V = {c})
    (ha : ∀ s, a (s * τ) = a' s) (h0 : a 0 = b) :
    (meridianPath a c τ h0).HomotopicIn Vᶜ ((meridian a' h).map continuous_subtype_val) := by
  have hp := meridianPath_apply a' h ha h0
  refine ⟨fun t => hp t ▸ (meridian a' h _).2, fun t => (meridian a' h t).2, ?_⟩
  have hc : Continuous meridianSpeed := by
    unfold meridianSpeed
    fun_prop
  have e₁ : (meridianPath a c τ h0).subtypeMk (fun t => hp t ▸ (meridian a' h _).2) =
      (meridian a' h).reparam meridianSpeed hc (Subtype.ext (by norm_num [meridianSpeed]))
        (Subtype.ext (by norm_num [meridianSpeed])) := Path.ext (funext fun t => Subtype.ext (hp t))
  rw [e₁]
  exact ⟨(Path.Homotopy.reparam (meridian a' h) meridianSpeed hc _ _).symm⟩

end Published2.Links.PuncturedPlane
