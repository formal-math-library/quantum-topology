/-
Points that move on circles without meeting.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Frame
import Mathlib.Topology.Order.IntermediateValue

/-!
# Points moving on circles

Finitely many points that move on circles without ever meeting keep their order: one comes first
from one of them to another at the end if one does so at the start.

## Main results

* `FurtherTheorems.TangleCobordism.runs_of_moving`.
-/

open Set Diagram

namespace FurtherTheorems.TangleCobordism

/-- A continuous function without zeros keeps its sign. -/
theorem pos_of_pos_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 0 < f s) : 0 < f t := by
  by_contra h1
  obtain ⟨r, hr, h2⟩ := isPreconnected_Icc.intermediate_value ht hs hf ⟨not_lt.1 h1, h.le⟩
  exact h0 r hr h2

/-- A point of a circle moves continuously if its parameter does. -/
theorem continuousOn_circlePoint {n : ℕ} (i : Fin n) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    ContinuousOn (fun t => circlePoint i (w t)) (Icc 0 1) :=
  (continuous_sigmaMk (σ := fun _ : Fin n => AddCircle (2 * Real.pi)) (i := i)).comp_continuousOn
    ((AddCircle.continuous_mk' _).comp_continuousOn hw)

/-- A moving point that is at every time one of finitely many different moving points stays at one
of them. -/
theorem eq_of_moving {J α : Type*} [Finite J] [TopologicalSpace α] [T2Space α] {P : J → ℝ → α}
    {q : ℝ → α} (hP : ∀ j, ContinuousOn (P j) (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun j => P j t)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, P j t = q t) {j : J} (h : P j 0 = q 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P j t = q t := by
  have h1 : ∀ j, IsClosed {t : Icc (0 : ℝ) 1 | P j t = q t} := fun j =>
    isClosed_eq (hP j).domRestrict hq.domRestrict
  have h2 : IsClopen {t : Icc (0 : ℝ) 1 | P j t = q t} := by
    refine ⟨h1 j, isClosed_compl_iff.1 ?_⟩
    have h3 : {t : Icc (0 : ℝ) 1 | P j t = q t}ᶜ =
        ⋃ i : {i // i ≠ j}, {t : Icc (0 : ℝ) 1 | P i t = q t} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · intro h4
        obtain ⟨i, hi⟩ := hmem t t.2
        exact ⟨i, fun h5 => h4 (h5 ▸ hi), hi⟩
      · rintro ⟨i, h4, h5⟩ h6
        exact h4 (hinj t t.2 (h5.trans h6.symm))
    rw [h3]
    exact isClosed_iUnion_of_finite fun i => h1 i
  have h3 := h2.eq_univ ⟨⟨0, by simp⟩, h⟩
  exact (eq_univ_iff_forall.1 h3 ⟨t, ht⟩ :)

variable {I : Type*} {n : ℕ} {c : I → Fin n} {u : I → ℝ → ℝ}

/-- The order of the parameters of two moving points on one circle, whatever the numbers of full
turns. -/
theorem lt_of_moving (hu : ∀ a, ContinuousOn (u a) (Icc 0 1))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun a => circlePoint (c a) (u a t)) {a b : I}
    (hc : c a = c b) (k : ℤ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : u a s < u b s + k * (2 * Real.pi)) : u a t < u b t + k * (2 * Real.pi) := by
  rcases eq_or_ne a b with rfl | hab
  · linarith
  · refine sub_pos.1 (pos_of_pos_of_ne_zero (f := fun t => u b t + k * (2 * Real.pi) - u a t)
      (((hu b).add continuousOn_const).sub (hu a)) (fun r hr h1 => hab (hinj r hr ?_)) hs ht
      (sub_pos.2 h))
    exact circlePoint_eq_iff.2 ⟨hc, k, by linarith⟩

/-- Of points that move on circles without meeting, one comes first from one to another at the end
if one does so at the start. -/
theorem runs_of_moving (hu : ∀ a, ContinuousOn (u a) (Icc 0 1))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun a => circlePoint (c a) (u a t)) {a b : I}
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Runs (range fun a => circlePoint (c a) (u a s)) (circlePoint (c a) (u a s))
      (circlePoint (c b) (u b s))) :
    Runs (range fun a => circlePoint (c a) (u a t)) (circlePoint (c a) (u a t))
      (circlePoint (c b) (u b t)) := by
  obtain ⟨δ, hδ, h1, h2⟩ := h
  rw [vadd_circlePoint, circlePoint_eq_iff] at h1
  obtain ⟨hc, k, hk⟩ := h1
  refine ⟨u b t + k * (2 * Real.pi) - u a t,
    sub_pos.2 (lt_of_moving hu hinj hc k hs ht (by linarith)), ?_, ?_⟩
  · rw [vadd_circlePoint, circlePoint_eq_iff]
    exact ⟨hc, k, by ring⟩
  · rintro θ hθ ⟨d, hd⟩
    rw [vadd_circlePoint, circlePoint_eq_iff] at hd
    obtain ⟨hd, m, hm⟩ := hd
    have h3 := lt_of_moving hu hinj hd.symm (-m) ht hs (by push_cast; linarith [hθ.1])
    have h4 := lt_of_moving hu hinj (hd.trans hc) (k + m) ht hs (by push_cast; linarith [hθ.2])
    push_cast at h3 h4
    refine h2 (u d s + -m * (2 * Real.pi) - u a s) ⟨by linarith, by linarith⟩ ⟨d, ?_⟩
    rw [vadd_circlePoint, circlePoint_eq_iff]
    exact ⟨hd, m, by ring⟩

/-- An injective map that commutes with running keeps the next points. -/
theorem runs_map_iff {Q Q' : Type*} [AddAction ℝ Q] [AddAction ℝ Q'] {f : Q → Q'}
    (hf : Function.Injective f) (hv : ∀ (θ : ℝ) x, f (θ +ᵥ x) = θ +ᵥ f x) {S : Set Q} {S' : Set Q'}
    (hS : ∀ x, f x ∈ S' ↔ x ∈ S) {x y : Q} : Runs S' (f x) (f y) ↔ Runs S x y := by
  simp only [Runs, ← hv, hf.eq_iff, hS]

/-- The points of circles, the circles renumbered. -/
def renumber {m : ℕ} (e : Fin n ≃ Fin m) (x : CirclePoint n) : CirclePoint m := ⟨e x.1, x.2⟩

/-- Renumbering the circles is injective on their points. -/
theorem renumber_injective {m : ℕ} (e : Fin n ≃ Fin m) : Function.Injective (renumber e) :=
  fun _ _ h => Sigma.ext (e.injective (Sigma.mk.inj h).1) (Sigma.mk.inj h).2

end FurtherTheorems.TangleCobordism
