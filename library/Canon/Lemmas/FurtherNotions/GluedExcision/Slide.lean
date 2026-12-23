import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sliding along a product structure

Let `p` be a real function on a space `M` that is the projection of a product over the interior
of `J`.  A function on the line slides the points of `M` over the interior of `J` along the lines
of the product.

## Main definitions

* `FurtherNotions.GluedExcision.slide e c`: the points of `M` moved to the heights given by `c`.

## Main results

* `FurtherNotions.GluedExcision.continuous_slide`, `FurtherNotions.GluedExcision.injOn_slide`.
-/

open Set Topology Filter

noncomputable section

namespace FurtherNotions.GluedExcision

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {J : Set ℝ} {p : C(M, ℝ)}
  (e : (p ⁻¹' interior J) ≃ₜ Y × interior J)

open Classical in
/-- The point of `M` at the height `c (p x)` on the line of the product through `x`, if `p x` and
`c (p x)` lie in the interior of `J`, and `x` itself otherwise. -/
def slide (c : ℝ → ℝ) (x : M) : M :=
  if h : p x ∈ interior J ∧ c (p x) ∈ interior J then
    (e.symm ((e ⟨x, h.1⟩).1, ⟨c (p x), h.2⟩) : p ⁻¹' interior J)
  else x

variable {e} {c : ℝ → ℝ} {x : M}

/-- The slide of a point depends only on the new height. -/
theorem slide_congr {c' : ℝ → ℝ} (h : c (p x) = c' (p x)) : slide e c x = slide e c' x := by
  by_cases h' : p x ∈ interior J ∧ c (p x) ∈ interior J
  · rw [slide, slide, dif_pos h', dif_pos (h ▸ h')]
    simp only [h]
  · rw [slide, slide, dif_neg h', dif_neg (h ▸ h')]

variable (he : ∀ x, ((e x).2 : ℝ) = p x)

include he

/-- Sliding fixes the points whose height is fixed by the function. -/
theorem slide_eq_self (h : c (p x) = p x) : slide e c x = x := by
  unfold slide
  split_ifs with h'
  · have : ((e ⟨x, h'.1⟩).1, (⟨c (p x), h'.2⟩ : interior J)) = e ⟨x, h'.1⟩ :=
      Prod.ext rfl (Subtype.ext (h.trans (he ⟨x, h'.1⟩).symm))
    rw [this, e.symm_apply_apply]
  · rfl

/-- Sliding changes the height by the given function, if this keeps the interior of `J` and fixes
the other heights. -/
theorem apply_slide (hin : p x ∈ interior J → c (p x) ∈ interior J)
    (hout : p x ∉ interior J → c (p x) = p x) : p (slide e c x) = c (p x) := by
  by_cases h : p x ∈ interior J
  · rw [slide, dif_pos ⟨h, hin h⟩, ← he, e.apply_symm_apply]
  · rw [slide_eq_self he (hout h), hout h]

/-- Sliding by a function that is injective on the heights of a set of points and keeps the
interior of `J` and the rest of `J` is injective on this set. -/
theorem injOn_slide {S : Set M} (hc : InjOn c (p '' S))
    (hin : ∀ x ∈ S, p x ∈ interior J → c (p x) ∈ interior J)
    (hout : ∀ x ∈ S, p x ∉ interior J → c (p x) = p x) : InjOn (slide e c) S := by
  have hp : ∀ x ∈ S, p (slide e c x) = c (p x) := fun x hx =>
    apply_slide he (hin x hx) (hout x hx)
  intro x hx y hy hxy
  have h : p x = p y := hc (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (by rw [← hp x hx, hxy, hp y hy])
  by_cases h' : p x ∈ interior J
  · have h'' : p y ∈ interior J := h ▸ h'
    rw [slide, slide, dif_pos ⟨h', hin x hx h'⟩, dif_pos ⟨h'', hin y hy h''⟩] at hxy
    have h₁ := congrArg Prod.fst (e.symm.injective (Subtype.ext hxy))
    have h₂ : e ⟨x, h'⟩ = e ⟨y, h''⟩ :=
      Prod.ext h₁ (Subtype.ext (by rw [he, he, h]))
    exact congrArg Subtype.val (e.injective h₂)
  · rwa [slide_eq_self he (hout x hx h'), slide_eq_self he (hout y hy (h ▸ h'))] at hxy

/-- Sliding by functions that depend on a parameter is continuous in the parameter and the point,
if the heights are, the functions keep the interior of `J`, and they are constant in the
parameter near the points outside it. -/
theorem continuous_slide {T : Type*} [TopologicalSpace T] {S : Set M} {c : T → ℝ → ℝ}
    (hc : Continuous fun q : T × S => c q.1 (p q.2))
    (hin : ∀ t, ∀ x : S, p x ∈ interior J → c t (p x) ∈ interior J)
    (hout : ∀ x : S, p x ∉ interior J → ∀ᶠ y : S in 𝓝 x, ∀ t, c t (p y) = p y) :
    Continuous fun q : T × S => slide e (c q.1) q.2 := by
  have hps : Continuous fun q : T × S => p q.2 := by fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : p q.2 ∈ interior J
  · have ho : IsOpen {q : T × S | p q.2 ∈ interior J} := isOpen_interior.preimage hps
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hq)
    rw [continuousOn_iff_continuous_domRestrict]
    have h : {q : T × S | p q.2 ∈ interior J}.domRestrict (fun q => slide e (c q.1) q.2) =
        fun q => ((e.symm ((e ⟨q.1.2, q.2⟩).1, ⟨c q.1.1 (p q.1.2), hin _ _ q.2⟩) :
          p ⁻¹' interior J) : M) :=
      funext fun q => dif_pos ⟨q.2, hin _ _ q.2⟩
    rw [h]
    refine continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk ?_ ?_))
    · exact continuous_fst.comp (e.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
    · exact Continuous.subtype_mk (hc.comp continuous_subtype_val) _
  · refine ContinuousAt.congr (f := fun q : T × S => (q.2 : M)) (by fun_prop) ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hout q.2 hq)] with q' hq'
    exact (slide_eq_self he (hq' q'.1)).symm

end FurtherNotions.GluedExcision
