/-
The genus of a framed cover.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Body
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.SmoothCurves

/-!
# The genus of a framed cover

The number of critical points of a framed cover and the orders of its poles determine the genus of
the surface.

## Main results

* `GromovWitten.FramedCover.genus`
* `GromovWitten.FramedCover.exists_stableNodalCurve`
-/

open Set Function
open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

namespace FramedCover

variable (C : FramedCover b w)

/-- The critical points are the points of positive ramification. -/
theorem ramification_eq [DecidablePred (· ∈ range C.crit)] (x : C.carrier) :
    ramification C.toFun x = if x ∈ range C.crit then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    simp [ramification, C.isSimpleCover.order_crit]
  · by_cases hx : x ∈ range C.pole
    · obtain ⟨i, rfl⟩ := hx
      rw [ramification, order_sub_apply_of_neg (C.order_pole_neg i), C.isSimpleCover.order_mark]
      simp
    · simp [ramification, C.isSimpleCover.order_eq_one x (fun i hi => hx ⟨i, hi⟩)
        fun j hj => h ⟨j, hj⟩]

/-- **The genus of a framed cover.** -/
theorem genus : (r : ℤ) = 2 * Surface.genus C.carrier - 2 + n + ∑ i, (w i : ℤ) := by
  classical
  obtain ⟨x₀, hx₀⟩ := C.dense_body.nonempty
  have h := finsum_ramification (P := (finite_range C.pole).toFinset) (f := C.toFun) (x₀ := x₀)
    (fun x hx => C.mdifferentiableAt (by simpa using hx)) (by simpa using C.order_pole_neg) (by
      rw [C.isSimpleCover.order_eq_one x₀ (fun i hi => hx₀.1 ⟨i, hi⟩) fun j hj => hx₀.2 ⟨j, by
        rw [← hj, C.apply_crit]⟩]
      exact WithTop.coe_ne_top)
  simp only [PreconnectedSpace.connectedComponent_eq_univ x₀, C.ramification_eq, mem_univ,
    Finset.filter_true, finsum_true] at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image C.crit) _ (fun x hx => by
      by_contra hx'
      exact hx (by simpa using hx')), Finset.sum_image C.isSimpleCover.injective.injOn,
    show (finite_range C.pole).toFinset = Finset.univ.image C.pole by ext; simp,
    Finset.sum_image C.injective_pole.injOn,
    genus_eq_of_homeomorph ((Homeomorph.setCongr
      (PreconnectedSpace.connectedComponent_eq_univ x₀)).trans (Homeomorph.Set.univ _))] at h
  simpa [C.isSimpleCover.order_mark, Finset.sum_add_distrib, add_assoc] using h

/-- **The smooth stable curve of a framed cover.** -/
theorem exists_stableNodalCurve {g : ℕ} (hr : r + 2 = 2 * g + n + ∑ i, w i) (hg : 2 < 2 * g + n) :
    ∃ (D : StableNodalCurve g n) (e : RiemannSurface.Biholomorph C.carrier D.carrier),
      D.nodes = 0 ∧ ∀ i, D.mark i = e.toEquiv (C.pole i) :=
  exists_smooth_of_connected (by zify at hr ⊢; linarith [C.genus]) hg C.pole C.injective_pole

end FramedCover

end GromovWitten
