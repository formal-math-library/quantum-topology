/-
Circle closures of a link of the 3-sphere do not depend on the tube.
-/
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure

/-!
# Circle closures and tubes

A circle closure of a link of the 3-sphere is one of every equivalent link, and it can be closed up
along any tube.

## Main results

* `InstantonKnot.IsCircleClosure.comp_symm`: a diffeomorphism that carries the solid tori, twisted,
  to those of another tube carries a closure over.
* `InstantonKnot.Marked.Closes.exists_isCircleClosure`: the closure along a given tube of an
  equivalent link.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {n m : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) M' m} {T : Tube L}
  {T' : Tube L'} {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {A : Marked} {incl : M → A.Y} {act : Circle → A.Y → A.Y}

/-- A diffeomorphism that carries the solid tori of a tube, twisted, to those of another tube
carries a circle closure over. -/
theorem IsCircleClosure.comp_symm (h : IsCircleClosure o T A incl act) (e : Fin m ≃ Fin n)
    (k : Fin n → ℤ) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hΦo : o.Preserves o' Φ)
    (hΦ : ∀ i t (w : ℂ), ‖w‖ ≤ 1 → Φ (T.twist k (e i) (t, w)) = T' i (t, w)) :
    IsCircleClosure o' T' A (incl ∘ Φ.symm) act := by
  have hcarrier : ∀ x, Φ.symm x ∈ L.carrier ↔ x ∈ L'.carrier := fun x => by
    have hcore : ∀ i t, Φ (L (e i) t) = L' i t := fun i t => by
      have := hΦ i t 0 (by simp)
      rwa [Tube.core, Tube.core] at this
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, ht⟩
      refine ⟨e.symm i, t, ?_⟩
      rw [← hcore, e.apply_symm_apply, ht, Φ.apply_symm_apply]
    · rintro ⟨i, t, rfl⟩
      exact ⟨e i, t, by rw [← hcore, Φ.symm_apply_apply]⟩
  have hexterior : Φ.symm '' T'.exterior = T.exterior := by
    have hopen : Φ '' (T.twist k).openTube = T'.openTube := by
      simp only [Tube.openTube, image_iUnion, ← image_comp]
      refine (e.surjective.iUnion_comp _).symm.trans (iUnion_congr fun i => image_congr ?_)
      rintro ⟨t, w⟩ ⟨-, hw⟩
      exact hΦ i t w (mem_ball_zero_iff.1 hw).le
    rw [Tube.exterior, ← hopen, Tube.openTube_twist, image_compl_eq (f := Φ.symm) Φ.symm.bijective,
      ← image_comp,
      show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, image_id, Tube.exterior]
  have himage : (incl ∘ Φ.symm) '' T'.exterior = incl '' T.exterior := by
    rw [image_comp, hexterior]
  have htube : ∀ i t (w : ℂ), ‖w‖ ≤ 1 → Φ.symm (T' i (t, w)) =
      T (e i) (t, Complex.exp (k (e i) * (t : ℂ) * Complex.I) * w) := fun i t w hw => by
    rw [← hΦ i t w hw, Φ.symm_apply_apply, Tube.twist_apply]
  have hnorm : ∀ (i : Fin n) (t : ℝ) (w : ℂ),
      ‖Complex.exp (k i * (t : ℂ) * Complex.I) * w‖ = ‖w‖ := fun i t w => by
    rw [norm_mul, show (k i : ℂ) * (t : ℂ) * Complex.I = ((k i * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨fun x hx y hy e' => ?_, fun x hx => ?_, fun x hx => ?_, himage ▸ h.isFreeCircleAction,
    himage ▸ h.isConnected_diff, fun c i t w hw hw1 => ?_, fun x hx => ?_, himage ▸ h.surface_act,
    h.isConnected_surface, h.genus, fun i => ?_⟩
  · exact Φ.symm.injective (h.injOn (mt (hcarrier x).1 hx) (mt (hcarrier y).1 hy) e')
  · exact (Φ.symm.isLocalDiffeomorph x).comp (𝓡 3) A.Y
      (h.isLocalDiffeomorphAt _ (mt (hcarrier x).1 hx))
  · have hx' := mt (hcarrier x).1 hx
    exact Manifold.Orientation.PreservesAt.comp (g := incl) (h.preservesAt _ hx')
      (hΦo.diffeomorph_symm x)
      ((h.isLocalDiffeomorphAt _ hx').contMDiffAt.mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiable (by simp) x)
  · have hc : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    rw [Function.comp_apply, Function.comp_apply, htube i t w hw1.le,
      htube i t _ (hc.trans_lt hw1).le, h.act_incl c _ _ _ (mul_ne_zero (Complex.exp_ne_zero _) hw)
        ((hnorm _ _ _).trans_lt hw1), mul_left_comm]
  · exact h.surface_incl _ (hexterior ▸ mem_image_of_mem _ hx)
  · have hh := h.grading_incl (e i)
    convert hh using 3 with c
    have hc : ‖(c : ℂ) / 2‖ ≤ 1 := by rw [norm_div, Circle.norm_coe]; norm_num
    rw [Function.comp_apply, htube i 0 _ hc]
    simp

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **A circle closure of a link can be closed up along every tube of every equivalent link.** -/
theorem Marked.Closes.exists_isCircleClosure {L L' : Link (𝓡 3) S3 n} (hA : A.Closes L)
    (h : L.Equivalent L') (T' : Tube L') (hT' : T'.PreservesOrientation o3) :
    ∃ (incl : S3 → A.Y) (act : Circle → A.Y → A.Y), IsCircleClosure o3 T' A incl act := by
  obtain ⟨T, incl, act, hT, hc⟩ := hA
  obtain ⟨e, k, Φ, hΦo, hΦ⟩ := Tube.sameExterior_of_equivalent T T' hT hT' h
  exact ⟨_, _, hc.comp_symm e k Φ hΦo hΦ⟩

end FurtherProofs.InstantonKnot
