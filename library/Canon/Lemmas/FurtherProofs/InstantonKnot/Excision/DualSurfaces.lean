/-
The two copies of the surface in the result of an excision are homologous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The surfaces in the result of an excision

When two three-manifolds are cut along a surface each and glued crosswise, the two new copies of the
surface bound each of the old pieces.  So the maps to the circle that are dual to the copies are
homotopic.

## Main results

* `InstantonKnot.IsDual.continuousAt_arg_add`: the angle of a dual map near the surface.
* `InstantonKnot.IsCrossGluing.sameClassOn_dual`, `InstantonKnot.Excision.sameClassOn_dual`: the maps
  are homotopic.
-/

open scoped Manifold ContDiff
open Set Filter Topology
open FurtherProofs.PropertyP (neg_mem_slitPlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Angle

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {u : S × ℝ → Y} {θ : Y → ℂ}

omit [TopologicalSpace S] in
/-- The angle of `-θ` is continuous off the middle of the collar. -/
theorem IsDual.continuousAt_arg_neg (h : IsDual θ u) {y : Y} (hy : θ y ≠ 1) :
    ContinuousAt (fun y => Complex.arg (-θ y)) y :=
  ContinuousAt.comp (g := Complex.arg) (f := fun y => -θ y)
    (Complex.continuousAt_arg (neg_mem_slitPlane (h.norm_eq_one y) hy))
      h.continuous.neg.continuousAt

/-- The angle of `-θ` goes down by one turn at the middle of the collar, so it becomes continuous
there after the addition of a function that goes up by one turn. -/
theorem IsDual.continuousAt_arg_add (hu : IsOpenEmbedding u) (h : IsDual θ u) {χ : Y → ℝ} {a : ℝ}
    (h0 : ∀ q, ∀ t ≤ 0, χ (u (q, t)) = a) (h1 : ∀ q, ∀ t > 0, χ (u (q, t)) = a + 2 * Real.pi)
    (p : S) : ContinuousAt (fun y => Complex.arg (-θ y) + χ y) (u (p, 0)) := by
  have h2 : ContinuousAt (fun y => Complex.arg (θ y) + (Real.pi + a)) (u (p, 0)) :=
    (ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by
      simp [(h.eq_one_iff _).2 ⟨p, rfl⟩])) h.continuous.continuousAt).add continuousAt_const
  refine h2.congr ?_
  rw [← hu.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [h.eventually_im hu p] with ⟨q, t⟩ ht
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (ht.2 ht0), h0 q t ht0.le]
    ring
  · rw [(h.eq_one_iff _).2 ⟨q, rfl⟩, h0 q 0 le_rfl, Complex.arg_one, Complex.arg_neg_one]
    exact zero_add _
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (ht.1 ht0), h1 q t ht0]
    ring

end Angle

variable {S Y₁ Y₂ Z : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- The two copies of the surface in the result of a crosswise gluing are homologous. -/
theorem IsCrossGluing.sameClassOn_dual (h : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) {E D : Z → ℂ}
    (hE : IsDual E v₁) (hD : IsDual D v₂) : SameClassOn univ E D := by
  have hr := h.isReglued
  have hfst : IsOpenEmbedding v₁ :=
    hr.isOpenEmbedding_target.comp (IsOpenEmbedding.inl.prodMap .id)
  have hsnd : IsOpenEmbedding v₂ :=
    hr.isOpenEmbedding_target.comp (IsOpenEmbedding.inr.prodMap .id)
  have hne (p q : S) : v₁ (p, 0) ≠ v₂ (q, 0) := fun h => by
    simpa using congrArg Prod.fst (hr.isOpenEmbedding_target.injective
      (a₁ := (.inl p, 0)) (a₂ := (.inr q, 0)) h)
  -- a full turn on the first piece
  let c : Y₁ ⊕ Y₂ → ℝ := Sum.elim (fun _ => 2 * Real.pi) fun _ => 0
  let χ (y : Z) : ℝ := c (Ψ.symm y)
  have hχ (x) {y : Z} (h : Ψ x = y) : χ y = c x := congrArg c (Ψ.symm_apply_eq.2 h.symm)
  have hexp {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (Complex.arg (-z) * Complex.I) = -z := by
    have := Complex.norm_mul_exp_arg_mul_I (-z)
    rwa [norm_neg, hz, Complex.ofReal_one, one_mul] at this
  refine ⟨fun y => Complex.arg (-D y) + χ y - Complex.arg (-E y),
    (continuous_iff_continuousAt.2 fun y => ?_).continuousOn, fun y _ => ?_⟩
  · by_cases hy : E y = 1
    · obtain ⟨p, rfl⟩ := (hE.eq_one_iff y).1 hy
      have h1 := hE.continuousAt_arg_add hfst (χ := -χ) (a := -(2 * Real.pi))
        (fun q t ht => congrArg Neg.neg (hχ (.inl _) (hr.apply_of_nonpos (.inl q) t ht)))
        (fun q t ht => by
          rw [neg_add_cancel, ← neg_zero]
          exact congrArg Neg.neg (hχ (.inr _) (hr.apply_of_pos (.inr q) t ht))) p
      refine ((hD.continuousAt_arg_neg (y := v₁ (p, 0)) fun h => ?_).sub h1).congr
        (.of_forall fun y => ?_)
      · obtain ⟨q, hq⟩ := (hD.eq_one_iff _).1 h
        exact hne p q hq.symm
      · simp only [Pi.sub_apply, Pi.neg_apply]
        ring
    · have h1 := hE.continuousAt_arg_neg hy
      refine ContinuousAt.sub ?_ h1
      by_cases hy' : D y = 1
      · obtain ⟨p, rfl⟩ := (hD.eq_one_iff y).1 hy'
        exact hD.continuousAt_arg_add hsnd (a := 0)
          (fun q t ht => hχ (.inr _) (hr.apply_of_nonpos (.inr q) t ht))
          (fun q t ht => (hχ (.inl _) (hr.apply_of_pos (.inl q) t ht)).trans (zero_add _).symm) p
      · refine (hD.continuousAt_arg_neg hy').add (ContinuousAt.comp (g := c) (by fun_prop)
          (hr.continuousAt_symm y ?_))
        rintro ⟨p | p, rfl⟩
        exacts [hy ((hE.eq_one_iff _).2 ⟨p, rfl⟩), hy' ((hD.eq_one_iff _).2 ⟨p, rfl⟩)]
  · have h0 : E y ≠ 0 := norm_ne_zero_iff.1 (by rw [hE.norm_eq_one]; exact one_ne_zero)
    have h1 : Complex.exp (χ y * Complex.I) = 1 := by
      rcases h : Ψ.symm y with x | x
      · simp [χ, c, h]
      · simp [χ, c, h]
    rw [Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul, Complex.exp_sub, Complex.exp_add,
      h1, mul_one, hexp (hD.norm_eq_one y), hexp (hE.norm_eq_one y), neg_div_neg_eq,
      mul_div_cancel₀ _ h0]

/-- The two copies of the surface in the result of an excision are homologous. -/
theorem Excision.sameClassOn_dual {A P B : Marked} (E : Excision A P B) {D : B.Y → ℂ}
    (hD : IsDual D E.snd) : SameClassOn univ E.dual D :=
  E.isCrossGluing.sameClassOn_dual E.isDual hD

end FurtherProofs.InstantonKnot
