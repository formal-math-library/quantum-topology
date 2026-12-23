/-
The product of a surface and a circle with an angle which is turned by a map of the surface.
-/
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ThirdSheet

/-!
# Turning the angle of a product

Let `z` be the angle of the product of a surface and a circle, and `u` a map of the surface to the
circle.  The product is one with the angle `u * z`, too.  So the two sheets of `z` and `u * z` are
joined beside a third one of either kind.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.turn`: the angle is turned.
* `FurtherProofs.PropertyP.IsCircleProduct.replacesHoles_beside`
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N} {g : S → ℂ}

namespace IsCircleProduct

/-- **The angle of a product is turned** by a map of the surface to the circle. -/
theorem turn (hJ : IsCircleProduct J) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1) :
    IsCircleProduct fun p => J (p.1, p.2 - Complex.arg (g p.1)) where
  surjective y := by
    obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    exact ⟨(s, t + Complex.arg (g s)), by simp⟩
  eq_iff {p q} := by
    rw [hJ.eq_iff]
    refine and_congr_right fun h => exists_congr fun k => ?_
    rw [h, sub_eq_iff_eq_add, add_right_comm, sub_add_cancel]
  isLocalDiffeomorph p := by
    obtain ⟨s₀, t₀⟩ := p
    let θ : S → ℝ := fun s => Complex.arg (g s / g s₀) + Complex.arg (g s₀)
    let U : Set S := {s | g s / g s₀ ∈ Complex.slitPlane}
    have hg0 : ∀ s, g s ≠ 0 := fun s => norm_ne_zero_iff.1 (by simp [hg1])
    have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => g s / g s₀ :=
      (contDiff_id.div_const (g s₀)).contMDiff.comp hgs
    have hU : IsOpen U := Complex.isOpen_slitPlane.preimage h1.continuous
    have hs₀ : s₀ ∈ U := by simp [U, hg0]
    have hθ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ U := fun s hs =>
      (((contDiffAt_arg hs).add contDiffAt_const).contMDiffAt.comp s (h1 s)).contMDiffWithinAt
    have hθ' : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : S × ℝ => θ q.1) (U ×ˢ univ) :=
      hθ.comp contMDiffOn_fst fun q hq => hq.1
    let e : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) (S × ℝ) ∞ :=
      { toFun := fun q => (q.1, q.2 - θ q.1)
        invFun := fun q => (q.1, q.2 + θ q.1)
        source := U ×ˢ univ
        target := U ×ˢ univ
        map_source' := fun q hq => ⟨hq.1, trivial⟩
        map_target' := fun q hq => ⟨hq.1, trivial⟩
        left_inv' := fun q _ => by simp
        right_inv' := fun q _ => by simp
        open_source := hU.prod isOpen_univ
        open_target := hU.prod isOpen_univ
        contMDiffOn_toFun := contMDiffOn_fst.prodMk (contMDiffOn_snd.sub hθ')
        contMDiffOn_invFun := contMDiffOn_fst.prodMk (contMDiffOn_snd.add hθ') }
    have h2 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e (s₀, t₀) :=
      e.isLocalDiffeomorphAt _ _ _ ⟨hs₀, trivial⟩
    refine (h2.comp (𝓡 3) N (hJ.isLocalDiffeomorph _)).congr_of_eventuallyEq
      (.of_forall fun q => ?_)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (show (Complex.arg (g q.1) : Real.Angle) = θ q.1 by
        rw [Real.Angle.coe_add, Complex.arg_div_coe_angle (hg0 _) (hg0 _), sub_add_cancel])
    exact hJ.eq_iff.2 ⟨rfl, k, by linear_combination hk⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The angle of the new product. -/
theorem mul_apply_turn {z u : N → ℂ} (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I))
    (hu : ∀ s t, u (J (s, t)) = g s) (hg1 : ∀ s, ‖g s‖ = 1) (s : S) (t : ℝ) :
    (u * z) (J (s, t - Complex.arg (g s))) = Complex.exp (t * Complex.I) := by
  have h5 := Complex.norm_mul_exp_arg_mul_I (g s)
  rw [hg1, Complex.ofReal_one, one_mul] at h5
  rw [Pi.mul_apply, hu, hz]
  nth_rw 1 [← h5]
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]

/-- The map of the surface is a crossing map for the new product, too. -/
theorem isCrossing_turn (hJ : IsCircleProduct J) {b : N → ℂ} (hb : IsCircleMap b)
    (h : IsCrossing g fun s => b (J (s, 0))) :
    IsCrossing g fun s => b (J (s, 0 - Complex.arg (g s))) := by
  obtain ⟨c, h1, h2, h3, θ, h4, h5, h6⟩ := (hJ.isCrossing hb h (0 - Real.pi)).exists_curve
  refine { h with exists_curve := ⟨c, h1, h2, h3, θ, h4, h5, fun t => ?_⟩ }
  have h7 : g (c t) = -1 := h1.mem t
  exact (by rw [h7, Complex.arg_neg_one] : b (J (c t, 0 - Complex.arg (g (c t)))) = _).trans (h6 t)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] {n : Counting} {a b : N → ℂ} {l l' w : List (N → ℂ)}

/-- **Two sheets beside a third one** of the second kind are joined. -/
theorem replacesHoles_beside (hn : IsInvariant n) (hn' : ResolvesCrossings n) (hn'' : HidesFolds n)
    (o : Manifold.Orientation (𝓡 2) S) (hJ : IsCircleProduct J) {z u : N → ℂ}
    (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I)) (hu : ∀ s t, u (J (s, t)) = g s)
    (hg : IsCrossing g fun s => b (J (s, 0))) (hw : w = [z, u * z] ∨ w = [u * z, z])
    (hl : (∃ m, l' = u * z :: m) ∨ ∃ m, l = m ++ [u * z]) :
    ReplacesHoles n a b (l ++ w ++ l') (l ++ [u * z ^ 2] ++ l') ∧
      ReplacesHoles n a b (l ++ [u * z ^ 2] ++ l') (l ++ w ++ l') := by
  suffices h : IsCircleMap b →
      ReplacesHoles n a b (l ++ w ++ l') (l ++ [u * z ^ 2] ++ l') ∧
        ReplacesHoles n a b (l ++ [u * z ^ 2] ++ l') (l ++ w ++ l') from
    ⟨fun _ _ H => (h H.right).1 H, fun _ _ H => (h H.right).2 H⟩
  intro hb
  have h1 : ∀ y, u y * conj (u y) = 1 := fun y => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    rw [Complex.mul_conj', hu, hg.norm_eq_one, Complex.ofReal_one, one_pow]
  have h2 : (fun y => conj (u y)) * (u * z) ^ 1 = z := funext fun y => by
    simp only [Pi.mul_apply, pow_one]
    linear_combination z y * h1 y
  have h3 : (fun y => conj (u y)) * (u * z) ^ 2 = u * z ^ 2 := funext fun y => by
    simp only [Pi.mul_apply, Pi.pow_apply]
    linear_combination u y * z y ^ 2 * h1 y
  have h4 := (hJ.turn hg.contMDiff hg.norm_eq_one).replacesHoles (a := a) (l := l) (l' := l')
    (w := w) (z := u * z) (u := fun y => conj (u y)) (k := 1) (g := fun s => conj (g s)) hn hn' hn''
    o (mul_apply_turn hz hu hg.norm_eq_one) (fun s t => by rw [hu])
    (hJ.isCrossing_turn hb hg).star (by rwa [h2, or_comm]) (.inr ⟨rfl, hl⟩)
  rwa [h3] at h4

end IsCircleProduct

end FurtherProofs.PropertyP
