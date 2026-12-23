/-
Loops of diffeomorphisms which turn a loop of hypersurface germs back.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning a loop of hypersurface germs back

Let `κ t` be a smooth family of functions near the origin of a Euclidean space with `κ t 0 = 0` and
with gradients `ν t` of length one there, which begins and ends with the gradient `e`. If the
gradients miss a vector `q` of the sphere, then there is a loop of diffeomorphisms, supported near
the origin, whose member at the time `t` carries the sides of `κ t` to those of the hyperplane
orthogonal to `e`.

The rotation which carries `ν t` to `e` is the product of two reflections, one of them exchanging
`ν t` and `q`, and depends smoothly on `ν t`; it shrinks to the identity when `ν t` moves straight
to `e`. The loop is the end of an isotopy of the product with the line of times.

## Main results

* `FurtherTheory.FloerNaturality.exists_loop_turning`.
-/

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Topology RealInnerProductSpace

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product of the reflection along `v - q` and that along `e - q`. -/
def turn (e q v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ (v - q))ᗮ.reflection.trans (ℝ ∙ (e - q))ᗮ.reflection

/-- The reflection along `u` as a formula in `u`. -/
theorem reflection_orthogonal_eq (u y : E) :
    (ℝ ∙ u)ᗮ.reflection y = y - (2 * (⟪u, y⟫ / ‖u‖ ^ 2)) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [mul_smul, two_smul]

/-- The rotation depends smoothly on the vector. -/
theorem contDiffAt_turn (e : E) {q : E} {p : E × E} (hp : p.1 ≠ q) :
    ContDiffAt ℝ ∞ (fun p : E × E => turn e q p.1 p.2) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × E => p.1 - q) p := contDiffAt_fst.sub contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun p : E × E => (ℝ ∙ (p.1 - q))ᗮ.reflection p.2) p := by
    simp only [reflection_orthogonal_eq]
    exact contDiffAt_snd.sub ((contDiffAt_const.mul ((h1.inner ℝ contDiffAt_snd).div
      (h1.norm_sq ℝ) (by simpa [sub_eq_zero] using hp))).smul h1)
  have h3 : ∀ p : E × E, turn e q p.1 p.2 = (ℝ ∙ (p.1 - q))ᗮ.reflection p.2 -
      (2 * (⟪e - q, (ℝ ∙ (p.1 - q))ᗮ.reflection p.2⟫ / ‖e - q‖ ^ 2)) • (e - q) := fun p =>
    reflection_orthogonal_eq (e - q) ((ℝ ∙ (p.1 - q))ᗮ.reflection p.2)
  simp only [h3]
  exact h2.sub ((contDiffAt_const.mul ((contDiffAt_const.inner ℝ h2).div_const _)).smul
    contDiffAt_const)

/-- The rotation of the first vector is trivial. -/
theorem turn_self (e q y : E) : turn e q e y = y := by
  simp [turn]

/-- The rotation carries the vector `v` to `e`. -/
theorem inner_turn {e q v : E} (he : ‖e‖ = ‖q‖) (hv : ‖v‖ = ‖q‖) (y : E) :
    ⟪e, turn e q v y⟫ = ⟪v, y⟫ := by
  have h : turn e q v v = e := by
    have h2 : (ℝ ∙ (e - q))ᗮ.reflection q = e := by
      have h := congrArg (ℝ ∙ (e - q))ᗮ.reflection (Submodule.reflection_sub he)
      rw [Submodule.reflection_reflection] at h
      exact h.symm
    show (ℝ ∙ (e - q))ᗮ.reflection ((ℝ ∙ (v - q))ᗮ.reflection v) = e
    rw [Submodule.reflection_sub hv, h2]
  have h' := (turn e q v).inner_map_map v y
  rwa [h] at h'

/-- **A loop of hypersurface germs is turned back.** If the gradients `ν t` of the functions `κ t`
at the origin form a loop of unit vectors at `e` which misses a vector of the sphere, a loop of
diffeomorphisms supported near the origin carries the function `κ t`, at the end mixed with the
linear one, to the coordinate along `e`. -/
theorem exists_loop_turning [FiniteDimensional ℝ E] {e q : E} (hq : ‖e‖ = ‖q‖) {ν : ℝ → E}
    (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ t, ‖ν t‖ = ‖q‖) (hνq : ∀ t, ν t ≠ q) (he : ⟪e, e⟫ = 1)
    (hν0 : ∀ t ≤ 0, ν t = e) (hνe : ∀ t, 1 / 2 ≤ t → ν t = e) {κ : ℝ → E → ℝ} {W : Set E}
    (hW : IsOpen W) (h0W : 0 ∈ W) (hκ : ContDiffOn ℝ ∞ (uncurry κ) (univ ×ˢ W))
    (hκ0 : ∀ t, κ t 0 = 0) (hκν : ∀ t, HasFDerivAt (κ t) (innerSL ℝ (ν t)) 0)
    (hκe : ∀ t ≤ 0, ∀ y ∈ W, κ t y = ⟪e, y⟫) {O : Set E} (hO : IsOpen O) (h0O : 0 ∈ O) :
    ∃ G : ℝ → E → E, IsSupportedFamily O G ∧ (∀ t, 1 ≤ t → ∀ x, G t x = x) ∧ (∀ t, G t 0 = 0) ∧
      ∀ᶠ y in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, ⟪e, G t y⟫ =
        (1 - Real.smoothTransition (2 * t - 1)) * κ t y +
          Real.smoothTransition (2 * t - 1) * ⟪e, y⟫ := by
  -- the gradients shrink to `e` off `q`
  let v : ℝ → ℝ → E := fun ρ t => e + ρ • (ν t - e)
  have hlt : ∀ t, ⟪ν t, q⟫ < ‖q‖ ^ 2 := fun t => by
    have h1 : 0 < ‖ν t - q‖ := norm_pos_iff.2 (sub_ne_zero.2 (hνq t))
    have h2 := norm_sub_sq_real (ν t) q
    rw [hν1] at h2
    nlinarith
  have hvq : ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ t, v ρ t ≠ q := fun ρ hρ t h => by
    have h1 := hlt t
    have h2 := hlt 0
    rw [hν0 0 le_rfl] at h2
    have h3 : ⟪v ρ t, q⟫ = ⟪e, q⟫ + ρ * (⟪ν t, q⟫ - ⟪e, q⟫) := by
      simp only [v, inner_add_left, inner_smul_left, inner_sub_left]
      simp
    rw [h, real_inner_self_eq_norm_sq] at h3
    have h4 := convex_Iio (‖q‖ ^ 2) h2 h1 (sub_nonneg.2 hρ.2) hρ.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Iio] at h4
    linarith
  let ρ : ℝ → ℝ := fun r => Real.smoothTransition (2 * r)
  let η : ℝ → ℝ := fun r => Real.smoothTransition (2 * r - 1)
  have hρI : ∀ r, ρ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hηs : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let g : ℝ → ℝ × E → E := fun r p =>
    turn e q (v (ρ r) p.1) p.2 + (η r * (1 - η p.1) * (κ p.1 p.2 - ⟪ν p.1, p.2⟫)) • e
  have hg : ∀ r t : ℝ, ∀ y ∈ W, ContDiffAt ℝ ∞ (uncurry g) (r, t, y) := fun r t y hy => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × E => v (ρ z.1) z.2.1) (r, t, y) :=
      (contDiff_const.add ((hρs.comp contDiff_fst).smul
        ((hν.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const))).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × E => z.2.2) (r, t, y) :=
      (contDiff_snd.comp contDiff_snd).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × E => κ z.2.1 z.2.2) (r, t, y) :=
      (hκ.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hy⟩)).comp (r, t, y)
        contDiffAt_snd
    have h4 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × E => ⟪ν z.2.1, z.2.2⟫) (r, t, y) :=
      (hν.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.inner ℝ h2
    have h5 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × E => turn e q (v (ρ z.1) z.2.1) z.2.2) (r, t, y) :=
      ContDiffAt.comp (r, t, y) (g := fun p : E × E => turn e q p.1 p.2)
        (f := fun z : ℝ × ℝ × E => (v (ρ z.1) z.2.1, z.2.2))
        (contDiffAt_turn e (hvq _ (hρI r) t)) (h1.prodMk h2)
    exact h5.add ((((hηs.comp contDiff_fst).contDiffAt).mul (contDiff_const.sub
      (hηs.comp (contDiff_fst.comp contDiff_snd))).contDiffAt).mul (h3.sub h4) |>.smul
        contDiffAt_const)
  let f : ℝ → ℝ × E → ℝ × E := fun r p => (p.1, g r p)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ (univ ×ˢ W)) := fun z hz =>
    ((contDiffAt_fst.comp z contDiffAt_snd).prodMk (hg z.1 z.2.1 z.2.2 hz.2.2)).contDiffWithinAt
  have hg0 : ∀ r t, g r (t, 0) = 0 := fun r t => by simp [g, hκ0]
  have hge : ∀ r t y, ν t = e → y ∈ W → (t ≤ 0 ∨ 1 ≤ t) → g r (t, y) = y := by
    intro r t y ht hy h
    have h1 : v (ρ r) t = e := by simp [v, ht]
    have h2 : η r * (1 - η t) * (κ t y - ⟪ν t, y⟫) = 0 := by
      rcases h with h | h
      · rw [hκe t h y hy, ht, sub_self, mul_zero]
      · rw [show η t = 1 from Real.smoothTransition.one_of_one_le (by linarith), sub_self,
          mul_zero, zero_mul]
    simp only [g, h1, h2, turn_self, zero_smul, add_zero]
  have hder : ∀ r t, HasFDerivAt (f r) ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((turn e q (v (ρ r) t)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ E))) (t, 0) := fun r t => by
    have h1 : HasFDerivAt (g r) (fderiv ℝ (g r) (t, 0)) (t, 0) :=
      (ContDiffAt.differentiableAt (ContDiffAt.comp (t, (0 : E)) (g := uncurry g)
        (f := fun p : ℝ × E => (r, p)) (hg r t 0 h0W) (contDiffAt_const.prodMk contDiffAt_id))
        (by simp)).hasFDerivAt
    set L := fderiv ℝ (g r) (t, 0)
    have h2 : ∀ a : ℝ, L (a, 0) = 0 := fun a => by
      have h : HasFDerivAt (fun s : ℝ => g r (s, 0)) (L.comp (.inl ℝ ℝ E)) t :=
        HasFDerivAt.comp (g := g r) t h1 (hasFDerivAt_prodMk_left t (0 : E))
      rw [funext (hg0 r)] at h
      exact DFunLike.congr_fun (h.unique (hasFDerivAt_const (0 : E) t)) a
    have h3 : ∀ y : E, L (0, y) = turn e q (v (ρ r) t) y := fun y => by
      have h : HasFDerivAt (fun y : E => g r (t, y)) (L.comp (.inr ℝ ℝ E)) 0 :=
        HasFDerivAt.comp (g := g r) (0 : E) h1 (hasFDerivAt_prodMk_right t (0 : E))
      have h' := (turn e q (v (ρ r) t)).toContinuousLinearEquiv.hasFDerivAt (x := 0) |>.add
        ((((hκν t).sub (innerSL ℝ (ν t)).hasFDerivAt).const_mul (η r * (1 - η t))).smul_const e)
      have h4 := DFunLike.congr_fun (h.unique h') y
      simpa using h4
    refine (hasFDerivAt_fst.prodMk h1).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    have h4 : L p = L (p.1, 0) + L (0, p.2) := by
      rw [← map_add]
      simp
    exact Prod.ext rfl (by simpa [h2, h3] using h4)
  -- the isotopy of the product with the line of times
  have hνA : ∀ t, t ≤ 0 ∨ 1 ≤ t → ν t = e := fun t h =>
    h.elim (hν0 t) fun h => hνe t (by linarith)
  obtain ⟨Θ, τ, hΘ, hside, -, hfix, -, -, hτ1, -, hnear⟩ :=
    exists_supportedFamily_extending_fixing (K := Icc (0 : ℝ) 1 ×ˢ {(0 : E)})
      (isCompact_Icc.prod isCompact_singleton) (isOpen_univ.prod hW)
      (fun p hp => ⟨mem_univ _, by rw [show p.2 = 0 from hp.2]; exact h0W⟩) hf
      (fun p hp => Prod.ext rfl (by simp [f, g, ρ, η, v, turn_self]))
      (isOpen_univ.prod hO) isOpen_empty (fun _ _ h => h.1.elim)
      (fun r _ p hp p' hp' h => Prod.ext (congrArg Prod.fst h :)
        ((show p.2 = 0 from hp.2).trans (show p'.2 = 0 from hp'.2).symm))
      (fun r _ p hp => by
        obtain ⟨t, y⟩ := p
        obtain rfl : y = 0 := hp.2
        rw [(hder r t).fderiv]
        exact Function.Bijective.prodMap bijective_id (turn e q (v (ρ r) t)).bijective)
      (fun r _ p hp => .inl ⟨mem_univ _, by
        obtain ⟨t, y⟩ := p
        obtain rfl : y = 0 := hp.2
        show g r (t, 0) ∈ O
        rwa [hg0]⟩)
      (A₀ := {p : ℝ × E | p.1 ≤ 0 ∨ 1 ≤ p.1})
      ((isClosed_le continuous_fst continuous_const).union
        (isClosed_le continuous_const continuous_fst))
      (fun r _ p hp => Prod.ext rfl (hge r p.1 p.2 (hνA _ hp.1) hp.2.2 hp.1))
      (fun r _ p _ hp => hp)
  have hfst : ∀ r p, (Θ r p).1 = p.1 := fun r p => by
    have h := hside (.fst ℝ ℝ E) p.1 (1, 0) rfl
      (by simp) (fun _ _ _ _ => Iff.rfl) r p
    simpa [sub_eq_zero] using h
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfst' : ∀ r p, (Θ' r p).1 = p.1 := fun r p => by
    rw [← hfst r (Θ' r p), (hinv r p).2]
  have h1t : ∀ t, 1 ≤ t → ∀ x, (Θ 1 (t, x)).2 = x := fun t ht x => by
    rw [hfix 1 (t, x) (.inr ht)]
  obtain ⟨-, -, -, C, hC, hCO, hCf⟩ := id hΘ
  refine ⟨fun t y => (Θ 1 (t, y)).2, ⟨contDiff_snd.comp (hΘ.contDiff 1), fun x => ?_,
    ⟨fun t y => (Θ' 1 (t, y)).2, contDiff_snd.comp (hΘ'.contDiff 1), fun t x => ⟨?_, ?_⟩⟩,
    Prod.snd '' C, hC.image continuous_snd, ?_, fun t x hx => ?_⟩, h1t, fun t => ?_, ?_⟩
  · show (Θ 1 (0, x)).2 = x
    rw [hfix 1 (0, x) (.inl le_rfl)]
  · have h : ((t, (Θ 1 (t, x)).2) : ℝ × E) = Θ 1 (t, x) := Prod.ext (hfst 1 (t, x)).symm rfl
    show (Θ' 1 (t, (Θ 1 (t, x)).2)).2 = x
    rw [h, (hinv 1 _).1]
  · have h : ((t, (Θ' 1 (t, x)).2) : ℝ × E) = Θ' 1 (t, x) := Prod.ext (hfst' 1 (t, x)).symm rfl
    show (Θ 1 (t, (Θ' 1 (t, x)).2)).2 = x
    rw [h, (hinv 1 _).2]
  · rintro _ ⟨p, hp, rfl⟩
    exact (hCO hp).2
  · show (Θ 1 (t, x)).2 = x
    rw [hCf 1 (t, x) fun h => hx ⟨_, h, rfl⟩]
  · show (Θ 1 (t, 0)).2 = 0
    by_cases ht : t ≤ 0 ∨ 1 ≤ t
    · rw [hfix 1 (t, 0) ht]
    · rw [not_or, not_le, not_le] at ht
      rw [hnear.self_of_nhdsSet (t, 0) ⟨⟨ht.1.le, ht.2.le⟩, rfl⟩ 1]
      exact hg0 _ t
  · refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h := (continuous_swap.tendsto ((0 : E), t)).eventually
      (eventually_nhdsSet_iff_forall.1 hnear (t, 0) ⟨ht, rfl⟩)
    filter_upwards [h] with p hp
    have h1 : (Θ 1 (p.2, p.1)).2 = g 1 (p.2, p.1) := by
      have := congrArg Prod.snd (hp 1)
      rwa [hτ1] at this
    have h2 : v (ρ 1) p.2 = ν p.2 := by
      simp [v, ρ, Real.smoothTransition.one_of_one_le]
    have h3 : η 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [h1]
    simp only [g, h2, h3, inner_add_right, inner_smul_right, he, inner_turn hq (hν1 p.2)]
    rcases le_total p.2 (1 / 2) with h4 | h4
    · rw [show η p.2 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        show Real.smoothTransition (2 * p.2 - 1) = 0 from
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · rw [hνe p.2 h4]
      ring

end FurtherTheory.FloerNaturality

end
