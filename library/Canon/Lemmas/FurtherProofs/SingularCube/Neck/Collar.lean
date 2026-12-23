/-
The odd neck has a collar along which a surface does not change.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EquationCollar
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Surface

/-!
# The collar of the odd neck

If the odd neck is transverse to a surface then it has a collar along which the equation of the
surface does not change.  Where the surface stands still and the neck is transverse to the line, the
collar can go along the line.

## Main result

* `FurtherProofs.SingularCube.IsNeckMap.exists_collar`
-/

open Function Manifold Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace IsNeckMap

variable {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {F : ℝ × (Circle × ℂ) → ℝ}
  (hj : IsNeckMap K ε j F) {S : Set (ℝ × (Circle × ℂ))} {ι : Type*}
  {U : ι → Set (ℝ × (Circle × ℂ))} {f : ι → ℝ × (Circle × ℂ) → ℂ}
include hj

/-- **The collar of the neck.**  Along it the equation of the surface does not change, for any
equation `φ` of the link.  It goes along the line over the closed part `C` of the solid torus, where
the neck is transverse to the line and the surface stands still. -/
theorem exists_collar (h : IsEquationSystem (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) S U f)
    (hS : IsClosed S) (hU : ∀ p, ∃ i, p ∈ U i)
    (hJ : IsEquationSystem ((𝓡 1).prod (𝓡 2)) (j ⁻¹' S) (fun i => j ⁻¹' U i) fun i => f i ∘ j)
    (Θ : (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2))
    {φ : Circle × S2 → ℂ}
    (hΘ : ∀ i u, j (Θ u) ∈ U i → IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i ∘ j ∘ Θ) φ u)
    {O : Set (ℝ × (Circle × ℂ))} (hO : IsOpen O) (hjO : range j ⊆ O) {C : Set (Circle × ℂ)}
    (hC : IsClosed C) (hCF : ∀ u, (j u).2 ∈ C →
      ∀ᶠ v in 𝓝 u, 0 < (j v).1 * deriv (fun t => F (t, (j v).2)) (j v).1)
    (hCf : ∀ u, (j u).2 ∈ C → ∀ i, j u ∈ U i → ∃ g : Circle × ℂ → ℂ,
      IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (f i) (g ∘ Prod.snd) (j u)) :
    ∃ (c : ℝ × (Circle × S2) → ℝ × (Circle × ℂ)) (δ : ℝ), InjOn c (Ioo (-1) 1 ×ˢ univ) ∧ 0 < δ ∧
      (∀ u, c (0, u) = j (Θ u)) ∧ ∀ p : ℝ × (Circle × S2), p.1 ∈ Ioo (-1 : ℝ) 1 → c p ∈ O ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
          (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ c p ∧ (F (c p) < 0 ↔ p.1 < 0) ∧
        (∀ i, c p ∈ U i → IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) (f i ∘ c)
          (fun q => φ q.2) p) ∧
        ((c p).2 ∈ C → (c p).2 = (j (Θ p.2)).2 ∧
          ((j (Θ p.2)).1 < 0 ∧ (c p).1 = (j (Θ p.2)).1 - δ * p.1 ∨
            0 < (j (Θ p.2)).1 ∧ (c p).1 = (j (Θ p.2)).1 + δ * p.1)) := by
  have hΘd (u : Circle × S2) := (Θ.isLocalDiffeomorph u).bijective_mfderiv (by simp)
  have hΘm (u : Circle × S2) := Θ.contMDiff.mdifferentiableAt (x := u) (by simp)
  have hk := hj.contMDiff.comp Θ.contMDiff
  -- the part of the neck over which the collar goes along the line
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Circle × S2), Q = {v | 0 < (j (Θ v)).1 *
      deriv (fun t => F (t, (j (Θ v)).2)) (j (Θ v)).1 ∧ ∀ i, j (Θ v) ∈ U i →
        ∃ g : Circle × ℂ → ℂ, IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (f i)
          (g ∘ Prod.snd) (j (Θ v))} := ⟨_, rfl⟩
  have hCQ : {v | (j (Θ v)).2 ∈ C} ⊆ interior Q := fun v hv => mem_interior_iff_mem_nhds.2 <| by
    obtain ⟨i, hi⟩ := hU (j (Θ v))
    obtain ⟨g, hg⟩ := hCf _ hv i hi
    filter_upwards [Θ.continuous.continuousAt.eventually (hCF _ hv),
      hk.continuous.continuousAt.eventually (hg.eventually.and ((h.isOpen i).eventually_mem hi))]
      with w h1 h2
    exact hQ ▸ ⟨h1, fun l hl => ⟨g, (h.isConformalAt hl h2.2).trans h2.1⟩⟩
  obtain ⟨W, hW, hCW, hWQ⟩ := normal_exists_closure_subset
    (hC.preimage (continuous_snd.comp hk.continuous)) isOpen_interior hCQ
  have hWQ' {v : Circle × S2} (hv : v ∈ closure W) := hQ ▸ interior_subset (hWQ hv)
  have hk1 : Continuous fun v => (j (Θ v)).1 := continuous_fst.comp hk.continuous
  obtain ⟨δ, c, hδ, hc0, hci, hcW, hcW', hc⟩ := h.exists_collar_prod hS
    (fun p _ => mem_iUnion.2 (hU p)) hj.contMDiff_equation hk (hj.injective.comp Θ.injective)
    (fun u => by
      rw [mfderiv_comp u (hj.contMDiff.mdifferentiableAt (by simp)) (hΘm u)]
      exact (hj.injective_mfderiv (Θ u)).comp (hΘd u).1) (by simp)
    (fun u => hj.preimage_zero.ge (mem_range_self (Θ u))) (fun u => hj.mfderiv_ne_zero (Θ u))
    (fun i u hi hs => by
      rw [← comp_assoc, mfderiv_comp u (((hJ.contMDiffOn i).contMDiffAt
        ((hJ.isOpen i).mem_nhds hi)).mdifferentiableAt (by simp)) (hΘm u)]
      exact (hJ.surjective hi hs).comp (hΘd u).2) hO
    (fun u => hjO (mem_range_self (Θ u)))
    (C := closure W ∩ {v | 0 ≤ (j (Θ v)).1}) (C' := closure W ∩ {v | (j (Θ v)).1 ≤ 0})
    (isClosed_closure.inter (isClosed_le continuous_const hk1))
    (isClosed_closure.inter (isClosed_le hk1 continuous_const))
    (fun v hv => (pos_iff_pos_of_mul_pos (hWQ' hv.1).1).1 (hv.2.lt_of_ne fun h0 => by
      simpa [← h0] using (hWQ' hv.1).1))
    (fun v hv => (neg_iff_neg_of_mul_pos (hWQ' hv.1).1).1 (hv.2.lt_of_ne fun h0 => by
      simpa [h0] using (hWQ' hv.1).1))
    fun v hv => (hWQ' (hv.elim And.left And.left)).2
  -- the points of a short collar over the closed part come from that part
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v ∈ univ, (c (s, v)).2 ∈ C → v ∈ W := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun v _ => ?_
    have hcv : ContinuousAt c (0, v) := (hc (0, v) (by simp)).2.1.contMDiffAt.continuousAt
    by_cases hv : (j (Θ v)).2 ∈ C
    · filter_upwards [continuousAt_snd.eventually (hW.eventually_mem (hCW hv))] with p hp _ using hp
    · filter_upwards [hcv.snd.eventually (hC.isOpen_compl.eventually_mem (by simpa [hc0]))]
        with p hp hp' using absurd hp' hp
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨κ, hκ, hκ1, hκr⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ r :=
    ⟨min 1 r, lt_min one_pos hr0, min_le_left _ _, min_le_right _ _⟩
  have hκs {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : κ * s ∈ Ioo (-1 : ℝ) 1 ∧ |κ * s| < r := by
    have h2 : |κ * s| < κ := by
      rw [abs_mul, abs_of_pos hκ]
      exact mul_lt_of_lt_one_right hκ (abs_lt.2 hs)
    exact ⟨abs_lt.1 (h2.trans_le hκ1), h2.trans_le hκr⟩
  refine ⟨fun p => c (κ * p.1, p.2), δ * κ, fun p hp q hq hpq => ?_, by positivity, fun u => ?_,
    fun p hp => ?_⟩
  · have h2 := hci ⟨(hκs hp.1).1, mem_univ _⟩ ⟨(hκs hq.1).1, mem_univ _⟩ hpq
    exact Prod.ext (mul_left_cancel₀ hκ.ne' (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2
  · simp [hc0]
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 κ hκ.ne')
  have hρ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) ∞ fun p : ℝ × (Circle × S2) => (κ * p.1, p.2) :=
    IsLocalDiffeomorph.prodMap L.toDiffeomorph.isLocalDiffeomorph
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  obtain ⟨h2, h3, h4, -, -, h5⟩ := hc (κ * p.1, p.2) (hκs hp).1
  refine ⟨h2, (hρ p).comp _ _ h3, h4.trans (smul_neg_iff_of_pos_left hκ), fun i hi => ?_,
    fun hpC => ?_⟩
  · obtain ⟨k, hk⟩ := hU (j (Θ p.2))
    exact ((h5 i k hi hk).comp hρ.contMDiff).trans ((hΘ k p.2 hk).comp contMDiff_snd)
  have hpW := subset_closure (hr (by simpa using (hκs hp).2) _ (mem_univ _) hpC)
  have h6 := (hWQ' hpW).1
  obtain h7 | h7 := le_total 0 (j (Θ p.2)).1
  · have h8 := hcW _ (hκs hp).1 _ ⟨hpW, h7⟩
    exact ⟨(Prod.ext_iff.1 h8).2, .inr ⟨h7.lt_of_ne fun h0 => by simp [← h0] at h6,
      (Prod.ext_iff.1 h8).1.trans (by rw [mul_assoc]; rfl)⟩⟩
  · have h8 := hcW' _ (hκs hp).1 _ ⟨hpW, h7⟩
    exact ⟨(Prod.ext_iff.1 h8).2, .inl ⟨h7.lt_of_ne fun h0 => by simp [h0] at h6,
      (Prod.ext_iff.1 h8).1.trans (by rw [mul_assoc]; rfl)⟩⟩

end IsNeckMap

end FurtherProofs.SingularCube
