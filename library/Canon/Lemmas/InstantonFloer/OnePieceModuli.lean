/-
The moduli space over a family of one piece is that over one cobordism.
-/
import Canon.Lemmas.InstantonFloer.SplitLink.Perturbation
import Canon.Lemmas.FurtherProofs.SingularSigns.OnePiece

/-!
# The moduli space of one piece

A family of cobordisms in which one piece moves has one normalised translation.  Its moduli space is
that over the cobordism at this translation: the gauge classes of the solutions between gauge
representatives of the two critical points.

## Main results

* `SingularInstanton.CobordismData.isSmoothSection_reference`: the connection that joins two
  connections of the ends is smooth.
* `SingularInstanton.TranslationFamily.mem_moduliSpace_iff_isInstanton`: **the moduli space** of one
  piece.
-/

open scoped ContDiff Quaternion Topology
open Metric (sphere)

namespace SingularInstanton

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

/-- The connection that joins two connections of the configuration spaces is smooth. -/
theorem CobordismData.isSmoothSection_reference (c : CobordismData S a₁ a₀)
    (h₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (h₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) :
    IsSmoothSection c.complement fun t =>
      restrict (c.complement t) (reference c.model M₁ M₀ β₁ β₀ t) := by
  obtain ⟨hm1, hm2, hm3⟩ := c.isSingularModelAlong.1
  have hcut : ∀ {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      {f : ℍ[ℝ] → ℍ[ℝ]} {s : ℝ → ℝ} {p : ℝ × ℍ[ℝ]}, SmoothOn f Γ.complement → ContDiff ℝ ∞ s →
      (‖p.2‖⁻¹ • p.2 ∈ Γ.complement ∨ s =ᶠ[𝓝 p.1] 0) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => s q.1 • f (‖q.2‖⁻¹ • q.2)) p :=
    fun {n Γ f s p} hf hs hp => by
      rcases hp with hp | hp
      · exact (hs.comp contDiff_fst).contDiffAt.smul (hf.contDiffAt_cylinder
          Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter p hp)
      · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.eventually hp] with q hq
        simp [hq]
  have hcase : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1 →
      (‖p.2‖⁻¹ • p.2 ∈ Γ₁.complement ∨ (fun t => Real.smoothTransition (-t)) =ᶠ[𝓝 p.1] 0) ∧
        (‖p.2‖⁻¹ • p.2 ∈ Γ₀.complement ∨ (fun t => Real.smoothTransition (t - 1)) =ᶠ[𝓝 p.1] 0) :=
    fun p hp => by
      constructor
      · rcases le_or_gt p.1 0 with h | h
        · exact Or.inl (c.complement_of_nonpos h ▸ hp)
        · exact Or.inr ((eventually_gt_nhds h).mono fun t ht =>
            Real.smoothTransition.zero_of_nonpos (by linarith))
      · rcases le_or_gt 1 p.1 with h | h
        · exact Or.inl (c.complement_of_one_le h ▸ hp)
        · exact Or.inr ((eventually_lt_nhds h).mono fun t ht =>
            Real.smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨hm1.congr fun p hp => ?_, fun a => ?_, fun t x => ?_⟩
  · simp [restrict, reference]
  · have hs₁ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (-t) :=
      Real.smoothTransition.contDiff.comp contDiff_neg
    have hs₀ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - 1) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    refine ((hm2 a).add fun p hp => ((hcut (h₁.2.1 a) hs₁ (hcase p hp).1).add
      (hcut (h₀.2.1 a) hs₀ (hcase p hp).2)).contDiffWithinAt).congr fun p hp => ?_
    simp only [restrict, Set.indicator_of_mem (show ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1 from hp)]
    simp [reference]
  · refine ⟨?_, fun hx => by simp [restrict, hx], fun a => ⟨?_, fun hx => by simp [restrict, hx]⟩⟩
    · have := (hm3 t x).1
      simpa [restrict, reference] using this
    · by_cases hx : x ∈ c.complement t
      · have e := ((hm3 t x).2.2 a).1
        have e₁ : (Real.smoothTransition (-t) • (β₁ - M₁) a x).re = 0 := by
          rcases le_or_gt t 0 with h | h
          · have := (h₁.2.2.1 x (c.complement_of_nonpos h ▸ hx)).2 a
            rw [Quaternion.re_smul, show ((β₁ - M₁) a x).re = 0 from this, smul_zero]
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
            rfl
        have e₀ : (Real.smoothTransition (t - 1) • (β₀ - M₀) a x).re = 0 := by
          rcases le_or_gt 1 t with h | h
          · have := (h₀.2.2.1 x (c.complement_of_one_le h ▸ hx)).2 a
            rw [Quaternion.re_smul, show ((β₀ - M₀) a x).re = 0 from this, smul_zero]
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
            rfl
        simp only [restrict, Set.indicator_of_mem hx] at e ⊢
        rw [show (reference c.model M₁ M₀ β₁ β₀ t).2 a x = (c.model t).2 a x +
          (Real.smoothTransition (-t) • (β₁ - M₁) a x +
            Real.smoothTransition (t - 1) • (β₀ - M₀) a x) from rfl,
          Quaternion.re_add, Quaternion.re_add, e, e₁, e₀, add_zero, add_zero]
      · simp [restrict, hx]

namespace TranslationFamily

variable {N : ℕ} {i : Fin N} {hI : ({i} : Finset (Fin N)).Nonempty}
  {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}

/-- **The moduli space of one piece.**  If the cobordism of the family at the only normalised
translation has the data `c`, the points of the moduli space are the gauge classes of the solutions
over the cobordism with the data `c`, between gauge representatives of the two critical points. -/
theorem mem_moduliSpace_iff_isInstanton (h : IsFamilyBetween {i} hI W G P A₀ a₁ a₀)
    (c : CobordismData S a₁ a₀) {τ : parameterSpace {i}} (hW : W τ = c.complement)
    (hG : G τ = c.metric) (hP : P τ = c.perturbation) (hA₀ : A₀ τ = c.model) {O : Set PairPath} :
    (τ, O) ∈ moduliSpace {i} hI W G P A₀ a₁ a₀ β₁ β₀ ↔
      ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A, c.IsInstanton B₁ B₀ A ∧
        O = cobordismGaugeOrbit c.complement A := by
  refine (and_iff_right h).trans (exists_congr fun B₁ => and_congr_right fun h₁ =>
    exists_congr fun B₀ => and_congr_right fun h₀ => exists_congr fun A =>
      and_congr ⟨fun hA => hA.isInstanton hW hG hP hA₀, fun hA => ?_⟩ (by rw [← hW]))
  obtain ⟨B, T, -, -, -, h2, -⟩ := h
  obtain ⟨P', h3, -⟩ := h2 τ
  obtain ⟨-, -, -, -, ⟨hT, -, -, hm⟩, -⟩ := id h3
  have hs : movedSurface B {i} T τ = S := by
    rw [hG] at hm
    exact (hm.subset c.isOrbifoldMetricAlong hT.1).antisymm
      (c.isOrbifoldMetricAlong.subset hm c.isSurface.1)
  have hr : TranslationFamily.reference {i} hI A₀ τ M₁ M₀ B₁ B₀ =
      SingularInstanton.reference c.model M₁ M₀ B₁ B₀ := by
    have hτ : τ.1 i = 0 := (Finset.sum_eq_single i (fun j _ hj => τ.2.1 j (by simpa using hj))
      (by simp)).symm.trans τ.2.2
    funext t
    simp [TranslationFamily.reference, SingularInstanton.reference, lower, upper, hτ, ← hA₀]
  refine ⟨⟨_, P', h3, ?_⟩, ?_, ?_, ?_⟩
  · rw [hs, hW, hG, hA₀]
    exact hA.1
  · have h5 := hA.2.1.1.smul_add (c.isSmoothSection_reference h₁.2.1.1 h₀.2.1.1) 1
    rw [hW]
    convert h5 using 1
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ c.complement t <;> simp [restrict, hx]
  · rw [hr, hW, hG, hP, hA₀]
    exact hA.2.1
  · rw [hW, hG, hP]
    exact hA.2.2

end TranslationFamily

end SingularInstanton
