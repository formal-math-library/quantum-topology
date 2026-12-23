/-
Coherence of the operators of a chord depends only on the orientations that they carry.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentNecks

/-!
# Coherence and the signs of operators

The closed disc glued from a capping and a cocapping operator of a chord changes its sign with the
sign of each of the two operators.  So coherence of a pair stays when its operators are exchanged
for others that carry the same orientation.

## Main results

* `KnotContact.EndOperator.HasGluedSign.of_hasSign`: another first operator at a neck.
* `KnotContact.areCoherent_iff_of_hasSign`: coherence depends only on the orientations.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace EndOperator

variable {C C' D : EndOperator} {r : Vec} {R : ℝ} {κ σ : ℤˣ}

private theorem isOver_trans {Z : EndProblem} (h : Z.IsOver D) (h' : D.toProblem.IsOver C) :
    Z.IsOver C := by
  obtain ⟨ρ, hρ⟩ := h.eq_top
  obtain ⟨ρ', hρ'⟩ := h'.eq_top
  exact ⟨h.1, h.2, h.3, max ρ ρ',
    fun s hs => (hρ.1 s ((le_max_left _ _).trans hs)).trans (hρ'.1 s ((le_max_right _ _).trans hs)),
    fun z hz hs => (hρ.2 z hz ((le_max_left _ _).trans hs)).trans
      (hρ'.2 z hz ((le_max_right _ _).trans hs))⟩

/-- Each of two operators with the same end has the sign of the other one against it. -/
theorem IsCap.hasSign_symm (hC : C.IsCap r) (hD : D.IsCap r) (ho : D.toProblem.IsOver C)
    (h : D.toProblem.HasSign C r σ) : C.toProblem.HasSign D r σ := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨S⟩⟩ := hC.exists_realisation
  have h2 := (EndProblem.hasSign_self S hC.isFramed).trans S hC.isFramed hD.isFramed ho
    hC.isFramed.isComparable.isOver hC.isFramed.isComparable.isFramed h
  rwa [one_mul] at h2

/-- **Another first operator at a neck**, with the same end: the sign of the glued disc changes by
the sign of the operator. -/
theorem HasGluedSign.of_hasSign (hκ : C.HasGluedSign C' r R κ) (hC : C.IsCap r) (hD : D.IsCap r)
    (ho : D.toProblem.IsOver C) (h : D.toProblem.HasSign C r σ) :
    D.HasGluedSign C' r R (κ * σ) := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨S⟩⟩ := hD.exists_realisation
  obtain ⟨ρ₀, hF₀, hB₀⟩ := ho.eq_top
  have ho' : C.toProblem.IsOver D :=
    ⟨hC.isFramed.1, hC.isFramed.2.1, hC.isFramed.2.2.1, ρ₀, fun s hs => (hF₀ s hs).symm,
      fun z hz hs => (hB₀ z hz hs).symm⟩
  obtain ⟨δ₀, hδ₀, h0⟩ := hκ
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ, η, hη, h0⟩ := h0 δ hδ N A M
  obtain ⟨L, hL0, hL⟩ : ∃ L ≥ 0, ρ₀ < Real.exp L :=
    ⟨max ρ₀ 0, le_max_right _ _, by linarith [le_max_left ρ₀ 0, Real.add_one_le_exp (max ρ₀ 0)]⟩
  refine ⟨Λ + L, η, hη, fun φ Z τ lam ρ F B hφ hφN hZ hu hs hi hp hc hst => ?_⟩
  have hlam := hst.lam_pos
  have hfar {x : ℝ} (hx : Real.exp (-Λ) * ρ ≤ lam * x) : ρ₀ < x := by
    refine hL.trans_le (le_of_mul_le_mul_left (le_trans ?_ hx) hlam)
    have h3 := hst.inner
    rw [Real.exp_add, mul_assoc] at h3
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos Λ), mul_comm lam]
    exact h3
  have hρ : 0 < ρ := (mul_pos (Real.exp_pos _) hlam).trans_le hst.inner
  have hmem {z : ℂ} (hz : Real.exp (-Λ) * ρ ≤ lam * ‖z‖) :
      Real.exp (-(Λ + L)) * ρ ≤ lam * ‖z‖ := by
    refine le_trans ?_ hz
    gcongr
    linarith
  have h2 := hs.trans S hD.isFramed hC.isFramed ho' hZ.isOver hZ.isFramed
    (hC.hasSign_symm hD ho h)
  have h3 := h0 φ Z (τ * σ) lam ρ F B hφ hφN ⟨isOver_trans hZ.isOver ho, hZ.isFramed, h2.1,
    hZ.image_far⟩ hu h2 hi hp ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
    (hst.mono (by linarith) le_rfl)
  · rwa [mul_comm τ, ← mul_assoc] at h3
  · have h4 := hfar hs.1
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    rw [← hF₀ s h4.le]
    exact hc.frame s ⟨hmem hs.1, hs.2⟩
  · have h4 := hfar hs.1
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    have h5 : D.frame =ᶠ[𝓝 s] C.frame := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt h4] with t ht
      exact hF₀ t ht.le
    rw [← h5.deriv_eq]
    exact hc.deriv s ⟨hmem hs.1, hs.2⟩
  · have h4 := hB₀ z hz.1.2 (hfar hz.1.1).le
    rw [← h4]
    exact hc.potential z ⟨⟨hmem hz.1.1, hz.1.2⟩, hz.2⟩

/-- Operators with the same end agree far out. -/
theorem IsStaticBeyond.isOver {J : Phase → Phase →L[ℝ] Phase} {U : ℂ → Phase}
    {right left : (Fin 3 → ℝ) →L[ℝ] Vec} {R₁ R₂ : ℝ} (h : C.IsStaticBeyond J U right left R₁)
    (h' : D.IsStaticBeyond J U right left R₂) (hD : D.IsFramed r) : D.toProblem.IsOver C := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1, max R₁ R₂, fun s hs => ?_, fun z hz hs => ?_⟩
  · have h1 := (le_max_left _ _).trans hs
    have h2 := (le_max_right _ _).trans hs
    rcases abs_cases s with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 h2
    · exact (h'.2.1 s h2).trans (h.2.1 s h1).symm
    · exact (h'.2.2.1 s (by linarith)).trans (h.2.2.1 s (by linarith)).symm
  · exact ContinuousLinearMap.ext fun v => (h'.2.2.2 z hz ((le_max_right _ _).trans hs) v).trans
      (h.2.2.2 z hz ((le_max_left _ _).trans hs) v).symm

end EndOperator

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}
  {C C' D D' : EndOperator}

/-- Operators of a chord that are glued with the sign one are coherent. -/
theorem EndOperator.HasGluedSign.areCoherent {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}
    (h : C.HasGluedSign D (c.radial J) R 1) (hN : C.IsNeck D (c.radial J) R ρ Θ)
    (hD : IsCocapping J c D) : AreCoherent J c C D :=
  areCoherent_iff.2 ⟨hD.2.2.1.2, fun _ hR => h.exists_hasClosedSign_neck hN hR.isStatic⟩

/-- Coherence stays with another capping operator that carries the same orientation. -/
theorem AreCoherent.of_capping (h : AreCoherent J c C D) (hK : HasMorseLinkChords K p)
    (hC : IsCapping J c C) (hC' : IsCapping J c C') (hD : IsCocapping J c D)
    (hs : C'.toProblem.HasSign C (c.radial J) 1) : AreCoherent J c C' D := by
  obtain ⟨ρ, Θ, hN⟩ := hC'.exists_isNeck hK hD
  obtain ⟨R, hN, h1⟩ := (hN.and (h.eventually_hasGluedSign hK hC hD)).exists
  obtain ⟨R₁, h2⟩ := hC.2.1.2
  obtain ⟨R₂, h3⟩ := hC'.2.1.2
  have h4 := h1.of_hasSign (hC.isCap hK) (hC'.isCap hK) (h2.isOver h3 hC'.2.2) hs
  rw [mul_one] at h4
  exact h4.areCoherent hN hD

/-- Coherence stays with another cocapping operator that carries the same orientation. -/
theorem AreCoherent.of_cocapping (h : AreCoherent J c C D) (hK : HasMorseLinkChords K p)
    (hC : IsCapping J c C) (hD : IsCocapping J c D) (hD' : IsCocapping J c D')
    (hs : D'.toProblem.HasSign D (c.radial J) 1) : AreCoherent J c C D' := by
  have hCc := hC.isCap hK
  have hDc := hD.isCap hK
  have hDc' := hD'.isCap hK
  -- the equations of the first operator must not read the origin when it is turned about
  obtain ⟨ε, hε, hE, hs'⟩ := hCc.exists_raised
  have hf := hCc.forms_raised_mem hε
  obtain ⟨_, h1⟩ := hC.exists_isOpposite hD
  obtain ⟨_, h2⟩ := hC.exists_isOpposite hD'
  replace h1 : (C.raised ε).IsOpposite D _ := ⟨h1.1, h1.2, h1.3, h1.4, h1.5⟩
  replace h2 : (C.raised ε).IsOpposite D' _ := ⟨h2.1, h2.2, h2.3, h2.4, h2.5⟩
  have hi := hC.index_add hD
  have hi' := hC.index_add hD'
  obtain ⟨_, _, n1⟩ := h1.exists_isNeck hE hDc hD.2.2.2.2 hi
  obtain ⟨_, _, n2⟩ := h1.symm.exists_isNeck hDc hE hf ((add_comm _ _).trans hi)
  obtain ⟨_, _, n3⟩ := h2.exists_isNeck hE hDc' hD'.2.2.2.2 hi'
  obtain ⟨_, _, n4⟩ := h2.symm.exists_isNeck hDc' hE hf ((add_comm _ _).trans hi')
  obtain ⟨_, _, n5⟩ := hC.exists_isNeck hK hD'
  obtain ⟨R, n1, h3⟩ := (n1.and (h.eventually_hasGluedSign hK hC hD)).exists
  obtain ⟨R', n2, n4⟩ := (n2.and n4).exists
  obtain ⟨R'', n3, n5⟩ := (n3.and n5).exists
  obtain ⟨_, h4⟩ := hD.2.2.1.2
  obtain ⟨_, h5⟩ := hD'.2.2.1.2
  have h6 := (((h3.congr hCc hE rfl rfl hs').symm n1 n2).of_hasSign hDc hDc'
    (h4.isOver h5 hD'.2.2.2.1) hs).symm n4 n3
  have h7 := h6.congr hE hCc rfl rfl (hCc.hasSign_symm hE
    ⟨hE.isFramed.1, hE.isFramed.2.1, hE.isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩ hs')
  have h8 : -((-1) ^ D'.index * (-((-1) ^ (C.raised ε).index * 1) * 1)) = (1 : ℤˣ) := by
    rw [mul_one, mul_one, mul_neg, neg_neg, ← pow_add, add_comm]
    exact (congrArg _ hi').trans (by norm_num)
  rw [h8] at h7
  exact h7.areCoherent n5 hD'

/-- **Coherence depends only on the orientations** that the two operators of a chord carry. -/
theorem areCoherent_iff_of_hasSign (hK : HasMorseLinkChords K p) (hC : IsCapping J c C)
    (hC' : IsCapping J c C') (hD : IsCocapping J c D) (hD' : IsCocapping J c D')
    (hCs : C'.toProblem.HasSign C (c.radial J) 1) (hDs : D'.toProblem.HasSign D (c.radial J) 1) :
    AreCoherent J c C D ↔ AreCoherent J c C' D' := by
  obtain ⟨_, h1⟩ := hC.2.1.2
  obtain ⟨_, h2⟩ := hC'.2.1.2
  obtain ⟨_, h3⟩ := hD.2.2.1.2
  obtain ⟨_, h4⟩ := hD'.2.2.1.2
  exact ⟨fun h => (h.of_capping hK hC hC' hD hCs).of_cocapping hK hC' hD hD' hDs,
    fun h => (h.of_capping hK hC' hC hD' ((hC.isCap hK).hasSign_symm (hC'.isCap hK)
      (h1.isOver h2 hC'.2.2) hCs)).of_cocapping hK hC hD' hD ((hD.isCap hK).hasSign_symm
        (hD'.isCap hK) (h3.isOver h4 hD'.2.2.2.1) hDs)⟩

end KnotContact

end
