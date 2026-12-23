/-
Elements of a closed group near the identity as products of two exponentials.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# Products of two exponentials

If the Lie algebra of a closed group in a finite-dimensional normed algebra is the sum of two
subspaces `V` and `W`, then every element of the group near `1` is `exp X * exp Z` with `X ∈ V` and
`Z ∈ W`.

## Main results

* `FurtherTheory.SecondHomology.eventually_exists_exp_mul_exp`
-/

open Filter Topology NormedSpace

noncomputable section

namespace FurtherTheory.SecondHomology

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- If the Lie algebra of a closed group is the sum of two subspaces, every element of the group
near `1` is the product of an exponential of either. -/
theorem eventually_exists_exp_mul_exp (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) {V W : Submodule ℝ 𝔸}
    (hVW : ∀ X, X ∈ V ⊔ W ↔ X ∈ Gauge.lieAlgebra G) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), g ∈ G → ∃ X ∈ V, ∃ Z ∈ W, exp X * exp Z = g := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨C, hC⟩ := (V ⊔ W).exists_isCompl
  let add : V × W →ₗ[ℝ] (V ⊔ W : Submodule ℝ 𝔸) :=
    (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  obtain ⟨s, hs⟩ := add.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => by
    obtain ⟨v, hv, w, hw, h⟩ := Submodule.mem_sup.1 x.2
    exact ⟨(⟨v, hv⟩, ⟨w, hw⟩), Subtype.ext h⟩)
  let π := (V ⊔ W).projectionOnto C hC
  let P : 𝔸 →L[ℝ] 𝔸 := LinearMap.toContinuousLinearMap ((V ⊔ W).subtype ∘ₗ π)
  let PV : 𝔸 →L[ℝ] 𝔸 :=
    LinearMap.toContinuousLinearMap (V.subtype ∘ₗ LinearMap.fst ℝ V W ∘ₗ s ∘ₗ π)
  let PW : 𝔸 →L[ℝ] 𝔸 :=
    LinearMap.toContinuousLinearMap (W.subtype ∘ₗ LinearMap.snd ℝ V W ∘ₗ s ∘ₗ π)
  have hsum : ∀ a, PV a + PW a = P a := fun a =>
    congrArg Subtype.val (LinearMap.congr_fun hs (π a))
  have hPid : ∀ a ∈ V ⊔ W, P a = a := fun a ha => by
    simp [P, π, Submodule.projectionOnto_apply_left hC ⟨a, ha⟩]
  set Φ : 𝔸 → 𝔸 := fun a => exp (PV a) * exp (PW a) * exp (a - P a) with hΦ
  have hexp : ∀ q : 𝔸 →L[ℝ] 𝔸, HasStrictFDerivAt (fun a => exp (q a)) q 0 := fun q => by
    have h := (show HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (q 0) by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).comp 0 q.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hd : HasStrictFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    refine (((hexp PV).mul' (hexp PW)).mul' (hexp (1 - P))).congr_fderiv
      (ContinuousLinearMap.ext fun a => ?_)
    have h : a - P a + (PW a + PV a) = a := by rw [add_comm (PW a), hsum, sub_add_cancel]
    simpa [map_zero] using h
  set e := hd.toOpenPartialHomeomorph Φ with he
  have hsrc : (0 : 𝔸) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ 0 = 1 := by simp [hΦ]
  have htgt : (1 : 𝔸) ∈ e.target := hΦ0 ▸ e.map_source hsrc
  have hsymm : Tendsto e.symm (𝓝 1) (𝓝 0) := by
    have h := e.continuousAt_symm htgt
    have h0 := e.left_inv hsrc
    rw [show e 0 = Φ 0 from rfl, hΦ0] at h0
    rwa [ContinuousAt, h0] at h
  have hu : Tendsto (fun g => e.symm g - P (e.symm g)) (𝓝 1) (𝓝 0) := by
    simpa using hsymm.sub ((P.continuous.tendsto 0).comp hsymm)
  have hmem : ∀ {Y}, Y ∈ V ⊔ W → exp (-Y) ∈ G := fun {Y} hY => by
    simpa using (hVW Y).1 hY (-1)
  filter_upwards [e.open_target.mem_nhds htgt, hu.eventually
    (Gauge.eventually_eq_zero_of_exp_mem hcl hinv C fun X hX hXg =>
      Submodule.disjoint_def.1 hC.disjoint X ((hVW X).2 hXg) hX)] with g hg h0 hgG
  set a := e.symm g with ha
  have hga : exp (PV a) * exp (PW a) * exp (a - P a) = g := e.right_inv hg
  have hV : PV a ∈ V := (s (π a)).1.2
  have hW : PW a ∈ W := (s (π a)).2.2
  have haC : a - P a ∈ C := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC]
    refine Subtype.ext ?_
    exact (congrArg Subtype.val (map_sub π a (P a))).trans
      (sub_eq_zero.2 (hPid _ (π a).2).symm)
  have hzero : a - P a = 0 := h0 haC <| by
    have h := mul_mem (hmem (Submodule.mem_sup_right hW)) (mul_mem
      (hmem (Submodule.mem_sup_left hV)) hgG)
    rwa [← hga, mul_assoc (exp (PV a)), ← mul_assoc (exp (-PV a)), exp_neg_mul_exp, one_mul,
      ← mul_assoc, exp_neg_mul_exp, one_mul] at h
  exact ⟨_, hV, _, hW, by rwa [hzero, exp_zero, mul_one] at hga⟩

end FurtherTheory.SecondHomology
