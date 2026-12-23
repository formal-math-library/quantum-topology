/-
Tangencies, straightness and admissible levels under affine changes of height.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Affine changes of height

A diffeomorphism of space under which the height changes by an affine map carries tangencies to
tangencies, with the sign multiplied by the factor of the height. Admissible levels stay
admissible at the new heights, and if vertical lines go to vertical lines straight balls stay
straight. So a question about a cut may be read in the chart of the cut.

## Main results

* `HandleCalculus.Gamma4.isTangency_image_affine_iff`
* `HandleCalculus.Gamma4.IsStraight.image_affine`,
  `HandleCalculus.Gamma4.IsAdmissible.image_affine`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {a s : ℝ}

/-- The inverse changes the height by the inverse map. -/
theorem symm_snd_of_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2) (p : ℂ × ℝ) :
    (L.symm p).2 = -a / s + s⁻¹ * p.2 := by
  have h := hL (L.symm p)
  rw [L.apply_symm_apply] at h
  rw [h]
  field_simp
  ring

/-- Tangencies are carried along. -/
theorem IsTangency.image_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2) {x : ℂ × ℝ} {τ : ℝ}
    (h : IsTangency B x τ) : IsTangency (L '' B) (L x) (s * τ) := by
  obtain ⟨φ, rfl, hx, hh, hτ⟩ := h
  rw [← image_trans, isTangency_image_iff]
  have hd : HasFDerivAt (fun p => ballFun φ (L.symm p))
      ((fderiv ℝ (ballFun φ) x).comp (fderiv ℝ L.symm (L x))) (L x) := by
    have h1 : HasFDerivAt (ballFun φ) (fderiv ℝ (ballFun φ) x) (L.symm (L x)) := by
      rw [L.symm_apply_apply]
      exact ((contDiff_ballFun φ).differentiable (by simp) x).hasFDerivAt
    exact h1.comp (L x) (L.symm.contDiff.differentiable (by simp) (L x)).hasFDerivAt
  have hsnd : ∀ v, (fderiv ℝ L.symm (L x) v).2 = s⁻¹ * v.2 := fun v => by
    have h1 : HasFDerivAt (fun p => (L.symm p).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ L.symm (L x))) (L x) :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp (L x)
        (L.symm.contDiff.differentiable (by simp) (L x)).hasFDerivAt
    have h2 : HasFDerivAt (fun p => (L.symm p).2) (s⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ) (L x) := by
      simp only [symm_snd_of_affine hs hL]
      exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_mul s⁻¹).const_add (-a / s)
    simpa using DFunLike.congr_fun (h1.unique h2) v
  have key : ∀ v, fderiv ℝ (ballFun (φ.trans L)) (L x) v =
      s⁻¹ * v.2 * fderiv ℝ (ballFun φ) x (0, 1) := fun v => by
    rw [show ballFun (φ.trans L) = fun p => ballFun φ (L.symm p) from rfl, hd.fderiv,
      ContinuousLinearMap.comp_apply,
      show fderiv ℝ L.symm (L x) v = ((fderiv ℝ L.symm (L x) v).1, 0) +
        (fderiv ℝ L.symm (L x) v).2 • ((0 : ℂ), (1 : ℝ)) by simp,
      map_add, map_smul, hh, zero_add, smul_eq_mul, hsnd]
  refine ⟨?_, fun b => by simp [key], ?_⟩
  · show ballFun φ (L.symm (L x)) = 0
    rwa [L.symm_apply_apply]
  · rw [key, mul_one]
    field_simp
    exact hτ

/-- **Tangencies of the image.** -/
theorem isTangency_image_affine_iff (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2) {x : ℂ × ℝ}
    {τ : ℝ} : IsTangency (L '' B) (L x) (s * τ) ↔ IsTangency B x τ := by
  refine ⟨fun h => ?_, fun h => h.image_affine hs hL⟩
  have h' := h.image_affine (inv_ne_zero hs) (symm_snd_of_affine hs hL)
  rwa [symm_image_image, L.symm_apply_apply, inv_mul_cancel_left₀ hs] at h'

/-- Straight balls stay straight when vertical lines go to vertical lines. -/
theorem IsStraight.image_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2)
    (hv : ∀ (x : ℂ) (z z' : ℝ), (L (x, z)).1 = (L (x, z')).1) (h : IsStraight A B) :
    IsStraight (A.image fun z => a + s * z) (L '' B) := by
  obtain ⟨w, hw, hA⟩ := h
  have hfr : frontier (L '' B) = L '' frontier B := (L.toHomeomorph.image_frontier B).symm
  refine ⟨|s| * w, mul_pos (abs_pos.2 hs) hw, fun b hb x' z' hz => ?_⟩
  obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨⟨x, z⟩, e⟩ := L.surjective (x', z')
  obtain rfl : z' = a + s * z := by
    have := hL (x, z)
    rw [show L (x, z) = (x', z') from e] at this
    exact this
  have e' : L (x, b) = (x', a + s * b) := Prod.ext
    (by rw [hv x b z, show L (x, z) = _ from e]) (by rw [hL])
  have hz' : |z - b| ≤ w := by
    rw [show a + s * z - (a + s * b) = s * (z - b) by ring, abs_mul] at hz
    exact le_of_mul_le_mul_left hz (abs_pos.2 hs)
  have hLi : Injective ⇑L := L.injective
  rw [hfr, ← show L (x, z) = _ from e, ← e', hLi.mem_set_image, hLi.mem_set_image]
  exact hA b hbA x z hz'

/-- **Admissible levels stay admissible.** -/
theorem IsAdmissible.image_affine (hs : s ≠ 0) (hL : ∀ p, (L p).2 = a + s * p.2)
    (h : IsAdmissible A B) : IsAdmissible (A.image fun z => a + s * z) (L '' B) := by
  have hinj : Injective fun z => a + s * z := fun z z' e => mul_left_cancel₀ hs (add_left_cancel e)
  have hA : ∀ p, (L p).2 ∈ A.image (fun z => a + s * z) ↔ p.2 ∈ A := fun p => by
    rw [hL]; exact hinj.mem_finset_image
  have hback : ∀ {x τ}, IsTangency (L '' B) (L x) τ → IsTangency B x (τ / s) := fun {x τ} hτ =>
    (isTangency_image_affine_iff hs hL).1 (by rwa [mul_div_cancel₀ _ hs])
  have hfr : frontier (L '' B) = L '' frontier B := (L.toHomeomorph.image_frontier B).symm
  refine ⟨fun b hb y τ hy hyb => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, L x = y := L.surjective y
    obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.1 hb
    exact h.1 b hbA x _ (hback hy) (hinj ((hL x).symm.trans hyb))
  rw [hfr]
  rintro _ ⟨x, hx, rfl⟩ hxA
  rw [hA] at hxA
  have hsheet : L '' sheet A B x = sheet (A.image fun z => a + s * z) (L '' B) (L x) := by
    have e : L '' (frontier B ∩ {p | p.2 ∉ A}) =
        frontier (L '' B) ∩ {p | p.2 ∉ A.image fun z => a + s * z} := by
      rw [hfr, image_inter (f := ⇑L) L.injective]
      congr 1
      ext y
      obtain ⟨p, rfl⟩ : ∃ p, L p = y := L.surjective y
      exact ⟨fun ⟨q, hq, e⟩ => L.injective e ▸ fun hm => hq ((hA q).1 hm),
        fun hm => ⟨p, fun hp => hm ((hA p).2 hp), rfl⟩⟩
    have := L.toHomeomorph.image_connectedComponentIn (show x ∈ frontier B ∩ {p | p.2 ∉ A} from
      ⟨hx, hxA⟩)
    unfold sheet
    rw [← e]
    exact this
  have hss : 0 < s * s := mul_self_pos.2 hs
  rcases h.2 x hx hxA with ⟨σ, hσ⟩ | ⟨z₀, ε, hc, hsign, hside⟩
  · refine Or.inl ⟨σ * s, fun y hy τ hτ => ?_⟩
    rw [← hsheet] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [show σ * s * τ = s * s * (σ * (τ / s)) by field_simp]
    exact mul_pos hss (hσ q hq _ (hback hτ))
  · refine Or.inr ⟨a + s * z₀, ε, ?_, fun y hy τ hτ => ?_, ?_⟩
    · have e : sheet (A.image fun z => a + s * z) (L '' B) (L x) ∩ Prod.snd ⁻¹' {a + s * z₀} =
          L '' (sheet A B x ∩ Prod.snd ⁻¹' {z₀}) := by
        rw [← hsheet, image_inter (f := ⇑L) L.injective]
        congr 1
        ext y
        obtain ⟨p, rfl⟩ : ∃ p, L p = y := L.surjective y
        exact ⟨fun hp => ⟨p, hinj ((hL p).symm.trans hp), rfl⟩,
          fun ⟨q, hq, e⟩ => by
            obtain rfl := L.injective e
            simp only [mem_preimage, mem_singleton_iff] at hq ⊢
            rw [hL, hq]⟩
      rw [e]
      exact hc.image L L.continuous.continuousOn
    · rw [← hsheet] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hL, show ε * (a + s * q.2 - (a + s * z₀)) * τ = s * s * (ε * (q.2 - z₀) * (τ / s)) by
        field_simp; ring]
      exact mul_pos hss (hsign q hq _ (hback hτ))
    · have hcl : closure (sheet (A.image fun z => a + s * z) (L '' B) (L x)) =
          L '' closure (sheet A B x) := by
        rw [← hsheet]; exact (L.toHomeomorph.image_closure _).symm
      rcases lt_or_gt_of_ne hs with hs' | hs'
      · refine hside.symm.imp ?_ ?_ <;>
        · intro hside p hp hpA
          rw [hcl] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          have := hside q hq ((hA q).1 hpA)
          rw [hL]
          nlinarith [this]
      · refine hside.imp ?_ ?_ <;>
        · intro hside p hp hpA
          rw [hcl] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          have := hside q hq ((hA q).1 hpA)
          rw [hL]
          nlinarith [this]

end HandleCalculus.Gamma4

end
