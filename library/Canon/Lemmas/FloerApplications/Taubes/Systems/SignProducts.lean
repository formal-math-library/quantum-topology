/-
The signs at an end of a curve, in any frame.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.CanonicalSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndFramings
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowRules
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedFramings

/-!
# The signs at an end

At an end of a curve there are several signs: that of a framing, those of slow changes of the limit,
and that of a system that becomes complex linear. Their product does not depend on the frame. If the
framing is canonical and the limit can be changed to a complex linear one, then it is one.

## Main definition

* `FarFloer.Taubes.HasSignProduct`: the product of the signs at an end.

## Main results

* `FarFloer.Taubes.AreLoopSigns.mul_eq_of_isCanonicalFraming`: canonical framings.
* `FarFloer.Taubes.AreLoopSigns.eventually_hasSignProduct`: such products exist.
* `FarFloer.Taubes.HasSignProduct.exists_hasEndSign`: **the product in a frame that turns**.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Set
open FurtherProofs.InstantonKnot (BorderFunction)
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Frame

variable {u : ℝ → ℂ}

/-- A loop in a turning frame, from the same loop in the frame of the orbit. -/
theorem framedLoop_eq {c : ℝ} (hc : c ≠ 0) (φ : ℝ) (hu : Differentiable ℝ u)
    (B : ℝ → ℂ →L[ℝ] ℂ) : framedLoop c φ u B = framedLoop 1 (φ / c) u (framedLoop c 0 1 B) := by
  rw [framedLoop_framedLoop c _ 0 hu (u' := 1) (differentiable_const 1) (by simp), add_zero,
    mul_div_cancel₀ _ hc]
  simp

variable (h1 : ∀ t, ‖u t‖ = 1)

include h1

/-- **Turning systems** in a frame that turns. -/
theorem turn_turningSystem (c δ θ : ℝ) (τ : ℤˣ) (A : ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder (ℝ × ℝ)) :
    (turningSystem c δ τ A b).turn θ u =
      turningSystem c δ τ (framedLoop 1 θ u A) (b.turn θ u) := by
  have h2 (t x : ℝ) (z : ℂ) : framedLoop 1 θ u (fun t => A t - x •
        (A t - complexPart (A t) + (δ * c) • .id ℝ ℂ)) t z = framedLoop 1 θ u A t z - x •
          (framedLoop 1 θ u A t z - complexPart (framedLoop 1 θ u A t) z + (δ * c) • z) := by
    have h3 : conj (u t) * u t = 1 := by
      rw [conj_mul', h1]
      simp
    simp only [complexPart_framedLoop, framedLoop_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, real_smul, ofReal_one, ofReal_mul]
    linear_combination (-(x : ℂ) * δ * c * z) * h3
  refine congrArg₂ (CylinderSystem.mk · · _) (funext fun p => ContinuousLinearMap.ext fun z => ?_)
    (funext fun σ => funext fun t => ContinuousLinearMap.ext fun z => ?_)
  · exact h2 p.2 _ z
  · by_cases h : σ = τ
    · simp [turningSystem, h]
    · simpa [turningSystem, h] using h2 t 1 z

variable (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1)

include hu hp

/-- Loops are nondegenerate if they are so in a frame that turns. -/
theorem isNondegeneratePotential_of_framedLoop {θ : ℝ} {A : ℝ → ℂ →L[ℝ] ℂ}
    (hA : IsSymmetricLoop (framedLoop 1 θ u A))
    (hA' : IsNondegeneratePotential (framedLoop 1 θ u A)) :
    IsSymmetricLoop A ∧ IsNondegeneratePotential A := by
  let v (t : ℝ) : ℂ := conj (u (t + -θ))
  have hv : ContDiff ℝ ∞ v := conjCLE.contDiff.comp (hu.comp (contDiff_id.add contDiff_const))
  have hv' : Periodic v 1 := fun t => by simp only [v, add_right_comm t 1, hp _]
  have h2 (t : ℝ) : ‖v t‖ = 1 := by simp [v, h1]
  have h3 : (fun t => u (t + -θ) * v t) = 1 := funext fun t => by
    simp only [v]
    rw [mul_conj', h1]
    simp
  have h4 : framedLoop 1 (-θ) v (framedLoop 1 θ u A) = A := by
    rw [framedLoop_framedLoop 1 _ θ (hv.differentiable (by simp)) (hu.differentiable (by simp)) h1,
      h3]
    refine funext fun t => ContinuousLinearMap.ext fun z => ?_
    simp [framedLoop_apply]
  rw [← h4]
  exact ⟨hA.framedLoop hv hv' h2 _, hA'.framedLoop hv h2 hv' _⟩

/-- Framings in the frame at an end, from those in the frame of the orbit. -/
theorem isFraming_turnedBorder_div {c : ℝ} (hc : c ≠ 0) (φ : ℝ) {B : ℝ → ℂ →L[ℝ] ℂ}
    {b : Border CylinderField CylinderField} (hb : b.IsFraming (cylinderOperator (switchedPotential
      (framedLoop c 0 1 B) fun t => complexPart (framedLoop c 0 1 B t))) cylinderFields
        cylinderFields cylinderForms) :
    (turnedBorder (φ / c) u b).IsFraming (cylinderOperator (switchedPotential (framedLoop c φ u B)
      fun t => complexPart (framedLoop c φ u B t))) cylinderFields cylinderFields
        cylinderForms := by
  have h2 := framedLoop_eq hc φ (hu.differentiable (by simp)) B
  have h3 : (fun t => complexPart (framedLoop c φ u B t)) =
      framedLoop 1 (φ / c) u fun t => complexPart (framedLoop c 0 1 B t) :=
    funext fun t => by rw [h2, complexPart_framedLoop]
  rw [h3, h2]
  exact isFraming_turnedBorder hu hp h1 (φ / c) hb

end Frame

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {A : ℝ → ℂ →L[ℝ] ℂ} {Q : ℝ → ℝ → ℂ →L[ℝ] ℂ} {δ N r : ℝ}
  {g : Border CylinderField CylinderField} {E F : ℝ → ℤ}

variable (σ₀) in
/-- The product of the signs at an end is `z`: of a slow change from zero to the weight `r`, of the
framing `g`, of the slow change along the loops `Q`, and of the system `ℓ`. -/
def HasSignProduct (r N : ℝ) (Q : ℝ → ℝ → ℂ →L[ℝ] ℂ) (g : Border CylinderField CylinderField)
    (ℓ : CylinderSystem) (z : ℤ) : Prop :=
  ∃ (E F : ℝ → ℤ) (s : ℤ), AreSlowSigns σ₀ (Icc 0 r) (fun x t => Q 0 t - x • .id ℝ ℂ) E ∧
    AreSlowSigns σ₀ (Icc 0 N) Q F ∧ HasEndSign σ₀ r (Q 0) g s ∧
      E 0 * E r * s * (F 0 * F N) * ℓ.signBy σ₀ = z

private theorem sub_zero_smul (A : ℝ → ℂ →L[ℝ] ℂ) : (fun t => A t - (0 : ℝ) • .id ℝ ℂ) = A :=
  funext fun t => (congrArg (A t - ·) (zero_smul ℝ _)).trans (sub_zero _)

variable (hσ : AreLoopSigns σ₀ dg)

include hσ

/-- **The sign of a canonical framing** is that of a slow change to a complex linear loop. -/
theorem AreLoopSigns.mul_eq_of_isCanonicalFraming (hg : IsCanonicalFraming A g) (hδ : 0 < δ)
    (hN : 0 ≤ N) (hQ : Continuous fun q : ℝ × ℝ => Q q.1 q.2) (hQ0 : Q 0 = A)
    (hQN : ∀ t z, Q N t (I * z) = I * Q N t z)
    (hQA : ∀ x ∈ Icc 0 δ, ∀ y ∈ Icc 0 N, IsSymmetricLoop (Q y) ∧
      IsNondegeneratePotential fun t => Q y t - x • .id ℝ ℂ)
    (hE : AreSlowSigns σ₀ (Icc 0 δ) (fun x t => A t - x • .id ℝ ℂ) E)
    (hF : AreSlowSigns σ₀ (Icc 0 N) Q F) :
    ∀ᶠ r in 𝓝[>] 0, ∀ s, HasEndSign σ₀ r A g s → E 0 * E r * s = F 0 * F N := by
  have h1 : Convex ℝ (Icc 0 δ ×ˢ Icc 0 N) := (convex_Icc 0 δ).prod (convex_Icc 0 N)
  obtain ⟨G, hG⟩ := hσ.exists_areSlowSigns (K := Icc 0 δ ×ˢ Icc 0 N)
    (A := fun x t => Q x.2 t - x.1 • .id ℝ ℂ) (isCompact_Icc.prod isCompact_Icc) h1
    (((hQ.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)) (by fun_prop)).sub
      (by fun_prop)).continuousOn) fun x hx => by
        obtain ⟨h2, h3⟩ := hQA x.1 hx.1 x.2 hx.2
        exact ⟨isSymmetricLoop_sub_smul h2 _, h3⟩
  obtain ⟨r₁, hr₁, h2⟩ := hσ.hasEndSign_canonical hg hδ hN hQ hQ0 hQN hQA hG
  have h0 : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ.le
  have h0' : (0 : ℝ) ∈ Icc 0 N := left_mem_Icc.2 hN
  have h3 := hG.comp (φ := fun x : ℝ => (x, (0 : ℝ))) (L := Icc 0 δ)
    (contDiff_id.prodMk contDiff_const) (.prodMk_right 0) fun x hx => ⟨hx, h0'⟩
  have h4 := hG.comp (φ := fun y : ℝ => ((0 : ℝ), y)) (L := Icc 0 N)
    (contDiff_const.prodMk contDiff_id) (.prodMk_left 0) fun x hx => ⟨h0, hx⟩
  simp only [hQ0] at h3
  have h5 : AreSlowSigns σ₀ (Icc 0 N) Q fun y => G (0, y) :=
    (funext fun y => sub_zero_smul (Q y)) ▸ h4
  filter_upwards [Ioo_mem_nhdsGT hr₁, Ioc_mem_nhdsGT hδ] with r hr hr' s hs
  rw [hE.mul_eq_mul h3 (convex_Icc _ _) h0 ⟨hr'.1.le, hr'.2⟩, hF.mul_eq_mul h5 (convex_Icc _ _) h0'
    (right_mem_Icc.2 hN)]
  have h6 := hG.1 (0, N) ⟨h0, right_mem_Icc.2 hN⟩
  linear_combination G (0, 0) * G (0, N) * h2 r hr s hs - G (0, 0) * G (r, 0) * s * h6

/-- For small weights there is a product of the signs. -/
theorem AreLoopSigns.eventually_hasSignProduct (hN : 0 ≤ N)
    (hQ : Continuous fun q : ℝ × ℝ => Q q.1 q.2)
    (hQ' : ∀ y ∈ Icc 0 N, IsSymmetricLoop (Q y) ∧ IsNondegeneratePotential (Q y))
    (hg : g.IsFraming (cylinderOperator (switchedPotential (Q 0) fun t => complexPart (Q 0 t)))
      cylinderFields cylinderFields cylinderForms) {ℓ : CylinderSystem} (hℓ : ℓ.IsRegular) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ z : ℤˣ, HasSignProduct σ₀ r N Q g ℓ z := by
  obtain ⟨h1, h2⟩ := hQ' 0 (left_mem_Icc.2 hN)
  obtain ⟨F, hF⟩ := hσ.exists_areSlowSigns isCompact_Icc (convex_Icc 0 N) hQ.continuousOn hQ'
  obtain ⟨δ, h3, hδ⟩ :=
    ((eventually_isNondegeneratePotential_sub h1).and self_mem_nhdsWithin).exists
  obtain ⟨E, hE⟩ := hσ.exists_areSlowSigns_sub h1 h2 fun x hx => (h3 x hx).1
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  obtain ⟨s, hs, h4, -⟩ := hσ.exists_hasEndSign h1 h3 hg hr
  have h5 := hE.1 0 (left_mem_Icc.2 (hr.1.trans hr.2).le)
  have h6 := hE.1 r ⟨hr.1.le, hr.2.le⟩
  have h7 := hF.1 0 (left_mem_Icc.2 hN)
  have h8 := hF.1 N (right_mem_Icc.2 hN)
  have h9 {x y : ℤ} (hx : x * x = 1) (hy : y * y = 1) : x * y * (x * y) = 1 := by
    linear_combination y * y * hx + hy
  obtain ⟨z, hz⟩ := IsUnit.of_mul_eq_one _
    (h9 (h9 (h9 (h9 h5 h6) h4) (h9 h7 h8)) (hσ.signBy_mul_self hℓ))
  exact ⟨z, E, F, s, hE.mono (Icc_subset_Icc_right hr.2.le), hF, hs, hz.symm⟩

/-- **The product in a frame that turns.** -/
theorem HasSignProduct.exists_hasEndSign {c ε : ℝ} {b : ValueBorder (ℝ × ℝ)} {z : ℤ}
    (h : HasSignProduct σ₀ r N Q g (turningSystem c ε 1 (Q N) b) z)
    (hb : (turningSystem c ε 1 (Q N) b).IsRegular) (hr : 0 ≤ r) (hN : 0 ≤ N) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1) {θ : ℝ}
    (hE : AreSlowSigns σ₀ (Icc 0 r) (fun x t => framedLoop 1 θ u (Q 0) t - x • .id ℝ ℂ) E)
    (hF : AreSlowSigns σ₀ (Icc 0 N) (fun y => framedLoop 1 θ u (Q y)) F) :
    ∃ s, HasEndSign σ₀ r (framedLoop 1 θ u (Q 0)) (turnedBorder θ u g) s ∧
      E 0 * E r * s * (F 0 * F N) *
        (turningSystem c ε 1 (framedLoop 1 θ u (Q N)) (b.turn θ u)).signBy σ₀ = z := by
  obtain ⟨E', F', s, hE', hF', hs, rfl⟩ := h
  obtain ⟨e, he, he1, h2, h3, h4⟩ := hσ.exists_turn hu hp h1 θ
  refine ⟨_, h4 hs, ?_⟩
  have h5 := h3 hE'
  simp only [framedLoop_sub_smul_id h1] at h5
  have h6 : e ((turningSystem c ε 1 (Q N) b).limit (-1)) = 1 := he1 _ fun t z => by
    have h7 : (turningSystem c ε 1 (Q N) b).limit (-1) t = complexPart (Q N t) -
        (ε * c) • .id ℝ ℂ := by
      simp only [turningSystem, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
      module
    rw [h7]
    simp only [sub_apply, complexPart_commutes, smul_apply, ContinuousLinearMap.id_apply, real_smul]
    ring
  have h7 : (turningSystem c ε 1 (Q N) b).limit 1 = Q N := by simp [turningSystem]
  rw [hE.mul_eq_mul h5 (convex_Icc _ _) (left_mem_Icc.2 hr) (right_mem_Icc.2 hr),
    hF.mul_eq_mul (h3 hF') (convex_Icc _ _) (left_mem_Icc.2 hN) (right_mem_Icc.2 hN),
    ← turn_turningSystem h1, (h2 _ hb).2, h6, h7, sub_zero_smul]
  have h8 := he (Q 0)
  have h9 := he fun t => Q 0 t - r • .id ℝ ℂ
  have h10 := he (Q N)
  generalize e (Q 0) = x at *
  generalize e (Q N) = y at *
  generalize e (fun t => Q 0 t - r • .id ℝ ℂ) = z at *
  generalize (turningSystem c ε 1 (Q N) b).signBy σ₀ = w
  linear_combination E' 0 * E' r * s * (F' 0 * F' N) * w * (z * z * y * y * h8 + y * y * h9 + h10)

end FarFloer.Taubes
