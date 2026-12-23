/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Loop
import Canon.Lemmas.Teichmuller.Penner.RegionPair

/-!
# Generators of a piece at a point of a seam

The deck elements of the loops about `0` and `1` at a given point over `1 / 2`, and their relation
with the lifts of the two closed half-planes.
-/

open UpperHalfPlane Topology Filter Set Surface.PointPush
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {R : Set ℍ}
  {q : ℍ → ℂ}

/-- The generators at a given point over `1 / 2`. -/
theorem exists_generators_at (hq : IsPieceChart Δ R q) (hp : IsUniformization Δ p)
    (hR : IsOpen R) (hconn : IsPreconnected R) {x : ℍ} (hx : x ∈ R) (hxb : q x = pantsBase) :
    ∃ A ∈ Δ, ∃ B ∈ Δ,
      (∃ L : C(I, ℍ), L 0 = x ∧ L 1 = A • x ∧ ∀ t, L t ∈ R ∧ q (L t) = pantsLoopZero t) ∧
      (∃ L : C(I, ℍ), L 0 = x ∧ L 1 = B • x ∧ ∀ t, L t ∈ R ∧ q (L t) = pantsLoopOne t) ∧
      ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
        ∃ h ∈ Subgroup.closure {A, B}, ∀ w : ℍ, γ • w = h • w := by
  obtain ⟨x₀, hx₀, hx₀b, A, hA, B, hB, -, -, ⟨LA, hA0, hA1, hLA⟩, ⟨LB, hB0, hB1, hLB⟩, hgen⟩ :=
    hq.exists_generators hp hR hconn ⟨x, hx⟩
  obtain ⟨δ, hδ, hδx⟩ := (hq.apply_eq_iff x₀ hx₀ x hx).1 (hx₀b.trans hxb.symm)
  have hδR : ∀ z ∈ R, δ • z ∈ R := hq.smul_mem δ hδ x₀ hx₀ (hδx ▸ hx)
  have hδR' : ∀ z ∈ R, δ⁻¹ • z ∈ R := hq.smul_mem δ⁻¹ (Δ.inv_mem hδ) x hx (by
    rw [← hδx, inv_smul_smul]; exact hx₀)
  have hconj : ∀ (g : SL(2, ℝ)) (z : ℍ), (δ * g * δ⁻¹) • z = δ • g • δ⁻¹ • z := fun g z => by
    rw [mul_smul, mul_smul]
  have hmove : ∀ {g : SL(2, ℝ)} {L : C(I, ℍ)} {γ : Path pantsBase pantsBase}, L 0 = x₀ →
      L 1 = g • x₀ → (∀ t, L t ∈ R ∧ q (L t) = γ t) →
      ∃ L : C(I, ℍ), L 0 = x ∧ L 1 = (δ * g * δ⁻¹) • x ∧ ∀ t, L t ∈ R ∧ q (L t) = γ t := by
    intro g L γ h0 h1 hL
    refine ⟨⟨fun t => δ • L t, (continuous_const_smul δ).comp L.continuous⟩, ?_, ?_, fun t =>
      ⟨hδR _ (hL t).1, (hq.apply_smul hδ (hL t).1 (hδR _ (hL t).1)).trans (hL t).2⟩⟩
    · show δ • L 0 = x
      rw [h0, hδx]
    · show δ • L 1 = _
      rw [h1, hconj, ← hδx, inv_smul_smul]
  refine ⟨δ * A * δ⁻¹, Δ.mul_mem (Δ.mul_mem hδ hA) (Δ.inv_mem hδ), δ * B * δ⁻¹,
    Δ.mul_mem (Δ.mul_mem hδ hB) (Δ.inv_mem hδ), hmove hA0 hA1 hLA, hmove hB0 hB1 hLB,
    fun γ hγ z hz hγz => ?_⟩
  obtain ⟨h, hh, e⟩ := hgen (δ⁻¹ * γ * δ) (Δ.mul_mem (Δ.mul_mem (Δ.inv_mem hδ) hγ) hδ) (δ⁻¹ • z)
    (hδR' z hz) (by rw [mul_smul, mul_smul, smul_inv_smul]; exact hδR' _ hγz)
  have hcl : ∀ g ∈ Subgroup.closure ({A, B} : Set SL(2, ℝ)),
      δ * g * δ⁻¹ ∈ Subgroup.closure ({δ * A * δ⁻¹, δ * B * δ⁻¹} : Set SL(2, ℝ)) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [Subgroup.subset_closure (Or.inl rfl), Subgroup.subset_closure (Or.inr rfl)]
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using inv_mem ha
  refine ⟨_, hcl h hh, fun w => ?_⟩
  rw [hconj, ← e, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]

/-- The end map at `0` through the given point, with the first generator as its turn. -/
theorem exists_endMap_at (hq : IsPieceChart Δ R q) (hp : IsUniformization Δ p) {x : ℍ}
    (hx : x ∈ R) (hxb : q x = pantsBase) {A : SL(2, ℝ)} (hA : A ∈ Δ) {L : C(I, ℍ)} (hL0 : L 0 = x)
    (hL1 : L 1 = A • x) (hL : ∀ t, L t ∈ R ∧ q (L t) = pantsLoopZero t) :
    ∃ E, IsEndMap Δ R q E A ∧ x ∈ range E := by
  have hb : q x = 1 / 2 := hxb
  obtain ⟨E, γ, hE, w, hw⟩ := hq.exists_endMap hx (by rw [hb]; norm_num)
  have := Cube.contractibleSpace_unitInterval
  have e := hq.eq_of_lift I L
    ⟨fun t : I => E (turn w t), E.continuous.comp (continuous_turn.comp
      (continuous_const.prodMk continuous_subtype_val))⟩ (fun t => (hL t).1) (fun t => hE.mem _)
    (fun t => by
      show q (L t) = q (E (turn w (t : ℝ)))
      rw [(hL t).2, hE.apply_eq, turn, Complex.exp_add, ← hE.apply_eq, hw, hb]
      simp [pantsLoopZero, Circle.loop, Circle.coe_exp]
      ring_nf) 0 (by
      show L 0 = E (turn w ((0 : I) : ℝ))
      rw [hL0, Set.Icc.coe_zero, turn_zero, hw])
  have h1 : A • x = γ • x := by
    rw [← hL1, e]
    show E (turn w ((1 : I) : ℝ)) = _
    rw [Set.Icc.coe_one, hE.turn_eq, hw]
  exact ⟨E, hE.congr hA (hp.smul_eq_smul hA hE.mem_group h1), w, hw⟩

/-- The loop about `1` in coordinates. -/
theorem coe_pantsLoopOne (t : I) :
    (pantsLoopOne t : ℂ) = 1 - 1 / 2 * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  simp [pantsLoopOne, Circle.loop, Circle.coe_exp]
  ring_nf

/-- It runs below `1` first. -/
theorem pantsLoopOne_im (t : I) :
    (pantsLoopOne t : ℂ).im = -(Real.sin (2 * Real.pi * t) / 2) := by
  rw [coe_pantsLoopOne, Complex.sub_im, Complex.one_im, zero_sub,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- **The second generator** carries the lift of the upper half-plane to that of the lower one
across the seam beyond `1`. -/
theorem smul_eq_of_sideLifts (hq : IsPieceChart Δ R q) {x : ℍ} {B : SL(2, ℝ)} (hB : B ∈ Δ)
    {L : C(I, ℍ)} (hL0 : L 0 = x) (hL1 : L 1 = B • x)
    (hL : ∀ t, L t ∈ R ∧ q (L t) = pantsLoopOne t) {F : C(sidePart 1, ℍ)}
    {F' : C(sidePart (-1), ℍ)} (hF : ∀ w, F w ∈ R ∧ q (F w) = w)
    (hF' : ∀ w, F' w ∈ R ∧ q (F' w) = w)
    (hx : ∀ w : sidePart 1, (w : ℂ) = 1 / 2 → F w = x)
    (hx' : ∀ w : sidePart (-1), (w : ℂ) = 1 / 2 → F' w = x) {w : sidePart 1} {w' : sidePart (-1)}
    (hw : (w : ℂ) = 3 / 2) (hw' : (w' : ℂ) = 3 / 2) : F' w' = B • F w := by
  have hbase : ((pantsBase : ↥twicePuncturedPlane) : ℂ) = 1 / 2 := rfl
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : (pantsLoopOne half : ℂ) = 3 / 2 := by
    rw [coe_pantsLoopOne, show 2 * Real.pi * (half : ℝ) = Real.pi by simp [half]; ring,
      Complex.exp_pi_mul_I]
    norm_num
  have hne : ∀ t : I, (pantsLoopOne t : ℂ) ≠ 0 ∧ (pantsLoopOne t : ℂ) ≠ 1 := fun t =>
    mem_twicePuncturedPlane.1 (pantsLoopOne t).2
  -- the first half of the loop, below
  let a : C(I, I) := ⟨fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, by fun_prop⟩
  let b : C(I, I) := ⟨fun t => ⟨1 - t / 2, by linarith [t.2.2], by linarith [t.2.1]⟩, by fun_prop⟩
  have hab : a 1 = half ∧ b 1 = half := ⟨Subtype.ext (by simp [a, half]), Subtype.ext (by
    simp [b, half]; norm_num)⟩
  let m' : C(I, sidePart (-1)) := ⟨fun t => ⟨pantsLoopOne (a t), by
    refine ⟨?_, hne _⟩
    have : 0 ≤ Real.sin (2 * Real.pi * (a t : ℝ)) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.two_pi_pos.le (a t).2.1) (by
        show 2 * Real.pi * ((t : ℝ) / 2) ≤ Real.pi
        nlinarith [t.2.2, Real.pi_pos])
    rw [pantsLoopOne_im]
    linarith⟩, by fun_prop⟩
  let m : C(I, sidePart 1) := ⟨fun t => ⟨pantsLoopOne (b t), by
    refine ⟨?_, hne _⟩
    have : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    rw [pantsLoopOne_im, show 2 * Real.pi * (b t : ℝ) = 2 * Real.pi - Real.pi * t by
      simp [b]; ring, Real.sin_two_pi_sub]
    linarith⟩, by fun_prop⟩
  have e1 := hq.eq_of_lift I (L.comp a) (F'.comp m') (fun t => (hL _).1) (fun t => (hF' _).1)
    (fun t => by
      show q (L (a t)) = q (F' (m' t))
      rw [(hL _).2, (hF' _).2]
      rfl) 0 (by
      show L (a 0) = F' (m' 0)
      rw [show a 0 = 0 from Subtype.ext (by simp [a]), hL0, hx' _ (by
        show (pantsLoopOne (a 0) : ℂ) = _
        rw [show a 0 = 0 from Subtype.ext (by simp [a]), pantsLoopOne.source, hbase])])
  have e2 := hq.smul_eq_of_lift (F.comp m) (L.comp b) (fun t => (hF _).1) (fun t => (hL _).1)
    (fun t => by
      show q (F (m t)) = q (L (b t))
      rw [(hL _).2, (hF _).2]
      rfl) hB (a₀ := 0) (by
      show B • F (m 0) = L (b 0)
      rw [show b 0 = 1 from Subtype.ext (by simp [b]), hL1, hx _ (by
        show (pantsLoopOne (b 0) : ℂ) = _
        rw [show b 0 = 1 from Subtype.ext (by simp [b]), pantsLoopOne.target, hbase])]) 1
  have h1 : m' 1 = w' := Subtype.ext (by
    rw [hw']
    show (pantsLoopOne (a 1) : ℂ) = _
    rw [hab.1, hhalf])
  have h2 : m 1 = w := Subtype.ext (by
    rw [hw]
    show (pantsLoopOne (b 1) : ℂ) = _
    rw [hab.2, hhalf])
  have e1' := DFunLike.congr_fun e1 1
  simp only [ContinuousMap.comp_apply, hab.1, hab.2, h1, h2] at e1' e2
  rw [e2, e1']

end Teichmuller.FurtherTheory
