/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.FlatFrames

/-!
# A twisting with no global section

Over the circle of four points, the flat bundle of algebras of compact operators whose
holonomy is the conjugation with a unitary operator `g` is a twisting.  When `g` is not a
scalar it has no global section for which the functions `σ(y) u ↦ u⁻¹ T u` are continuous, and no
continuous global section at all: a twisting is locally, and not globally, a product.
-/

noncomputable section

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (g : unitary (H →L[ℂ] H))

/-- The flat twisting over the circle of four points whose holonomy is the conjugation with
the unitary operator `g`: the product bundle over the complement of each closed point, glued
over the open points by the identity and by the conjugation with `g`. -/
def flatTwisting : CompactOperatorBundle Unit FourPointCircle H (FlatFrame H g) where
  proj := FlatFrame.point
  continuous_proj := FlatFrame.continuous_point
  act := FlatFrame.act
  act_one p := congrArg (FlatFrame.mk p.point) (Frame.act_one p.frame)
  act_mul p u v := congrArg (FlatFrame.mk p.point) (Frame.act_mul p.frame u v)
  proj_act _ _ := rfl
  exists_trivialization x := ⟨FlatFrame.chart x.index, FlatFrame.isOpen_chart x.index, Or.inr rfl,
    FlatFrame.trivialization g x.index, fun _ => rfl,
    fun p u _ => FlatFrame.coordinate_act x.index p.1 u⟩
  proj_smul _ _ := rfl
  smul_act _ _ _ := rfl
  continuous_smul := continuous_snd

/-- The flat twisting over the circle of four points whose holonomy is the conjugation with a
unitary operator `g` that is not a scalar has no global section `σ` for which the functions
`σ(y) u ↦ u⁻¹ T u` are continuous. -/
theorem not_exists_section_flatTwisting
    (hg : ¬ ∃ z : ℂ, (g : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) :
    ¬ ∃ σ : FourPointCircle → FlatFrame H g, Continuous σ ∧
      (∀ x, (flatTwisting g).proj (σ x) = x) ∧
      ∀ T : H →L[ℂ] H, IsCompactOperator T → ∃ c : FlatFrame H g → H →L[ℂ] H, Continuous c ∧
        ∀ (x : FourPointCircle) (u : unitary (H →L[ℂ] H)),
          c ((flatTwisting g).act (σ x) u) = star (u : H →L[ℂ] H) * T * u := by
  rintro ⟨σ, -, hσ, hT⟩
  obtain ⟨w, hw⟩ := Frame.exists_conj_eq_act (σ ⟨true, true⟩).frame
  have hpt : (σ ⟨true, true⟩).point = ⟨true, true⟩ := hσ ⟨true, true⟩
  have hww : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  have hgg : ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
      star ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 :=
    Unitary.mul_star_self_of_mem (star w * g * w).2
  have key : ∀ T : H →L[ℂ] H, IsCompactOperator T →
      T * ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T := by
    intro T hTc
    obtain ⟨c, hc, hcu⟩ := hT T hTc
    have h1 : c ⟨⟨true, true⟩, (σ ⟨true, true⟩).frame⟩ = T := by
      have h := hcu ⟨true, true⟩ 1
      rw [OneMemClass.coe_one, star_one, one_mul, mul_one] at h
      rw [← h]
      refine congrArg c ?_
      change _ = FlatFrame.mk (σ ⟨true, true⟩).point ((σ ⟨true, true⟩).frame.act 1)
      rw [hpt, Frame.act_one]
    have h2 : c ⟨⟨true, true⟩, (σ ⟨true, true⟩).frame.conj g⟩ =
        star ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
          ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
      rw [← hcu ⟨true, true⟩ (star w * g * w)]
      refine congrArg c ?_
      change _ = FlatFrame.mk (σ ⟨true, true⟩).point
        ((σ ⟨true, true⟩).frame.act (star w * g * w))
      rw [hpt, hw g]
    have h3 := FlatFrame.apply_conj_eq hc (σ ⟨true, true⟩).frame
    rw [h1, h2] at h3
    calc T * ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
        = ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
          (star ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T *
            ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by
          rw [← mul_assoc, ← mul_assoc, hgg, one_mul]
      _ = ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * T := by rw [h3]
  obtain ⟨z, hz⟩ := exists_eq_smul_one_of_forall_mul_comm _ key
  refine hg ⟨z, ?_⟩
  have h4 : (g : H →L[ℂ] H) = w * ((star w * g * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) *
      star (w : H →L[ℂ] H) := by
    simp only [Submonoid.coe_mul, Unitary.coe_star]
    calc (g : H →L[ℂ] H) = 1 * g * 1 := by rw [one_mul, mul_one]
      _ = (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) * g *
          ((w : H →L[ℂ] H) * star (w : H →L[ℂ] H)) := by rw [hww]
      _ = _ := by simp only [mul_assoc]
  rw [h4, hz, mul_smul_comm, smul_mul_assoc, mul_one, hww]

/-- For a unitary operator `g` that is not a scalar, the frames of the flat bundle over the
circle of four points with holonomy `g` form a twisting with no global section `σ` for which
the functions `σ(y) u ↦ u⁻¹ T u` are continuous. -/
theorem exists_compactOperatorBundle_not_exists_section
    (hg : ¬ ∃ z : ℂ, (g : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) :
    ∃ τ : CompactOperatorBundle Unit FourPointCircle H (FlatFrame H g),
      (∀ p, τ.proj p = p.point) ∧ (∀ p u, τ.act p u = p.act u) ∧
      ¬ ∃ σ : FourPointCircle → FlatFrame H g, Continuous σ ∧ (∀ x, τ.proj (σ x) = x) ∧
        ∀ T : H →L[ℂ] H, IsCompactOperator T → ∃ c : FlatFrame H g → H →L[ℂ] H,
          Continuous c ∧ ∀ (x : FourPointCircle) (u : unitary (H →L[ℂ] H)),
            c (τ.act (σ x) u) = star (u : H →L[ℂ] H) * T * u :=
  ⟨flatTwisting g, fun _ => rfl, fun _ _ => rfl, not_exists_section_flatTwisting g hg⟩

omit [Nontrivial H] in
/-- A continuous section of the frames of a flat twisting has the same coordinate, on compact
operators, at a closed point and at the two open points. -/
theorem FlatFrame.coordinate_section_eq {g : unitary (H →L[ℂ] H)}
    {σ : FourPointCircle → FlatFrame H g} (hσ : Continuous σ) (hp : ∀ x, (σ x).point = x)
    (i j : Bool) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    (FlatFrame.coordinate i (σ ⟨true, j⟩)).1 T = (FlatFrame.coordinate i (σ ⟨false, i⟩)).1 T := by
  have hc : Continuous fun y : FlatFrame.chart i => (FlatFrame.coordinate i (σ y)).1 T := by
    have h : Continuous fun y : FlatFrame.chart i =>
        (FlatFrame.trivialization g i ⟨σ y, by rw [Set.mem_preimage, hp]; exact y.2⟩).2 :=
      continuous_snd.comp ((FlatFrame.trivialization g i).continuous.comp
        ((hσ.comp continuous_subtype_val).subtype_mk _))
    exact (continuous_apply (⟨T, hT⟩ : {K : H →L[ℂ] H // IsCompactOperator K})).comp
      (continuous_induced_dom.comp h)
  by_contra hne
  obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1 ((isOpen_compl_singleton
    (x := (FlatFrame.coordinate i (σ ⟨true, j⟩)).1 T)).preimage hc)
  have h₀ : (⟨⟨false, i⟩, Or.inr rfl⟩ : FlatFrame.chart i) ∈ Subtype.val ⁻¹' U := by
    rw [hUc]
    exact fun h => hne h.symm
  have h₁ : (⟨⟨true, j⟩, Or.inl rfl⟩ : FlatFrame.chart i) ∈ Subtype.val ⁻¹' U := hU i j h₀
  rw [hUc] at h₁
  exact h₁ rfl

/-- The frames of the flat twisting over the circle of four points whose holonomy is the conjugation
with a unitary operator `g` that is not a scalar have no continuous global section. -/
theorem not_exists_continuous_section_flatTwisting
    (hg : ¬ ∃ z : ℂ, (g : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) :
    ¬ ∃ σ : FourPointCircle → FlatFrame H g, Continuous σ ∧
      ∀ x, (flatTwisting g).proj (σ x) = x := by
  rintro ⟨σ, hσ, hp⟩
  refine hg (exists_eq_smul_one_of_forall_mul_comm _ fun T hT => ?_)
  have open_eq : ∀ i j, FlatFrame.coordinate i (σ ⟨true, j⟩) =
      FlatFrame.untransport g i j (σ ⟨true, j⟩).frame := fun i j => by
    have h := hp ⟨true, j⟩
    generalize σ ⟨true, j⟩ = p at h ⊢
    obtain ⟨x, ψ⟩ := p
    obtain rfl : x = ⟨true, j⟩ := h
    rfl
  have key : ∀ i, (FlatFrame.untransport g i true (σ ⟨true, true⟩).frame).1 T =
      (σ ⟨true, false⟩).frame.1 T := fun i => by
    have h := (FlatFrame.coordinate_section_eq hσ hp i true hT).trans
      (FlatFrame.coordinate_section_eq hσ hp i false hT).symm
    rw [open_eq, open_eq] at h
    cases i <;> exact h
  obtain ⟨w, hw⟩ := (σ ⟨true, true⟩).frame.2
  have h : (σ ⟨true, true⟩).frame.1 (g * T * star (g : H →L[ℂ] H)) =
      (σ ⟨true, true⟩).frame.1 T := by
    refine Eq.trans ?_ ((key true).trans (key false).symm)
    change _ = (σ ⟨true, true⟩).frame.1 (star (star (g : H →L[ℂ] H)) * T * star (g : H →L[ℂ] H))
    rw [star_star]
  have hww : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  have hgg : star (g : H →L[ℂ] H) * g = 1 := Unitary.star_mul_self_of_mem g.2
  have h' : (g : H →L[ℂ] H) * T * star (g : H →L[ℂ] H) = T := by
    rw [hw, hw] at h
    have h₂ := congrArg (fun S => (w : H →L[ℂ] H) * S * star (w : H →L[ℂ] H)) h
    simpa only [mul_assoc, hww, mul_one, ← mul_assoc (w : H →L[ℂ] H) (star (w : H →L[ℂ] H)),
      one_mul] using h₂
  calc T * (g : H →L[ℂ] H) = g * T * star (g : H →L[ℂ] H) * g := by rw [h']
    _ = g * T := by rw [mul_assoc, hgg, mul_one]

end KTheory

end
