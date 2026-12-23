/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CircleFamily
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Square

/-!
# Isomorphisms over the multiplication split the twisting at the identity

The class of a twisting with an isomorphism over the multiplication is primitive, so its
restriction to the identity element is twice itself and vanishes: the group moves the frames at the
identity through a unitary representation.  So a twisting of the four-group by two anticommuting
operators of square summable sequences has no such isomorphism, although the tensor square of the
Hilbert space is the Hilbert space.

## Main results

* `FurtherNotions.MultiplicationIso.exists_splitting`: the representation.
* `FurtherNotions.MultiplicationIso.isEmpty_sequence`: the twisting of the four-group.
-/

open Set AngleCocycle KTheory
open scoped Topology

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- **The splitting at the identity.** If a twisting has an isomorphism over the multiplication,
then the group moves each frame at the identity element through a strongly continuous unitary
representation. -/
theorem exists_splitting (μ : MultiplicationIso τ) {p : P} (hp : τ.proj p = Conjugation.mk 1) :
    ∃ π : G →* unitary (H →L[ℂ] H), (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧
      ∀ g, g • p = τ.act p (π g) := by
  obtain ⟨T, -, hT, hTp, hTc⟩ := exists_square μ
  -- the square of the frame is moved to the frame by `w`
  obtain ⟨w, hw⟩ := τ.exists_act_eq p (μ.frame p p) (by
    rw [μ.proj_frame, hp]
    exact (mul_one (1 : G)).symm)
  have hfix (g : G) : τ.proj (g • p) = τ.proj p := by
    rw [τ.proj_smul, hp, Conjugation.smul_one_mk]
  -- each change of frame `u` is compatible with its square up to a phase
  have key (g : G) (u : unitary (H →L[ℂ] H)) (hu : τ.act p u = g • p) :
      ∃ θ, u * w = phase θ * (w * T (u, u)) := by
    refine τ.exists_phase_of_act_eq (p := p) ?_
    rw [← τ.act_mul, hu, ← τ.smul_act, hw, ← μ.frame_smul, ← hu, hT, ← hw, τ.act_mul]
  have hsq (a : UnitAddCircle) (u : unitary (H →L[ℂ] H)) :
      w * T (phase a * u, phase a * u) = phase (a + a) * (w * T (u, u)) := by
    rw [← Prod.mk_mul_mk, map_mul, hTp, mul_phase_mul]
  have hph (a : UnitAddCircle) (u : unitary (H →L[ℂ] H)) : τ.act p (phase a * u) = τ.act p u :=
    (τ.act_eq_act_iff p _ _).2 ⟨_, coe_phase_mul a u⟩
  -- so one change of frame for each element of the group is compatible with its square
  have hex (g : G) : ∃ u, τ.act p u = g • p ∧ u * w = w * T (u, u) := by
    obtain ⟨u, hu⟩ := τ.exists_act_eq p (g • p) (hfix g).symm
    obtain ⟨θ, hθ⟩ := key g u hu
    refine ⟨phase θ * u, (hph θ u).trans hu, ?_⟩
    rw [hsq, mul_assoc, hθ, phase_add, mul_assoc]
  have huniq (g : G) (u u' : unitary (H →L[ℂ] H)) (hu : τ.act p u = g • p)
      (hu' : τ.act p u' = g • p) (h : u * w = w * T (u, u)) (h' : u' * w = w * T (u', u')) :
      u' = u := by
    obtain ⟨a, rfl⟩ := τ.exists_phase_of_act_eq (hu'.trans hu.symm)
    rw [hsq, mul_assoc, ← h] at h'
    have ha := phase_mul_inj h'
    rw [left_eq_add] at ha
    rw [ha, phase_zero, one_mul]
  choose π hπ hπw using hex
  have hmul (g h : G) : π (g * h) = π g * π h := by
    refine huniq (g * h) _ _ ?_ (hπ _) ?_ (hπw _)
    · rw [← τ.act_mul, hπ, ← τ.smul_act, hπ, mul_smul]
    · rw [mul_assoc, hπw, ← mul_assoc, hπw, mul_assoc, ← map_mul, Prod.mk_mul_mk]
  refine ⟨MonoidHom.mk' π hmul, fun v => continuous_iff_continuousAt.2 fun g₀ => ?_,
    fun g => (hπ g).symm⟩
  -- near each element it is a strongly continuous change of frame times a continuous phase
  obtain ⟨O, hO, hg₀, -, u, hu, hup⟩ := τ.exists_act_lift_near (Y := G) (f := fun g => g • p)
    (g := fun _ => p) isOpen_univ
    (τ.continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousOn
    continuousOn_const (fun g _ => hfix g) (mem_univ g₀)
  have hθ (g : G) : ∃ θ, g ∈ O → u g * w = phase θ * (w * T (u g, u g)) := by
    by_cases hg : g ∈ O
    · exact (key g (u g) (hup g hg)).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hg⟩
  choose θ hθ using hθ
  have hw' : IsStrongOn (fun _ : G => w) O := fun v => continuousOn_const
  have hc : ContinuousOn θ O := continuousOn_phase (hu.mul hw') (hw'.mul (hTc hu hu)) hθ
  have he (g : G) (hg : g ∈ O) : π g = phase (θ g) * u g :=
    huniq g _ _ ((hph _ _).trans (hup g hg)) (hπ g) (by
      rw [hsq, mul_assoc, hθ g hg, phase_add, mul_assoc]) (hπw g)
  exact ((hu.phase_mul hc v).congr fun g hg =>
    congrArg (fun x : unitary (H →L[ℂ] H) => (x : H →L[ℂ] H) v) (he g hg)).continuousAt
      (hO.mem_nhds hg₀)

/-! ### A twisting without an isomorphism over the multiplication -/

/-- The sign character of the group of two elements, with values in the circle. -/
def signCircle : ℤˣ →* Circle where
  toFun b := if b = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp

/-- The group of two elements permutes the integers through the reflection `x ↦ -1 - x`, which
exchanges the even and the odd ones. -/
def reflection (a : ℤˣ) : Equiv.Perm ℤ :=
  if a = 1 then Equiv.refl ℤ else Equiv.subLeft (-1)

/-- Reflections compose. -/
theorem reflection_mul (a b : ℤˣ) (x : ℤ) :
    reflection (a * b) x = reflection b (reflection a x) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [reflection]

/-- A reflection changes the alternating signs by a constant factor. -/
theorem exists_signCircle_zpow (a b : ℤˣ) :
    ∃ c : Circle, ∀ x, signCircle b ^ x = c * signCircle b ^ reflection a x := by
  rcases Int.units_eq_one_or a with rfl | rfl
  · exact ⟨1, fun x => by simp [reflection]⟩
  · have h : (signCircle b)⁻¹ = signCircle b := by
      rw [← map_inv, Int.units_inv_eq_self]
    refine ⟨signCircle b, fun x => ?_⟩
    change _ = _ * signCircle b ^ (-1 - x)
    rw [zpow_sub, zpow_neg_one, mul_inv_cancel_left, ← inv_zpow, h]

/-- The projective representation of the four-group on the square summable sequences by the
reflection and the alternating signs. -/
def sequenceRep : ProjectiveRep (ℤˣ × ℤˣ) Winding.Space :=
  ⟨fun g => ⟨Winding.phasePerm (reflection g.1) fun x => signCircle g.2 ^ x,
    Winding.phasePerm_mem_unitary _ _⟩, ⟨1, by
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
    rw [one_smul]
    change ((signCircle 1 ^ x : Circle) : ℂ) * f (reflection 1 x) = f x
    simp [reflection]⟩, fun g h => by
    obtain ⟨c, hc⟩ := exists_signCircle_zpow g.1 h.2
    refine ⟨c, Circle.norm_coe c, ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)⟩
    rw [Winding.phasePerm_mul]
    change ((signCircle (g.2 * h.2) ^ x : Circle) : ℂ) * f (reflection (g.1 * h.1) x) =
      c * (((signCircle g.2 ^ x * signCircle h.2 ^ reflection g.1 x : Circle) : ℂ) *
        f (reflection h.1 (reflection g.1 x)))
    rw [reflection_mul, map_mul, mul_zpow, hc x]
    push_cast
    ring⟩

/-- The reflection and the alternating signs anticommute. -/
theorem sequenceRep_anticommute :
    (sequenceRep.1 (-1, 1) : Winding.Space →L[ℂ] Winding.Space) * sequenceRep.1 (1, -1) =
      -((sequenceRep.1 (1, -1) : Winding.Space →L[ℂ] Winding.Space) * sequenceRep.1 (-1, 1)) := by
  change Winding.phasePerm _ _ * Winding.phasePerm _ _ =
    -(Winding.phasePerm _ _ * Winding.phasePerm _ _)
  rw [Winding.phasePerm_mul, Winding.phasePerm_mul]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  change (((signCircle 1 ^ x * signCircle (-1) ^ (-1 - x) : Circle) : ℂ)) * f (-1 - x) =
    -(((signCircle (-1) ^ x * signCircle 1 ^ x : Circle) : ℂ) * f (-1 - x))
  have h : signCircle (-1) = -1 := by simp [signCircle]
  have h' : signCircle (-1) ^ (-1 - x) = -signCircle (-1) ^ x := by
    rw [h, zpow_sub, zpow_neg_one, ← inv_zpow, inv_neg_one, neg_one_mul]
  rw [map_one, one_zpow, one_mul, mul_one, h', Circle.coe_neg, neg_mul]

/-- **Example.** The twisting of the four-group by the reflection and the alternating signs has no
isomorphism over the multiplication: it does not split at the identity. -/
theorem isEmpty_sequence : IsEmpty (MultiplicationIso
    (sequenceRep.twisting (X := Conjugation (ℤˣ × ℤˣ))
      sequenceRep.continuous_conj_of_discreteTopology)) := by
  refine ⟨fun μ => ?_⟩
  obtain ⟨p, hp⟩ := (sequenceRep.twisting (X := Conjugation (ℤˣ × ℤˣ))
    sequenceRep.continuous_conj_of_discreteTopology).surjective_proj (Conjugation.mk 1)
  obtain ⟨π, -, hπ⟩ := exists_splitting μ hp
  obtain ⟨w, hw⟩ := sequenceRep.exists_star_mul_mul_eq_smul
    sequenceRep.continuous_conj_of_discreteTopology p
  exact ProjectiveRep.not_exists_monoidHom_of_anticommute sequenceRep (-1, 1) (1, -1)
    sequenceRep_anticommute w ⟨π, fun g => hw g (π g) (hπ g)⟩

end FurtherNotions.MultiplicationIso
