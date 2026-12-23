/-
The twist of a torus end: two elements of the group with anticommuting quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndForm

/-!
# The twist of a torus end

The group of a twist acts on a torus end by translations, so it is commutative, and its quaternions
commute up to sign.  If they have no invariants, two of them anticommute, and the pull-back of a
connection is twisted by them under two translations.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.step Φ g`: the translation by which `g` acts.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.exists_anticommute`: anticommuting quaternions.
* `FurtherProofs.PropertyP.TorusEnd.isTorusInstanton_form`: anti-self-dual connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} (Φ : TorusEnd e G) {g h : G}

/-- The translation by which the element `g` of the group acts on the end. -/
def step (g : G) : Space 4 := torusPoint Φ.length (0, Φ.shift g)

include Φ in
/-- The group of the twist is commutative. -/
theorem mul_comm_of_isTwist (ht : IsTwist e q) (g h : G) : g * h = h * g := by
  have h1 : (g * h) • Φ.toFun (1, 0) = (h * g) • Φ.toFun (1, 0) := by
    rw [mul_smul, mul_smul]
    simp only [Φ.smul_toFun _ _ _ one_pos, add_right_comm]
  have h2 := ht.eq_one_of_smul_eq ((h * g)⁻¹ * (g * h)) _ (by rw [mul_smul, h1, inv_smul_smul])
  rw [inv_mul_eq_one] at h2
  exact h2.symm

include Φ in
/-- The quaternions of the twist commute up to sign. -/
theorem commute_or_anticommute (ht : IsTwist e q) (g h : G) :
    q g * q h = q h * q g ∨ q g * q h = -(q h * q g) := by
  have h1 := ht.mul h g
  rw [← Φ.mul_comm_of_isTwist ht g h] at h1
  rcases ht.mul g h with h2 | h2 <;> rcases h1 with h3 | h3 <;> rw [h2] at h3
  · exact Or.inl h3
  · exact Or.inr h3
  · exact Or.inr (neg_eq_iff_eq_neg.1 h3)
  · exact Or.inl (neg_inj.1 h3)

include Φ in
/-- **Two quaternions of a twist without invariants anticommute.** -/
theorem exists_anticommute (ht : IsTwist e q) (hq : HasNoInvariants q) :
    ∃ g h, q g * q h = -(q h * q g) := by
  by_contra! hn
  have hc : ∀ g h, q g * q h = q h * q g := fun g h =>
    (Φ.commute_or_anticommute ht g h).resolve_right (hn g h)
  by_cases h1 : ∀ g, (q g).im = 0
  · let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    have h2 : i = 0 := hq i rfl fun g => by
      have h3 : q g = ((q g).re : ℍ[ℝ]) := by
        conv_lhs => rw [← Quaternion.re_add_im (q g), h1 g, add_zero]
      rw [h3]
      exact Quaternion.coe_commutes _ _
    exact one_ne_zero (congrArg (fun z : ℍ[ℝ] => z.imI) h2)
  · push Not at h1
    obtain ⟨g, hg⟩ := h1
    refine hg (hq (q g).im (Quaternion.re_im _) fun h => ?_)
    have h3 : (q g).im = q g - ((q g).re : ℍ[ℝ]) :=
      eq_sub_of_add_eq' (Quaternion.re_add_im (q g))
    rw [h3, mul_sub, sub_mul, hc h g, Quaternion.coe_commutes]

/-- Anticommuting elements act by translations without fixed points. -/
theorem step_ne_zero (ht : IsTwist e q) (hgh : q g * q h = -(q h * q g)) : Φ.step g ≠ 0 := by
  intro h0
  have h1 : g • Φ.coord (basisVec 0) = Φ.coord (basisVec 0) := by
    have h2 := Φ.coord_add g (y := basisVec 0) (by simp)
    rwa [← step, h0, add_zero, eq_comm] at h2
  obtain rfl := ht.eq_one_of_smul_eq g _ h1
  have hn : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  have h2 : q 1 * q h = q h * q 1 := by
    rcases ht.mul 1 1 with h3 | h3 <;> rw [one_mul] at h3
    · have h4 : q 1 = 1 := by simpa [hn 1] using h3
      rw [h4, one_mul, mul_one]
    · have h4 : q 1 = -1 := by
        have h5 : q 1 * q 1 = q 1 * (-1) := by rw [mul_neg_one, ← neg_eq_iff_eq_neg, ← h3]
        exact mul_left_cancel₀ (hn 1) h5
      rw [h4, neg_one_mul, mul_neg_one]
  rw [h2, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at hgh
  exact smul_ne_zero two_ne_zero (mul_ne_zero (hn h) (hn 1)) hgh

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {J : Set ℝ}

omit [BoundarylessManifold I M] in
/-- The pull-back of a connection is twisted by anticommuting quaternions. -/
theorem isTwistedPair_form (ht : IsTwist e q) (hA : IsConnection I q A) (hJ : J ⊆ Ioi 0)
    (hgh : q g * q h = -(q h * q g)) :
    IsTwistedPair J (Φ.form he A) ![Φ.step g, Φ.step h] ![q g, q h] where
  isTwistedTranslation k := by
    fin_cases k
    · exact Φ.isTwistedTranslation_form ht hA hJ g
    · exact Φ.isTwistedTranslation_form ht hA hJ h
  anticommute := hgh

/-- **Anti-self-dual connections on a torus end** are twisted instantons on the flat cylinder. -/
theorem isTorusInstanton_form (ht : IsTwist e q) (hA : IsConnection I q A) (hJ : J ⊆ Ioi 0)
    (hgh : q g * q h = -(q h * q g))
    (h0 : ∀ y ∈ slab J, ∀ i, selfDualCurvature he A i (Φ.coord y) = 0) :
    IsTorusInstanton Φ.length ![Φ.step g, Φ.step h] ![q g, q h] J (Φ.form he A) :=
  ⟨Φ.isFlatInstanton_form hA hJ h0, Φ.isTwistedPair_form ht hA hJ hgh, Φ.isSlicePeriodic_form hJ⟩

end FurtherProofs.PropertyP.TorusEnd
