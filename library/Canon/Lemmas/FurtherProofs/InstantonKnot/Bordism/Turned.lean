/-
Cylinders in which the fibres of the bundle are turned in the middle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend

/-!
# Turned cylinders

The fibres of the bundle over a cylinder may be identified anew in the middle.  The result is a
bordism which is isomorphic to the cylinder, so it has the same values.

## Main definition

* `FurtherProofs.InstantonKnot.LineData.turned`: the turned cylinder.

## Main result

* `FurtherProofs.InstantonKnot.Values.isPairing_turned`: its values.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : FloerSlice} {a : ℝ} (ha : 0 < a) {R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hmul : ∀ x p q, R x (p * q) = R x p * R x q)
  (hR : ∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p)
  (h : ∀ x, a < |x.1| → R x = .refl ℝ ℍ[ℝ])

/-- The cylinder over `N` in which the fibres are turned by `R` between the times `-a` and `a`. -/
def LineData.turned : LineData N (Sum.elim noSlice fun _ : Unit => N)
    (Sum.elim noSlice fun _ : Unit => N) where
  time := .shift a ha.le
  side :=
    { toFun := Sum.elim (Sum.elim Empty.elim fun _ => false) (Sum.elim Empty.elim fun _ => true)
      invFun b := bif b then .inr (.inr ()) else .inl (.inr ())
      left_inv := by rintro ((k | _) | (k | _)) <;> first | rfl | exact k.elim
      right_inv := by rintro (_ | _) <;> rfl }
  incoming := Sum.rec (fun k => k.elim) fun _ => .refl N
  outgoing := Sum.rec (fun k => k.elim) fun _ => .refl N
  hasSign_incoming := Sum.rec (fun k => k.elim) fun _ => SliceIso.hasSign_refl N
  hasSign_outgoing := Sum.rec (fun k => k.elim) fun _ => SliceIso.hasSign_refl N
  turn := R
  turn_mul := hmul
  measurable_turn := hR
  turn_incoming := by
    rintro (k | _) t y p ht
    · exact k.elim
    · refine congrArg (fun f => f p) (h _ (lt_abs.2 (.inr ?_)))
      show a < - -(a + -t)
      linarith
  turn_outgoing := by
    rintro (k | _) t y p ht
    · exact k.elim
    · refine congrArg (fun f => f p) (h _ (lt_abs.2 (.inl ?_)))
      exact lt_add_of_pos_right a ht

/-- **The values of the turned cylinder** are those of the cylinder. -/
theorem Values.isPairing_turned (V : Values) :
    V.IsPairing (LineData.turned ha hmul hR h).toBordism := by
  obtain ⟨σ, hs, ht, hm, hσ, hσ', h1, h2⟩ := exists_timeChange
  let τ : OpenPartialHomeomorph ℝ ℝ :=
    (Homeomorph.mulLeft₀ a ha.ne').symm.transOpenPartialHomeomorph
      (σ.transHomeomorph (Homeomorph.mulLeft₀ a ha.ne'))
  have hc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun t => a * f (a⁻¹ * t) :=
    contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))
  have hτs : τ.source = univ := by
    show _ ⁻¹' σ.source = univ
    rw [hs, preimage_univ]
  have hτt : τ.target = univ := by
    show _ ⁻¹' σ.target = univ
    rw [ht, preimage_univ]
  have hmul' (x : ℝ × N.Space) (p q : ℍ[ℝ]) : (R x).symm (p * q) = (R x).symm p * (R x).symm q :=
    (R x).injective (by simp [hmul])
  have hj : ((LineData.turned ha hmul hR h).toBordism.reindex (Equiv.emptySum Empty Unit).symm
      (Equiv.emptySum Empty Unit).symm).IsIsomorphism (SliceIso.straight N).toBordism
        (τ.prod (.refl N.Space)) fun x => (R x).symm := by
    refine ⟨(congrArg (· ×ˢ univ) hτs).trans univ_prod_univ,
      (congrArg (· ×ˢ univ) hτt).trans univ_prod_univ,
      N.isPositive_prod (hc hσ).contDiffOn (hc hσ').contDiffOn fun s _ t _ hst => ?_,
      hmul',
      (LineData.turned ha hmul hR h).isCovered (SliceIso.straight N) τ,
      fun _ => ⟨a, fun p hp => ⟨Prod.ext ?_ rfl, ?_⟩⟩,
      fun _ => ⟨a, fun p hp => ⟨Prod.ext ?_ rfl, ?_⟩⟩⟩
    · exact mul_lt_mul_of_pos_left (hm (mul_lt_mul_of_pos_left hst (inv_pos.2 ha))) ha
    · show a * σ (a⁻¹ * -(a + -p.1)) = -(0 + -p.1)
      rw [h1]
      · field_simp
        ring
      · rw [inv_mul_le_iff₀ ha]
        linarith
    · refine congrArg LinearIsometryEquiv.symm (h _ (lt_abs.2 (.inr ?_)))
      show a < - -(a + -p.1)
      linarith
    · show a * σ (a⁻¹ * (a + p.1)) = 0 + p.1
      rw [h2]
      · field_simp
        ring
      · rw [ge_iff_le, le_inv_mul_iff₀ ha]
        linarith
    · refine congrArg LinearIsometryEquiv.symm (h _ (lt_abs.2 (.inl ?_)))
      show a < a + p.1
      linarith
  obtain ⟨c, hc0, hc⟩ := V.value_isIsomorphism hj
  obtain ⟨c', hc0', hc'⟩ := V.value_cylinder (SliceIso.isCylinder_straight N)
  obtain ⟨ρ, hρ, hρ'⟩ := V.value_reindex (LineData.turned ha hmul hR h).toBordism
    (Equiv.emptySum Empty Unit).symm (Equiv.emptySum Empty Unit).symm
  refine ⟨fun p q => c' / (c * ρ (fun _ => p) fun _ => q), fun p q =>
    div_ne_zero hc0' (mul_ne_zero hc0 (hρ _ _)), fun p q x hx ξ hξ => ?_⟩
  have h3 := hρ' (Sum.rec (fun k => k.elim) fun _ => x) (Sum.rec (fun k => k.elim) fun _ => ξ)
    (fun _ => p) (fun _ => q) (Sum.rec (fun k => k.elim) fun _ => hx)
      (Sum.rec (fun k => k.elim) fun _ => hξ)
  have h4 := (hc' (fun _ => x) fun _ => ξ).symm.trans ((hc (fun _ => x) fun _ => ξ).trans
    (congrArg (c * ·) h3))
  refine (eq_div_of_mul_eq (mul_ne_zero hc0 (hρ _ _)) ?_).trans (mul_div_right_comm _ _ _)
  exact (mul_comm _ _).trans ((mul_assoc _ _ _).trans h4.symm)

end FurtherProofs.InstantonKnot
