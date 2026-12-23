import Canon.Lemmas.Links2.Hyperbolic.ImmersedCurve
import Canon.Lemmas.Links2.Hyperbolic.SpinHolonomy
import Canon.Lemmas.Surface.SpinDoubleCover
import Canon.Lemmas.Topology.CircleLog

/-!
# The lift of a Fuchsian group that a spin structure picks

A point of the half-plane and a complex number `w` give a nonzero tangent vector of the quotient
surface, the projection of the vector `exp w`.  This map from a simply connected space lifts to the
double covering that belongs to a spin structure.  The lift depends on the number `exp (w / 2)`
alone, on which the matrices act through their denominators.  The matrices that preserve the lift
are a group, which has one of the two lifts of each transformation of the Fuchsian group.
-/

open UpperHalfPlane Manifold Manifold.PuncturedTangentBundle Surface Set
open scoped Manifold ContDiff MatrixGroups

/-- A closed curve lifts to a closed curve of a double covering exactly when the sign of its class
is `1`. -/
theorem IsCoveringMap.eq_of_lift_circle_iff {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {π : P → X} (hπ : IsCoveringMap π) {x₀ : X} {χ : FundamentalGroup X x₀ →* ℤˣ}
    (hχ : ∀ γ e, hπ.monodromy γ e = e ↔ χ γ = 1) {ℓ : C(Circle, X)} {g : FundamentalGroup X x₀}
    (hg : FundamentalGroup.RepresentsLoop g ℓ) {f : ℝ → P} (hf : Continuous f)
    (h : ∀ t : ℝ, π (f t) = ℓ (Circle.exp (2 * Real.pi * t))) : f 1 = f 0 ↔ χ g = 1 := by
  obtain ⟨q, hq⟩ := hg
  let e : π ⁻¹' {ℓ 1} := ⟨f 0, by simp [h]⟩
  rw [← hπ.monodromy_mulEquivOfPath_eq_iff q hχ g e, hq, Subtype.ext_iff]
  have h1 : (fun t : unitInterval => f t) = hπ.liftPath (FundamentalGroup.circleLoop ℓ) (f 0)
      ((FundamentalGroup.circleLoop ℓ).source.trans e.2.symm) :=
    (hπ.eq_liftPath_iff _).2 ⟨by fun_prop, funext fun t => h t, rfl⟩
  have h2 := congrFun h1 1
  change f 1 = f 0 ↔ hπ.liftPath (FundamentalGroup.circleLoop ℓ) (f 0) _ 1 = f 0
  rw [← h2]
  simp

/-- Two points of a fibre with two points are equal if they differ from a third one. -/
theorem eq_of_ne_of_natCard_eq_two {X P : Type*} {π : P → X} (h2 : ∀ x, Nat.card (π ⁻¹' {x}) = 2)
    {a b c : P} (hab : π a = π b) (hcb : π c = π b) (hab' : a ≠ b) (hcb' : c ≠ b) : a = c := by
  obtain ⟨d, -, hd⟩ := (Nat.card_eq_two_iff' (⟨b, rfl⟩ : π ⁻¹' {π b})).1 (h2 _)
  exact congrArg Subtype.val ((hd ⟨a, hab⟩ fun h => hab' (congrArg Subtype.val h)).trans
    (hd ⟨c, hcb⟩ fun h => hcb' (congrArg Subtype.val h)).symm)

namespace Teichmuller

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {p : ℍ → S}

/-- A curve of the half-plane is differentiable if its coordinate is. -/
theorem mdifferentiableAt_of_coe {κ : ℝ → ℍ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun s => (κ s : ℂ)) t) : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) κ t := by
  refine (mdifferentiableAt_iff _ _).2
    ⟨isOpenEmbedding_coe.isInducing.continuousAt_iff.2 h.continuousAt, ?_⟩
  have h2 : Set.range 𝓘(ℝ) = Set.univ := by simp
  rw [h2, differentiableWithinAt_univ]
  exact h

/-- The projection to the surface of the tangent vector `v` of the half-plane at the point `z`. -/
noncomputable def projVector (p : ℍ → S) (z : ℍ) (v : ℂ) : TangentBundle I S :=
  tangentMap 𝓘(ℝ, ℂ) I p ⟨z, v⟩

variable {I}

/-- The velocity of the projection of a curve. -/
theorem tangentMap_comp_curve (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {κ : ℝ → ℍ} {t : ℝ} {v : ℂ}
    (h : HasDerivAt (fun s => (κ s : ℂ)) v t) :
    tangentMap 𝓘(ℝ) I (p ∘ κ) ⟨t, (1 : ℝ)⟩ = projVector I p (κ t) v := by
  have h1 := mdifferentiableAt_of_coe h.differentiableAt
  rw [tangentMap_comp_at _ (hp.mdifferentiable (by simp) _) h1]
  exact congrArg (tangentMap 𝓘(ℝ, ℂ) I p)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ((mfderiv_eq_deriv_coe h1).trans h.deriv)))

/-- A Möbius transformation under which the projection is invariant carries a tangent vector to a
vector with the same projection. -/
theorem projVector_smul (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {M : SL(2, ℝ)}
    (hM : ∀ z, p (M • z) = p z) (z : ℍ) {v v' : ℂ}
    (h : v' * (((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ)) ^ 2 = v) :
    projVector I p (M • z) v' = projVector I p z v := by
  -- a curve through the point with the given velocity
  let κ (s : ℝ) : ℍ := ofComplex (z + s * v)
  have hκ0 : κ 0 = z := by simp [κ, ofComplex_apply]
  have hκ : HasDerivAt (fun s => (κ s : ℂ)) v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (z : ℂ) + s * v) v 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add (z : ℂ)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ s : ℝ in nhds 0, 0 < ((z : ℂ) + s * v).im := by
      refine (Continuous.continuousAt (by fun_prop)).eventually_const_lt ?_
      simpa using z.im_pos
    filter_upwards [h2] with s hs
    exact congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hs)
  have h4 := tangentMap_comp_curve hp (hasDerivAt_sl2_smul M κ v 0 hκ)
  have h5 : p ∘ (fun s => M • κ s) = p ∘ κ := funext fun s => hM _
  rw [h5, tangentMap_comp_curve hp hκ, hκ0, ← h,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (sl2_denom_ne_zero M z))] at h4
  rw [← h4, h]

/-- The projection is injective on the tangent vectors at a point. -/
theorem projVector_injective (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) (z : ℍ) {v v' : ℂ}
    (h : projVector I p z v = projVector I p z v') : v = v' :=
  (hp.mfderivToContinuousLinearEquiv (by simp) z).injective
    (eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2)

variable [IsManifold I 1 S]

/-- The nonzero tangent vector of the surface that is the projection of the vector `exp w` at the
point `z` of the half-plane. -/
noncomputable def tangentExp (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) :
    C(ℍ × ℂ, PuncturedTangentBundle I S) where
  toFun x := ⟨projVector I p x.1 (Complex.exp x.2), fun h => Complex.exp_ne_zero x.2
    ((hp.mfderivToContinuousLinearEquiv (by simp) x.1).injective (h.trans (map_zero _).symm))⟩
  continuous_toFun := by
    refine ((hp.contMDiff.continuous_tangentMap (by simp)).comp ?_).subtype_mk _
    exact continuous_tangentBundle_mk.comp (by fun_prop : Continuous fun x : ℍ × ℂ =>
      (x.1, Complex.exp x.2))

end Vector

section Half

variable {P : Type*}

/-- The matrices that preserve a function of a point of the half-plane and of a complex number of
which half the exponent counts: they act on this number by the square of the denominator, with the
root given by the matrix. -/
def halfStabilizer (F : ℍ × ℂ → P)
    (hF : ∀ {z : ℍ} {w w' : ℂ}, Complex.exp (w / 2) = Complex.exp (w' / 2) → F (z, w) = F (z, w')) :
    Subgroup SL(2, ℝ) where
  carrier := {M | ∀ (z : ℍ) (w w' : ℂ), Complex.exp (w' / 2) *
    (((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ)) = Complex.exp (w / 2) → F (M • z, w') = F (z, w)}
  one_mem' z w w' h := by
    rw [one_smul]
    exact hF (by simpa using h)
  mul_mem' {M N} hM hN z w w' h := by
    rw [sl2_denom_mul, ← mul_assoc] at h
    have h1 := mul_ne_zero (Complex.exp_ne_zero (w' / 2)) (sl2_denom_ne_zero M (N • z))
    obtain ⟨v, hv⟩ : ∃ v, Complex.exp (v / 2) = Complex.exp (w' / 2) *
        (((M 1 0 : ℝ) : ℂ) * (N • z : ℍ) + ((M 1 1 : ℝ) : ℂ)) :=
      ⟨2 * Complex.log _, by rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log h1]⟩
    rw [mul_smul, hM _ _ _ hv.symm]
    exact hN _ _ _ (by rw [hv, h])
  inv_mem' {M} hM z w w' h := by
    have h1 := hM (M⁻¹ • z) w' w (by
      have h2 := sl2_denom_mul M M⁻¹ z
      rw [mul_inv_cancel] at h2
      rw [← h, mul_assoc, mul_comm (_ + _) (_ + _), ← h2]
      simp)
    rw [smul_inv_smul] at h1
    exact h1.symm

end Half

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]
  {v₀ : PuncturedTangentBundle I S} (σ : SpinStructureB I S v₀) {p : ℍ → S}
  (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {P : Type*} [TopologicalSpace P]
  {π : P → PuncturedTangentBundle I S} (hπ : IsCoveringMap π)
  (hσ : ∀ g y, hπ.monodromy g y = y ↔ σ.toMonoidHom g = 1)
  {F : C(ℍ × ℂ, P)} (hF : ∀ x, π (F x) = tangentExp hp x)

include hσ hF in
/-- A full turn of the tangent vector changes the sheet. -/
theorem lift_add_two_pi_ne (z : ℍ) (w : ℂ) : F (z, w + 2 * Real.pi * Complex.I) ≠ F (z, w) := by
  let v := tangentExp hp (z, w)
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I p z
  let e : TangentSpace I v.1.1 := D (Complex.I * Complex.exp w)
  have hinj : Function.Injective D := (hp.mfderivToContinuousLinearEquiv (by simp) z).injective
  have he : LinearIndependent ℝ ![v.1.2, e] := by
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (linearIndependent_mul_I (Complex.exp_ne_zero w)) a b (hinj ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  have : Nonempty (PuncturedTangentBundle I S) := ⟨v₀⟩
  have := pathConnectedSpace_of_one_lt_rank E I S one_lt_rank_of_finrank_eq_two
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀ (fibreCircle v e he)
  have h1 := hπ.eq_of_lift_circle_iff hσ hg (f := fun t => F (z, w + 2 * Real.pi * t * Complex.I))
    (by fun_prop) fun t => by
      rw [hF]
      refine Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
      change D (Complex.exp (w + 2 * Real.pi * t * Complex.I)) =
        (Circle.exp (2 * Real.pi * t) : ℂ).re • D (Complex.exp w) +
          (Circle.exp (2 * Real.pi * t) : ℂ).im • D (Complex.I * Complex.exp w)
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      have h1 : Complex.exp (2 * Real.pi * t * Complex.I) = (Circle.exp (2 * Real.pi * t) : ℂ) := by
        simp [Circle.coe_exp]
      rw [Complex.exp_add, Complex.real_smul, Complex.real_smul, h1]
      nth_rw 1 [← Complex.re_add_im (Circle.exp (2 * Real.pi * t) : ℂ)]
      ring
  rw [σ.2 v e he g hg] at h1
  intro h2
  refine absurd (h1.1 ?_) (by decide)
  simpa using h2

variable (hn : ∀ v, Nat.card (π ⁻¹' {v}) = 2)

include hσ hF hn in
/-- The lift depends on half of the logarithm. -/
theorem lift_eq_of_exp {z : ℍ} {w w' : ℂ} (h : Complex.exp (w / 2) = Complex.exp (w' / 2)) :
    F (z, w) = F (z, w') := by
  have h1 (w : ℂ) : π (F (z, w + 2 * Real.pi * Complex.I)) = π (F (z, w)) := by
    rw [hF, hF]
    exact Subtype.ext (congrArg (projVector I p z) (Complex.exp_periodic _))
  have hper : Function.Periodic (fun w => F (z, w)) (4 * Real.pi * Complex.I) := fun w => by
    have e : w + 4 * Real.pi * Complex.I =
        w + 2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I := by ring
    rw [e]
    exact eq_of_ne_of_natCard_eq_two hn (b := F (z, w + 2 * Real.pi * Complex.I))
      (h1 _) (h1 _).symm (lift_add_two_pi_ne σ hp hπ hσ hF _ _)
      (lift_add_two_pi_ne σ hp hπ hσ hF _ _).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : w = w' + n * (4 * Real.pi * Complex.I) := by linear_combination 2 * hn
  rw [e]
  exact hper.int_mul n w'

include hσ hF hn in
/-- A matrix that preserves the projection belongs to the stabiliser if it does so at one point. -/
theorem mem_halfStabilizer_of_eq {M : SL(2, ℝ)} (hM : ∀ z, p (M • z) = p z) {z : ℍ} {w w' : ℂ}
    (h : Complex.exp (w' / 2) * (((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ)) = Complex.exp (w / 2))
    (h' : F (M • z, w') = F (z, w)) :
    M ∈ halfStabilizer F (lift_eq_of_exp σ hp hπ hσ hF hn) := by
  have := isOpenEmbedding_coe.locallyPathConnectedSpace
  obtain ⟨a, ha, hac⟩ := CircleLog.exists_continuous_log
    (fun z : ℍ => ((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ)) (by fun_prop) (sl2_denom_ne_zero M)
  have key (z : ℍ) {w w' : ℂ} (h : Complex.exp (w' / 2) *
      (((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ)) = Complex.exp (w / 2)) :
      F (M • z, w') = F (M • z, w - 2 * a z) := by
    refine lift_eq_of_exp σ hp hπ hσ hF hn ?_
    rw [show (w - 2 * a z) / 2 = w / 2 - a z by ring, Complex.exp_sub, hac, ← h,
      mul_div_cancel_right₀ _ (sl2_denom_ne_zero M z)]
  have hG : (fun x : ℍ × ℂ => F (M • x.1, x.2 - 2 * a x.1)) = F := by
    refine hπ.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun x => ?_) (z, w)
      ((key z h).symm.trans h')
    rw [Function.comp_apply, Function.comp_apply, hF, hF]
    refine Subtype.ext (projVector_smul hp hM x.1 ?_)
    rw [← hac, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  exact fun z v v' hv => (key z hv).trans (congrFun hG (z, v))

include hF in
/-- The matrices of the stabiliser preserve the projection. -/
theorem map_smul_of_mem_halfStabilizer {M : SL(2, ℝ)}
    (hM : M ∈ halfStabilizer F (lift_eq_of_exp σ hp hπ hσ hF hn)) (z : ℍ) : p (M • z) = p z := by
  have h := congrArg π (hM z 0 (-2 * Complex.log (((M 1 0 : ℝ) : ℂ) * z + ((M 1 1 : ℝ) : ℂ))) (by
    rw [mul_div_right_comm, neg_div, div_self two_ne_zero, neg_one_mul, Complex.exp_neg,
      Complex.exp_log (sl2_denom_ne_zero M z), inv_mul_cancel₀ (sl2_denom_ne_zero M z)]
    simp))
  rw [hF, hF] at h
  exact congrArg (fun v : PuncturedTangentBundle I S => v.1.1) h

/-- Every matrix that preserves the projection belongs to the stabiliser, or its opposite does. -/
theorem mem_halfStabilizer_or {M : SL(2, ℝ)} (hM : ∀ z, p (M • z) = p z) :
    M ∈ halfStabilizer F (lift_eq_of_exp σ hp hπ hσ hF hn) ∨
      -M ∈ halfStabilizer F (lift_eq_of_exp σ hp hπ hσ hF hn) := by
  obtain ⟨w, hw⟩ : ∃ w, Complex.exp (w / 2) * (((M 1 0 : ℝ) : ℂ) * UpperHalfPlane.I +
      ((M 1 1 : ℝ) : ℂ)) = Complex.exp (0 / 2) := by
    refine ⟨-2 * Complex.log (((M 1 0 : ℝ) : ℂ) * UpperHalfPlane.I + ((M 1 1 : ℝ) : ℂ)), ?_⟩
    rw [mul_div_right_comm, neg_div, div_self two_ne_zero, neg_one_mul, Complex.exp_neg,
      Complex.exp_log (sl2_denom_ne_zero M _), inv_mul_cancel₀ (sl2_denom_ne_zero M _)]
    simp
  by_cases h : F (M • UpperHalfPlane.I, w) = F (UpperHalfPlane.I, 0)
  · exact Or.inl (mem_halfStabilizer_of_eq σ hp hπ hσ hF hn hM hw h)
  refine Or.inr (mem_halfStabilizer_of_eq σ hp hπ hσ hF hn (fun z => ?_)
    (z := UpperHalfPlane.I) (w := 0) (w' := w + 2 * Real.pi * Complex.I) ?_ ?_)
  · rw [neg_smul_eq, hM]
  · rw [← hw, show (w + 2 * Real.pi * Complex.I) / 2 = w / 2 + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    simp
    ring
  · rw [neg_smul_eq]
    refine eq_of_ne_of_natCard_eq_two hn (b := F (M • UpperHalfPlane.I, w)) ?_ ?_
      (lift_add_two_pi_ne σ hp hπ hσ hF _ _) (Ne.symm h)
    · rw [hF, hF]
      exact Subtype.ext (congrArg (projVector I p _) (Complex.exp_periodic _))
    · rw [hF, hF]
      refine Subtype.ext (projVector_smul hp hM _ ?_).symm
      have h1 := congrArg (· ^ 2) hw
      simp only [mul_pow, ← Complex.exp_nat_mul] at h1
      simpa [mul_div_cancel₀] using h1

/-- **The sign of the holonomy**: the canonical lift along an immersed closed curve belongs to the
stabiliser exactly when the spin structure has the value `1` on the velocity of the curve. -/
theorem mem_halfStabilizer_iff {K : C(Circle, S)}
    {hK : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ => K (Circle.exp t)}
    {hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift K hK hreg)) {κ : ℝ → ℍ}
    (hpκ : ∀ t : ℝ, p (κ t) = K (Circle.exp (2 * Real.pi * t)))
    (hκ : ContDiff ℝ 1 fun t => (κ t : ℂ)) (hκ' : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    {M : SL(2, ℝ)} (hMκ : IsTangentLift κ M) (hM : ∀ z, p (M • z) = p z) :
    M ∈ halfStabilizer F (lift_eq_of_exp σ hp hπ hσ hF hn) ↔ σ.toMonoidHom g = 1 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hκc : Continuous κ := continuous_of_coe κ hκ.continuous
  obtain ⟨w, hw, hwe⟩ := CircleLog.exists_continuous_log
    (fun t : ℝ => deriv (fun s => (κ s : ℂ)) t / (2 * Real.pi))
    ((hκ.continuous_deriv le_rfl).div_const _) fun t => div_ne_zero (hκ' t) hpi
  -- the lift of the velocity of the closed curve
  have hv (t : ℝ) : projVector I p (κ t) (Complex.exp (w t)) =
      (tangentLift K hK hreg (Circle.exp (2 * Real.pi * t))).1 := by
    have h1 : HasDerivAt (fun s : ℝ => (κ (s / (2 * Real.pi)) : ℂ))
        (deriv (fun s => (κ s : ℂ)) t / (2 * Real.pi)) (2 * Real.pi * t) := by
      have h2 := ((hκ.differentiable (by simp)) (2 * Real.pi * t / (2 * Real.pi))).hasDerivAt.scomp
        (2 * Real.pi * t) ((hasDerivAt_id _).div_const (2 * Real.pi))
      rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h2
      refine h2.congr_deriv ?_
      rw [Complex.real_smul]
      push_cast
      ring
    have h3 : (fun s : ℝ => K (Circle.exp s)) = p ∘ fun s => κ (s / (2 * Real.pi)) := by
      funext s
      rw [Function.comp_apply, hpκ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    refine Eq.symm
      ((circleVelocity_exp_eq_tangentMap K (hK.of_le (by simp)) (2 * Real.pi * t)).trans ?_)
    rw [h3, tangentMap_comp_curve hp h1, mul_div_cancel_left₀ _ Real.two_pi_pos.ne', hwe]
  have hlift := hπ.eq_of_lift_circle_iff hσ hg (f := fun t => F (κ t, w t)) (by fun_prop)
    fun t => (hF _).trans (Subtype.ext (hv t))
  obtain ⟨γ, hγ, hγ0, hγ1, H⟩ := hMκ
  have hM0 : M • κ 0 = κ 1 := by
    rw [← hγ1]
    exact (H 1 (by simp)).1
  have hrel : Complex.exp (w 1 / 2) * (((M 1 0 : ℝ) : ℂ) * κ 0 + ((M 1 1 : ℝ) : ℂ)) =
      Complex.exp (w 0 / 2) := by
    let r (t : ℝ) : ℂ := Complex.exp (w t / 2) *
      (((γ t 1 0 : ℝ) : ℂ) * κ 0 + ((γ t 1 1 : ℝ) : ℂ)) / Complex.exp (w 0 / 2)
    have hr : Continuous r := by
      have h1 : Continuous fun t => (γ t : Matrix (Fin 2) (Fin 2) ℝ) :=
        continuous_subtype_val.comp hγ
      have h2 (i j : Fin 2) : Continuous fun t => (γ t i j : ℝ) :=
        (continuous_apply j).comp ((continuous_apply i).comp h1)
      have := h2 1 0
      have := h2 1 1
      fun_prop
    have hsq (t : ℝ) : r t ^ 2 = deriv (fun s => (κ s : ℂ)) t *
        (((γ t 1 0 : ℝ) : ℂ) * κ 0 + ((γ t 1 1 : ℝ) : ℂ)) ^ 2 / deriv (fun s => (κ s : ℂ)) 0 := by
      have h1 (t : ℝ) :
          Complex.exp (w t / 2) ^ 2 = deriv (fun s => (κ s : ℂ)) t / (2 * Real.pi) := by
        rw [← hwe, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h2 := hκ' 0
      rw [div_pow, mul_pow, h1, h1]
      field_simp
    have hr2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ μ : ℝ, 0 < μ ∧ r t ^ 2 = μ := by
      obtain ⟨-, μ, hμ, h1⟩ := H t ht
      rw [deriv_sl2_smul_eq_iff _ _ ((hκ.differentiable (by simp)) 0)] at h1
      refine ⟨μ⁻¹, inv_pos.2 hμ, ?_⟩
      have h2 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
      rw [hsq, div_eq_iff (hκ' 0), h1]
      push_cast
      field_simp
    have hr1 : r 1 ^ 2 = 1 := by
      have hd := pow_ne_zero 2 (sl2_denom_ne_zero M (κ 0))
      have h1 : projVector I p (κ 1) (Complex.exp (w 1)) =
          projVector I p (κ 0) (Complex.exp (w 0)) := by
        rw [hv, hv]
        simp
      rw [← hM0, ← projVector_smul hp hM (κ 0) (div_mul_cancel₀ (Complex.exp (w 0)) hd)] at h1
      have h2 := (eq_div_iff hd).1 (projVector_injective hp _ h1)
      rw [hwe, hwe, div_mul_eq_mul_div, div_left_inj' hpi] at h2
      rw [hsq, hγ1, h2, div_self (hκ' 0)]
    have h1 : r 1 = 1 := by
      refine (sq_eq_one_iff.1 hr1).resolve_right fun h1 => ?_
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one
        (Complex.continuous_re.comp hr).continuousOn (show (0 : ℝ) ∈ _ by
          simp [h1, r, hγ0])
      obtain ⟨μ, hμ, h2⟩ := hr2 t ht
      have h3 := congrArg Complex.re h2
      have h4 : (r t).re = 0 := ht0
      rw [sq, Complex.mul_re, h4, Complex.ofReal_re] at h3
      nlinarith [mul_self_nonneg (r t).im]
    have h2 : r 1 = Complex.exp (w 1 / 2) * (((M 1 0 : ℝ) : ℂ) * κ 0 + ((M 1 1 : ℝ) : ℂ)) /
        Complex.exp (w 0 / 2) := by simp only [r, hγ1]
    rwa [h2, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1
  rw [← hlift, ← hM0]
  exact ⟨fun h => h _ _ _ hrel, fun h => mem_halfStabilizer_of_eq σ hp hπ hσ hF hn hM hrel h⟩

include hp in
/-- **Existence of the lift**: for every spin structure of the quotient of the half-plane there is a
group of matrices, one of the two lifts of each transformation that preserves the projection, that
contains the canonical lift of the holonomy along an immersed closed curve exactly when the spin
structure has the value `1` on the velocity of the curve. -/
theorem exists_subgroup_of_spinStructure :
    ∃ Γ : Subgroup SL(2, ℝ), (∀ M ∈ Γ, ∀ z, p (M • z) = p z) ∧
      (∀ M : SL(2, ℝ), (∀ z, p (M • z) = p z) → M ∈ Γ ∨ -M ∈ Γ) ∧
      ∀ (K : C(Circle, S)) (hK : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0)
        (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) (κ : ℝ → ℍ) (M : SL(2, ℝ)),
        FundamentalGroup.RepresentsLoop g (tangentLift K hK hreg) →
          (∀ t : ℝ, p (κ t) = K (Circle.exp (2 * Real.pi * t))) →
          ContDiff ℝ 1 (fun t => (κ t : ℂ)) → (∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0) →
          IsTangentLift κ M → (∀ z, p (M • z) = p z) → (M ∈ Γ ↔ σ.toMonoidHom g = 1) := by
  obtain ⟨P, _, π, h, hσ⟩ := σ.exists_isSpinStructure
  have hn := natCard_preimage_of_isSpinStructure h
  have := isOpenEmbedding_coe.locallyPathConnectedSpace
  obtain ⟨e, he⟩ : Nonempty (π ⁻¹' {tangentExp hp (UpperHalfPlane.I, 0)}) :=
    (Nat.card_pos_iff.1 (by rw [hn]; exact two_pos)).1
  obtain ⟨F, ⟨-, hF⟩, -⟩ := h.isDoubleCovering.1.existsUnique_continuousMap_lifts
    (tangentExp hp) (UpperHalfPlane.I, 0) e he
  have hF' (x : ℍ × ℂ) : π (F x) = tangentExp hp x := congrFun hF x
  exact ⟨halfStabilizer F (lift_eq_of_exp σ hp _ hσ hF' hn),
    fun M hM => map_smul_of_mem_halfStabilizer σ hp _ hσ hF' hn hM,
    fun M hM => mem_halfStabilizer_or σ hp _ hσ hF' hn hM,
    fun K hK hreg g κ M hg hpκ hκ hκ' hMκ hM =>
      mem_halfStabilizer_iff σ hp _ hσ hF' hn hg hpκ hκ hκ' hMκ hM⟩

end Cover

end Teichmuller
