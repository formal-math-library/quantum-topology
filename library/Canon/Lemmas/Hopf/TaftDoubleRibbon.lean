/-
The Drinfeld double of the nine-dimensional Taft algebra: the elements that make it a ribbon
Hopf algebra with a balancing element of order three.
-/
import Canon.Lemmas.Hopf.DoubleDistinguished

/-!
# The double of the Taft algebra of dimension nine

For the Drinfeld element `u` of a universal R-matrix write `G = u S(u)⁻¹`. It is group-like and
`S⁴` is conjugation by it. If `G³ = 1` and `S⁶ = id`, then `v = G u` is invertible, central and
satisfies the other conditions on a ribbon element, and `u v⁻¹ = G²`, while `u⁻¹ v = G`.

In the Drinfeld double of the Taft algebra at a primitive cube root of unity `ζ` both hypotheses
hold, and `G ≠ 1`, because `S⁴` moves the generator `x`. So this double separates a balancing
element from its inverse.

This file does not use the notion of a ribbon element, so that it can be loaded next to variants
of it.

## Main results

* `Hopf.Taft.pow_three_eq_one_of_isGroupLikeElem`: group-like elements of the Taft algebra have
  cube `1`.
* `Hopf.Taft.double_pow_three_eq_one_of_isGroupLikeElem`: so do those of its double.
* `Hopf.Taft.antipode_iterate_six_double`: the sixth power of the antipode of the double is the
  identity.
* `Hopf.IsUniversalRMatrix.mul_drinfeldElement_conditions`: the conditions on `v = G u`.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

section Abstract

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- `S⁴(x) G = G x` for `G = u S(u)⁻¹`. -/
theorem IsUniversalRMatrix.antipode_iterate_four_mul_eq (hR : IsUniversalRMatrix k R) (x : A) :
    (HopfAlgebra.antipode k)^[4] x *
        (drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R))) =
      drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) * x := by
  have hl := hR.drinfeldElement_mul_inverse_antipode_mul
  have hr := hR.inverse_drinfeldElement_mul_antipode_mul
  have hc := hR.inverse_drinfeldElement_mul_antipode_conj x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  generalize drinfeldElement k R *
    Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) = G at hl hr ⊢
  generalize Ring.inverse (drinfeldElement k R) *
    HopfAlgebra.antipode k (drinfeldElement k R) = G' at hl hr hc
  generalize HopfAlgebra.antipode k (HopfAlgebra.antipode k (HopfAlgebra.antipode k
    (HopfAlgebra.antipode k x))) = y at hc ⊢
  calc y * G = G * (G' * y) * G := by rw [← mul_assoc, hl, one_mul]
    _ = G * x := by rw [hc, mul_assoc, mul_assoc x, hr, mul_one]

/-- `u S(u)⁻¹` commutes with `u`, and its product with `S(u)` is `u`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_inverse_antipode_comm
    (hR : IsUniversalRMatrix k R) :
    drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) *
        drinfeldElement k R =
      drinfeldElement k R *
        (drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R))) ∧
    drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) *
        HopfAlgebra.antipode k (drinfeldElement k R) = drinfeldElement k R := by
  have hs := hR.isUnit_antipode_drinfeldElement
  refine ⟨?_, by rw [mul_assoc, Ring.inverse_mul_cancel _ hs, mul_one]⟩
  rw [mul_assoc]
  congr 1
  refine (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hs).2 ?_
  rw [← mul_assoc, ← hR.drinfeldElement_mul_antipode_comm, mul_assoc,
    Ring.mul_inverse_cancel _ hs, mul_one]

/-- Let `G = u S(u)⁻¹` and `v = G u`. If `G³ = 1` and `S⁶ = id`, then `v` is invertible, central,
`v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `Δ(v) (R₂₁ R) = v ⊗ v`. Moreover `u v⁻¹ = G²` and
`u⁻¹ v = G`. -/
theorem IsUniversalRMatrix.mul_drinfeldElement_conditions (hR : IsUniversalRMatrix k R) {G v : A}
    (hG : G = drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)))
    (hv : v = G * drinfeldElement k R) (h3 : G ^ 3 = 1)
    (hS : ∀ x : A, (HopfAlgebra.antipode k)^[6] x = x) :
    (IsUnit v ∧ (∀ x : A, v * x = x * v) ∧
      v * v = drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R) ∧
      HopfAlgebra.antipode k v = v ∧ Coalgebra.counit (R := k) v = 1 ∧
      Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) ∧
    drinfeldElement k R * Ring.inverse v = G ^ 2 ∧
    Ring.inverse (drinfeldElement k R) * v = G := by
  have hgl : IsGroupLikeElem k G := hG ▸ hR.isGroupLikeElem_drinfeldElement_mul_inverse_antipode
  obtain ⟨hGu, hGs⟩ := hR.drinfeldElement_mul_inverse_antipode_comm
  have h4 := fun y => hR.antipode_iterate_four_mul_eq y
  simp only [← hG] at hGu hGs h4
  have hu := hR.isUnit_drinfeldElement
  have hus := hR.drinfeldElement_mul_antipode_comm
  have hS2 := hR.antipode_antipode_mul_drinfeldElement
  have hΔ := hR.comul_drinfeldElement_mul
  have hε := hR.counit_drinfeldElement
  subst hv
  generalize drinfeldElement k R = u at hGu hGs hu hus hS2 hΔ hε ⊢
  have h21 : G ^ 2 * G = 1 := by rw [← pow_succ, h3]
  have h12 : G * G ^ 2 = 1 := by rw [← pow_succ', h3]
  have hGG : IsUnit G := ⟨⟨G, G ^ 2, h12, h21⟩, rfl⟩
  have hSG : HopfAlgebra.antipode k G = G ^ 2 := by
    calc HopfAlgebra.antipode k G = G ^ 2 * (G * HopfAlgebra.antipode k G) := by
          rw [← mul_assoc, h21, one_mul]
      _ = G ^ 2 := by rw [hgl.mul_antipode_cancel, mul_one]
  have hiv : Ring.inverse (G * u) * (G * u) = 1 := Ring.inverse_mul_cancel _ (hGG.mul hu)
  refine ⟨⟨hGG.mul hu, fun x => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc G * u * x = G * (HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * u) := by
          rw [mul_assoc, hS2]
      _ = (HopfAlgebra.antipode k)^[6] x * G * u := by
          rw [← mul_assoc, ← h4, Function.iterate_add_apply _ 4 2]
          rfl
      _ = x * (G * u) := by rw [hS, mul_assoc]
  · have e : G * (u * HopfAlgebra.antipode k u) = u * u := by
      rw [hus, ← mul_assoc, hGs]
    calc G * u * (G * u) = G * ((u * G) * u) := by simp only [mul_assoc]
      _ = G ^ 2 * (u * u) := by rw [← hGu, pow_two]; simp only [mul_assoc]
      _ = u * HopfAlgebra.antipode k u := by rw [← e, ← mul_assoc, h21, one_mul]
  · have e : HopfAlgebra.antipode k u = G ^ 2 * u := by
      conv_rhs => rw [← hGs, ← mul_assoc, h21, one_mul]
    have hc : u * G ^ 2 = G ^ 2 * u := by
      rw [pow_two, ← mul_assoc, ← hGu, mul_assoc, ← hGu, mul_assoc]
    rw [HopfAlgebra.antipode_mul_antidistrib, hSG, e, mul_assoc, hc, ← mul_assoc, ← pow_add,
      pow_succ G 3, h3, one_mul]
  · rw [Bialgebra.counit_mul, hgl.counit_eq_one, hε, one_mul]
  · rw [Bialgebra.comul_mul, mul_assoc, hΔ, hgl.comul_eq_tmul_self,
      Algebra.TensorProduct.tmul_mul_tmul]
  · calc u * Ring.inverse (G * u)
        = G ^ 2 * (G * u) * Ring.inverse (G * u) := by rw [← mul_assoc (G ^ 2), h21, one_mul]
      _ = G ^ 2 := by rw [mul_assoc, Ring.mul_inverse_cancel _ (hGG.mul hu), mul_one]
  · rw [hGu, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end Abstract

section Double

open DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- If the `n`-th powers of the group-like elements of `H` and of its group-like linear forms are
`1`, so are those of the group-like elements of the Drinfeld double of `H`. -/
theorem DrinfeldDouble.pow_eq_one_of_isGroupLikeElem {n : ℕ}
    (hH : ∀ a : H, IsGroupLikeElem k a → a ^ n = 1)
    (hD : ∀ f : Dual k H, IsGroupLikeElem k f → f ^ n = 1)
    {c : DrinfeldDouble k H} (hc : IsGroupLikeElem k c) : c ^ n = 1 := by
  have hp : ∀ (a : H) (m : ℕ), inr k H a ^ m = inr k H (a ^ m) := fun a m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, inr_one]
    | succ m ih => rw [pow_succ, ih, inr_mul_inr, ← pow_succ]
  have hq : ∀ (f : Dual k H) (m : ℕ), inl k H f ^ m = inl k H (f ^ m) := fun f m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, inl_one]
    | succ m ih => rw [pow_succ, ih, inl_mul_inl, ← pow_succ]
  have ha := isGroupLikeElem_projRight hc
  have hb := isGroupLikeElem_projLeft hc
  have hcomm : Commute (inl k H (projLeft k H c)) (inr k H (projRight k H c)) :=
    (inr_mul_inl_comm_of_isGroupLikeElem ha hb).symm
  rw [← inl_projLeft_mul_inr_projRight hc, hcomm.mul_pow, hq, hp, hH _ ha, hD _ hb, inl_one,
    inr_one, one_mul]

end Double

namespace Taft

variable {k : Type*} [Field k] {ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}}

/-- A group-like element is fixed by the square of the antipode. -/
theorem antipode_antipode_of_isGroupLikeElem {a : Taft ζ} (ha : IsGroupLikeElem k a) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = a := by
  calc HopfAlgebra.antipode k (HopfAlgebra.antipode k a)
      = a * HopfAlgebra.antipode k a * HopfAlgebra.antipode k (HopfAlgebra.antipode k a) := by
        rw [ha.mul_antipode_cancel, one_mul]
    _ = a := by rw [mul_assoc, ha.antipode.mul_antipode_cancel, mul_one]

/-- The square of the antipode multiplies the coefficients of `x` and `x²` by `ζ` and `ζ²`. -/
theorem scaleHom_coeff (d : k) (a : Taft ζ) :
    (scaleHom ζ 1 d (one_pow 3) a).c1 = d • a.c1 ∧
      (scaleHom ζ 1 d (one_pow 3) a).c2 = d ^ 2 • a.c2 := by
  have hc : ∀ b : TaftBase k,
      scaleHom ζ 1 d (one_pow 3) (SkewCube.coeffHom _ b) = SkewCube.coeffHom _ b := by
    intro b
    refine DFunLike.congr_fun (f := (scaleHom ζ 1 d (one_pow 3)).comp (SkewCube.coeffHom _))
      (TaftBase.algHom_ext ?_) b
    exact (scaleHom_g ζ (1 : k) d (one_pow 3)).trans (one_smul k (g ζ))
  have hX : scaleHom ζ 1 d (one_pow 3) (SkewCube.X _) = d • SkewCube.X _ := scaleHom_x ζ 1 d _
  conv_lhs => rw [SkewCube.eq_sum a]
  conv_rhs => rw [SkewCube.eq_sum a]
  simp only [map_add, map_mul, hc, hX, mul_smul_comm, smul_mul_assoc, smul_smul]
  constructor <;> simp [pow_two]

/-- A group-like combination `α + β g + γ g²` has orthogonal idempotent coefficients with sum
`1`. -/
theorem coeffs_of_isGroupLikeElem {α β γ : k}
    (ha : IsGroupLikeElem k (α • (1 : Taft ζ) + β • g ζ + γ • g ζ ^ 2)) :
    α + β + γ = 1 ∧ α * α = α ∧ β * β = β ∧ γ * γ = γ ∧ α * β = 0 ∧ α * γ = 0 ∧ β * γ = 0 := by
  have hε := ha.counit_eq_one
  have hc := ha.comul_eq_tmul_self
  simp only [map_add, map_smul, Bialgebra.counit_one, Bialgebra.counit_pow, counit_g, one_pow,
    smul_eq_mul, mul_one] at hε
  simp only [map_add, map_smul, Bialgebra.comul_one, Bialgebra.comul_pow, comul_g,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def] at hc
  let l0 : Taft ζ →ₗ[k] k :=
    { toFun := fun p => p.c0.c0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let l1 : Taft ζ →ₗ[k] k :=
    { toFun := fun p => p.c0.c1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let l2 : Taft ζ →ₗ[k] k :=
    { toFun := fun p => p.c0.c2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have key := fun (l l' : Taft ζ →ₗ[k] k) =>
    congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map l l') hc
  have k00 := key l0 l0
  have k11 := key l1 l1
  have k22 := key l2 l2
  have k01 := key l0 l1
  have k02 := key l0 l2
  have k12 := key l1 l2
  simp [l0, l1, l2, g, pow_two] at k00 k11 k22 k01 k02 k12
  grind

/-- A group-like element of the Taft algebra at a primitive cube root of unity has cube `1`: the
square of the antipode puts it in the group algebra of `⟨g⟩`, where its three coordinates are
orthogonal idempotents of the field with sum `1`. -/
theorem pow_three_eq_one_of_isGroupLikeElem (hζ : (ζ : k) ≠ 1) {a : Taft ζ}
    (ha : IsGroupLikeElem k a) : a ^ 3 = 1 := by
  have h2 : (ζ : k) ^ 2 - 1 ≠ 0 := fun h => hζ (by
    linear_combination ((ζ : k) - 1) * ζ.2 - (ζ : k) * h)
  have hs := antipode_antipode_of_isGroupLikeElem ha
  rw [antipode_antipode_eq] at hs
  obtain ⟨hc1, hc2⟩ := scaleHom_coeff (ζ : k) a
  rw [hs] at hc1 hc2
  have e1 : a.c1 = 0 := (smul_eq_zero.1 (show ((ζ : k) - 1) • a.c1 = 0 by
    rw [sub_smul, one_smul, ← hc1, sub_self])).resolve_left (sub_ne_zero.2 hζ)
  have e2 : a.c2 = 0 := (smul_eq_zero.1 (show ((ζ : k) ^ 2 - 1) • a.c2 = 0 by
    rw [sub_smul, one_smul, ← hc2, sub_self])).resolve_left h2
  have ea : a = a.c0.c0 • (1 : Taft ζ) + a.c0.c1 • g ζ + a.c0.c2 • g ζ ^ 2 := by
    refine SkewCube.ext ?_ ?_ ?_
    · ext <;> simp [g, pow_two]
    · rw [e1]; simp [g, pow_two]
    · rw [e2]; simp [g, pow_two]
  rw [ea] at ha ⊢
  obtain ⟨_, _, _, _, _, _, _⟩ := coeffs_of_isGroupLikeElem ha
  rw [pow_succ, pow_two]
  ext <;> simp [g, pow_two] <;> grind

/-- A group-like linear form on the Taft algebra at a primitive cube root of unity has cube `1`
in the dual. -/
theorem dual_pow_three_eq_one_of_isGroupLikeElem (hζ : (ζ : k) ≠ 1) {β : Dual k (Taft ζ)}
    (hβ : IsGroupLikeElem k β) : β ^ 3 = 1 := by
  have hmul := fun {γ : Dual k (Taft ζ)} (h : IsGroupLikeElem k γ) =>
    Dual.apply_mul_of_isGroupLikeElem h
  have hg3 : β (g ζ) ^ 3 = 1 := by
    have h := Dual.apply_one_of_isGroupLikeElem hβ
    rw [← g_pow_three ζ, pow_succ, pow_two, hmul hβ, hmul hβ] at h
    linear_combination h
  have hg0 : β (g ζ) ≠ 0 := fun h => by simp [h] at hg3
  have hx : β (x ζ) = 0 := by
    have h := congrArg (⇑β) (x_mul_g ζ)
    rw [hmul hβ, map_smul, hmul hβ, smul_eq_mul] at h
    have h' : ((ζ : k) - 1) * (β (g ζ) * β (x ζ)) = 0 := by linear_combination -h
    simpa [sub_eq_zero, hζ, hg0] using h'
  have hm : ∀ f f' : Dual k (Taft ζ), ∀ y : Taft ζ,
      (f * f') y = Dual.dualDistrib k (Taft ζ) (f ⊗ₜ[k] f') (Coalgebra.comul y) :=
    Dual.mul_apply_eq_dualDistrib
  have h3 : IsGroupLikeElem k (β ^ 3) := hβ.pow
  refine Dual.ext fun a => ?_
  induction a using induction_on with
  | hr r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      Dual.apply_one_of_isGroupLikeElem h3, Dual.one_apply, Bialgebra.counit_one]
  | hg =>
    rw [Dual.one_apply, counit_g, pow_succ, pow_two, hm, comul_g, Dual.dualDistrib_tmul, hm,
      comul_g, Dual.dualDistrib_tmul]
    linear_combination hg3
  | hx =>
    rw [Dual.one_apply, counit_x, pow_succ, pow_two, hm, comul_x, map_add,
      Dual.dualDistrib_tmul, Dual.dualDistrib_tmul, hm, comul_x, map_add,
      Dual.dualDistrib_tmul, Dual.dualDistrib_tmul, hx]
    simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb =>
    rw [hmul h3, ha, hb, Dual.one_apply, Dual.one_apply, Dual.one_apply, Bialgebra.counit_mul]

/-- A group-like element of the Drinfeld double of the Taft algebra at a primitive cube root of
unity has cube `1`. -/
theorem double_pow_three_eq_one_of_isGroupLikeElem (hζ : (ζ : k) ≠ 1)
    {c : DrinfeldDouble k (Taft ζ)} (hc : IsGroupLikeElem k c) : c ^ 3 = 1 :=
  DrinfeldDouble.pow_eq_one_of_isGroupLikeElem (n := 3)
    (fun _ => pow_three_eq_one_of_isGroupLikeElem hζ)
    (fun _ => dual_pow_three_eq_one_of_isGroupLikeElem hζ) hc

variable (ζ) in
/-- The sixth power of the antipode of the Taft algebra is the identity. -/
theorem antipode_iterate_six (a : Taft ζ) : (HopfAlgebra.antipode k)^[6] a = a := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, antipode_antipode_eq,
    scaleHom_scaleHom]
  exact (DFunLike.congr_fun (scaleHom_congr ζ _ (by simp) (by
    rw [← mul_assoc, ← pow_two, ← pow_succ]; exact pow_three_eq_one_of_root ζ.2)) a).trans
    (scaleHom_one_one ζ a)

open DrinfeldDouble in
variable (ζ) in
/-- The sixth power of the antipode of the Drinfeld double of the Taft algebra is the
identity. -/
theorem antipode_iterate_six_double (z : DrinfeldDouble k (Taft ζ)) :
    (HopfAlgebra.antipode k)^[6] z = z := by
  have hS := antipode_iterate_six ζ
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hS ⊢
  have hT : ∀ y : Taft ζ, antipodeInv k _ (antipodeInv k _ (antipodeInv k _ (antipodeInv k _
      (antipodeInv k _ (antipodeInv k _ y))))) = y := fun y => by
    conv_lhs => rw [← hS y]
    simp only [antipodeInv_antipode]
  refine induction_inl_mul_inr k (Taft ζ) (p := fun z => HopfAlgebra.antipode k
    (HopfAlgebra.antipode k (HopfAlgebra.antipode k (HopfAlgebra.antipode k
      (HopfAlgebra.antipode k (HopfAlgebra.antipode k z))))) = z) ?_ ?_ ?_ z
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro f h
    repeat rw [HopfAlgebra.antipode_mul_antidistrib]
    simp only [DrinfeldDouble.antipode_def, DrinfeldDouble.antipode_inl,
      DrinfeldDouble.antipode_inr, hS]
    congr 2
    exact Dual.ext fun y => by simp only [dualPrecomp_apply, hT]

open DrinfeldDouble in
/-- In the double of the Taft algebra, `S⁴ (1 ⊗ x) = 1 ⊗ ζ² x` and `S² (1 ⊗ x) = 1 ⊗ ζ x` differ
for `ζ ≠ 1`. -/
theorem antipode_antipode_inr_x_ne (hζ : (ζ : k) ≠ 1) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (inr k (Taft ζ) (x ζ))) ≠
      (HopfAlgebra.antipode k)^[4] (inr k (Taft ζ) (x ζ)) := by
  have hr : ∀ y : Taft ζ, HopfAlgebra.antipode k (inr k (Taft ζ) y : DrinfeldDouble k (Taft ζ)) =
      inr k (Taft ζ) (HopfAlgebra.antipode k y) := fun y => DrinfeldDouble.antipode_inr k _ y
  rw [hr, hr]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hr, hr, hr, hr]
  intro h
  have h' := congrArg (projRight k (Taft ζ)) h
  rw [projRight_inr, projRight_inr] at h'
  have e2 : HopfAlgebra.antipode k (HopfAlgebra.antipode k (x ζ)) = (ζ : k) • x ζ :=
    (antipode_antipode_eq ζ _).trans (scaleHom_x ζ _ _ _)
  rw [e2, map_smul, map_smul, e2, smul_smul] at h'
  have h1 : (ζ : k) = (ζ : k) * (ζ : k) := eq_one_of_smul_x_eq ζ h'
  have hz : (ζ : k) ≠ 0 := fun h0 => by simpa [h0] using ζ.2
  exact hζ (mul_left_cancel₀ hz (by rw [← h1, mul_one]))

end Taft

end Hopf
