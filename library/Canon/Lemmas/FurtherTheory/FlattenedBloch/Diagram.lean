/-
The extended Bloch group and the Bloch group.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Exact
import Canon.Lemmas.FurtherTheory.FlattenedBloch.ExteriorSquare

/-!
# The diagram of the extended Bloch group

With `β t = Log t ∧ π i` and `ε (w₁ ∧ w₂) = -2 (exp w₁ ∧ exp w₂)` the squares `ν χ = β` and
`ν' π = ε ν` commute, where `π` forgets the integers of a flattening. So `χ` takes the roots of
unity, and no other unit, into the extended Bloch group; the extended Bloch group maps onto the
Bloch group, with the image of the roots of unity as kernel, a copy of `ℚ/ℤ`; and the image of `ν`
is the preimage of that of `ν'`, so the two have the same cokernel.

## Main results

* `FurtherTheory.FlattenedBlochGroup.nu_chi`, `nu_toPreBloch`: the two squares.
* `FurtherTheory.FlattenedBlochGroup.chi_mem_blochGroup_iff`.
* `FurtherTheory.FlattenedBlochGroup.mem_blochGroup_and_toPreBloch_eq_zero_iff`.
* `FurtherTheory.FlattenedBlochGroup.map_blochGroup`, `range_nu`.
* `FurtherTheory.FlattenedBlochGroup.exists_equiv_kernel`: the kernel is `ℚ/ℤ`.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Additive Complex DecoratedSimplex

open scoped Real

/-- The value of `ν` on a class is the wedge of the first two log-parameters. -/
theorem nu_symbol (F : Flattening) :
    nu (PreBlochGroup.symbol F) = wedge (F.logParam 0) (F.logParam 1) :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

/-- The composite of `χ` and `ν` takes a unit to the wedge of its logarithm with `π i`. -/
theorem nu_chi (t : Additive ℂˣ) : nu (chi t) = wedge (log t.toMul) (π * I) := by
  by_cases h : (t.toMul : ℂ) = 1
  · rw [show t = 0 from Additive.toMul.injective (Units.ext h)]
    simp
  · have e := chi_units_fst ⟨t.toMul, t.toMul.ne_zero, h⟩ 0 0
    rw [show PreBloch.Shape.units ⟨t.toMul, t.toMul.ne_zero, h⟩ = (t, _) from
      Prod.ext (Additive.toMul.injective (Units.ext rfl)) rfl] at e
    rw [e, map_sub, nu_symbol, nu_symbol]
    simp [Flattening.logParam]

/-- Forgetting the integers is compatible with `ν` through `w₁ ∧ w₂ ↦ -2 (exp w₁ ∧ exp w₂)`. -/
theorem nu_toPreBloch (x : PreBlochGroup) : PreBloch.nu (toPreBloch x) = expSquare (nu x) := by
  refine DFunLike.congr_fun (hom_ext (f := PreBloch.nu.comp toPreBloch)
    (g := expSquare.comp nu) fun F => ?_) x
  have h := nu_symbolOrZero F.z.2.1 F.z.2.2 F.p F.q
  rw [symbolOrZero, dif_pos F.z.2] at h
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, toPreBloch_symbol, nu_symbol,
    expSquare_wedge]
  exact h

/-- A unit has finite order exactly when its principal logarithm is a rational multiple of
`π i`. -/
theorem isOfFinOrder_iff (t : ℂˣ) : IsOfFinOrder t ↔ ∃ r : ℚ, log t = r * (π * I) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, h⟩
    have h₁ : exp (n * log t) = 1 := by
      rw [exp_nat_mul, exp_log t.ne_zero, ← Units.val_pow_eq_pow_val, h, Units.val_one]
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h₁
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨2 * k / n, mul_left_cancel₀ hn' (hk.trans ?_)⟩
    push_cast
    field_simp
  · rintro ⟨r, h⟩
    refine ⟨2 * r.den, by positivity, Units.ext ?_⟩
    have hd : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
    have h₁ : ((2 * r.den : ℕ) : ℂ) * log t = r.num * (2 * π * I) := by
      rw [h, Rat.cast_def]
      push_cast
      field_simp
    rw [Units.val_pow_eq_pow_val, ← exp_log t.ne_zero, ← exp_nat_mul, h₁, exp_int_mul_two_pi_mul_I,
      Units.val_one]

/-- The homomorphism `χ` takes the roots of unity, and no other unit, into the extended Bloch
group. -/
theorem chi_mem_blochGroup_iff (t : Additive ℂˣ) :
    chi t ∈ blochGroup ↔ IsOfFinOrder t.toMul := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [isOfFinOrder_iff, ← wedge_eq_zero_iff hπ, ← nu_chi]
  exact Iff.rfl

/-- The elements of the extended Bloch group without a shape are the images of the roots of
unity. -/
theorem mem_blochGroup_and_toPreBloch_eq_zero_iff (x : PreBlochGroup) :
    x ∈ blochGroup ∧ toPreBloch x = 0 ↔ ∃ ζ : ℂˣ, IsOfFinOrder ζ ∧ x = chi (ofMul ζ) := by
  constructor
  · rintro ⟨hx, h₀⟩
    obtain ⟨t, rfl⟩ : x ∈ chi.range := ker_toPreBloch ▸ h₀
    exact ⟨t.toMul, (chi_mem_blochGroup_iff t).1 hx, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨(chi_mem_blochGroup_iff _).2 hζ, toPreBloch_chi _⟩

/-- A wedge with `π i` is the value of `ν` at a value of `χ`. -/
theorem exists_nu_chi_eq {y : ⋀[ℤ]^2 ℂ} (h : expSquare y = 0) : ∃ t, nu (chi t) = y := by
  obtain ⟨u, rfl⟩ := (expSquare_eq_zero_iff y).1 h
  obtain ⟨k, hk⟩ := exists_eq_log_expUnit u
  refine ⟨expUnit u, ?_⟩
  rw [nu_chi, hk, map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply, two_mul,
    map_add, AddMonoidHom.add_apply, wedge_self, add_zero, smul_zero, add_zero]

/-- The extended Bloch group maps onto the Bloch group. -/
theorem map_blochGroup : blochGroup.map toPreBloch = PreBloch.blochGroup := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    show PreBloch.nu (toPreBloch x) = 0
    rw [nu_toPreBloch, show nu x = 0 from hx, map_zero]
  · obtain ⟨x, rfl⟩ := toPreBloch_surjective y
    obtain ⟨t, ht⟩ := exists_nu_chi_eq ((nu_toPreBloch x).symm.trans hy)
    refine ⟨x - chi t, ?_, by rw [map_sub, toPreBloch_chi, sub_zero]⟩
    show nu (x - chi t) = 0
    rw [map_sub, ht, sub_self]

/-- The image of `ν` is the preimage of the image of the map of the pre-Bloch group, so that both
maps have the same cokernel. -/
theorem range_nu : nu.range = PreBloch.nu.range.comap expSquare := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨toPreBloch x, nu_toPreBloch x⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := toPreBloch_surjective z
    obtain ⟨t, ht⟩ := exists_nu_chi_eq (y := y - nu x) (by
      rw [map_sub, ← hz, nu_toPreBloch, sub_self])
    exact ⟨x + chi t, by rw [map_add, ht, add_sub_cancel]⟩

/-- The kernel of the map from the extended Bloch group to the Bloch group is `ℚ/ℤ`, the class of
`r` going to the value of `χ` at `exp (2 π i r)`. -/
theorem exists_equiv_kernel :
    ∃ e : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) ≃+ (blochGroup ⊓ toPreBloch.ker : AddSubgroup _),
      ∀ r : ℚ, (e r : PreBlochGroup) = chi (expUnit (r * (2 * π * I))) := by
  let f : ℚ →+ PreBlochGroup := (chi.comp expUnit).comp
    (AddMonoidHom.mk' (fun r : ℚ => (r : ℂ) * (2 * π * I)) fun r s => by push_cast; ring)
  have hf : ∀ r, f r = chi (expUnit (r * (2 * π * I))) := fun _ => rfl
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hker : AddSubgroup.zmultiples (1 : ℚ) = f.ker := by
    ext r
    rw [AddMonoidHom.mem_ker, hf, map_eq_zero_iff chi chi_injective, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      refine Additive.toMul.injective (Units.ext ?_)
      show exp _ = 1
      rw [exp_eq_one_iff]
      exact ⟨k, by simp⟩
    · intro h
      obtain ⟨k, hk⟩ := exp_eq_one_iff.1
        (show exp (r * (2 * π * I)) = 1 from congrArg (fun t : Additive ℂˣ => (t.toMul : ℂ)) h)
      refine ⟨k, ?_⟩
      have := mul_right_cancel₀ hπ hk
      rw [zsmul_one]
      exact_mod_cast this.symm
  have hrange : f.range = blochGroup ⊓ toPreBloch.ker := by
    ext x
    rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, mem_blochGroup_and_toPreBloch_eq_zero_iff]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨(expUnit (r * (2 * π * I))).toMul, isOfFinOrder_iff_pow_eq_one.2
        ⟨r.den, r.den_pos, Units.ext ?_⟩, rfl⟩
      show exp (r * (2 * π * I)) ^ r.den = 1
      have hd : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
      rw [← exp_nat_mul, Rat.cast_def, ← mul_assoc, mul_div_cancel₀ _ hd, exp_int_mul_two_pi_mul_I]
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨r, hr⟩ := (isOfFinOrder_iff ζ).1 hζ
      refine ⟨r / 2, ?_⟩
      rw [hf, show ((r / 2 : ℚ) : ℂ) * (2 * π * I) = log ζ by rw [hr]; push_cast; ring]
      exact congrArg chi (expUnit_log (ofMul ζ))
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    ((QuotientAddGroup.quotientKerEquivRange f).trans (AddEquiv.addSubgroupCongr hrange)),
    fun r => rfl⟩

end FurtherTheory.FlattenedBlochGroup

end
