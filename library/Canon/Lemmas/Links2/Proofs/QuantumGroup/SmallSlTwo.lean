/-
The small quantum group of `sl₂` as a quotient of `U_q(sl₂)` and by its official presentation.
-/
import Canon.Models.QuantumSl2.SmallRep
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Bridge

/-!
# The small quantum group `u_ζ(sl₂)` and its natural representation

`UqSl2.SmallU ζ ℓ` is the quotient of `U_ζ(sl₂)` by `E ^ ℓ`, `F ^ ℓ` and `K ^ ℓ - 1`; the official
`QuantumGroup.SmallSlTwo ζ ℓ` is presented by `E`, `F` and `K`.  For a primitive root of unity `ζ`
of odd order `ℓ`, the case of the source, the two are the same bialgebra, and the representation
`UqSl2.smallNatRep` is the official simple module of dimension two.  As algebras they agree for
all `ζ` and `ℓ` but `ζ² = 1`, `ℓ ≥ 2`.

## Main statements

* `existsUnique_bialgEquiv_smallSlTwo`: the isomorphism of bialgebras.
* `exists_algEquiv_smallSlTwo_iff`: the inputs for which the algebras agree.
* `toLin'_smallNatRep`: the two-dimensional representations agree.
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open UqSl2 (gen toSmall)

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)

section Algebra

/-- The images of the letters of `U_ζ(sl₂)` in the official small quantum group. -/
private def smallGen : UqSl2.Gen → SmallSlTwo ζ ℓ
  | .E => SmallSlTwo.E ζ ℓ
  | .F => SmallSlTwo.F ζ ℓ
  | .K => SmallSlTwo.K ζ ℓ
  | .Kinv => SmallSlTwo.K ζ ℓ ^ (ℓ - 1)

variable {ζ ℓ}

/-- For `ℓ = 0` the relation `E ^ ℓ = 0` makes the quotient of `U_ζ(sl₂)` zero. -/
private theorem subsingleton_smallU : Subsingleton (UqSl2.SmallU ζ 0) :=
  subsingleton_of_zero_eq_one <| by
    simpa using (UqSl2.Small.toSmall_E_pow (q := ζ) (ℓ := 0)).symm

/-- For `ℓ = 0` the relation `E ^ ℓ = 0` makes the official algebra zero. -/
private theorem subsingleton_smallSlTwo : Subsingleton (SmallSlTwo ζ 0) :=
  subsingleton_of_zero_eq_one <| by simpa using (SmallSlTwo.E_pow ζ 0).symm

/-- The class of `K⁻¹` is the power `K ^ (ℓ - 1)` of the class of `K`. -/
private theorem toSmall_Kinv : toSmall ζ ℓ (gen .Kinv) = toSmall ζ ℓ (gen .K) ^ (ℓ - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact subsingleton_smallU.elim _ _
  refine left_inv_eq_right_inv (a := toSmall ζ ℓ (gen .K)) ?_ ?_
  · rw [← map_mul, UqSl2.Kinv_mul_K, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel hℓ, ← map_pow, UqSl2.Small.toSmall_K_pow]

/-- If `ζ² ≠ 1` then `ζ ≠ ζ⁻¹`. -/
private theorem sub_inv_ne_zero (h : (ζ : k) ^ 2 ≠ 1) : (ζ : k) - (ζ : k)⁻¹ ≠ 0 := fun h0 => h <| by
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h0]
  exact mul_inv_cancel₀ ζ.ne_zero

/-- The commutator relation of the official algebra holds in the quotient of `U_ζ(sl₂)`. -/
private theorem toSmall_commutator (h : (ζ : k) ^ 2 ≠ 1 ∨ ℓ ≤ 1) :
    toSmall ζ ℓ (gen .E) * toSmall ζ ℓ (gen .F) - toSmall ζ ℓ (gen .F) * toSmall ζ ℓ (gen .E) =
      ((ζ : k) - (ζ : k)⁻¹)⁻¹ •
        (toSmall ζ ℓ (gen .K) - toSmall ζ ℓ (gen .K) ^ (ℓ - 1)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact subsingleton_smallU.elim _ _
  rw [← toSmall_Kinv, ← map_mul (toSmall ζ ℓ), ← map_mul (toSmall ζ ℓ),
    ← map_sub (toSmall ζ ℓ), ← map_sub (toSmall ζ ℓ)]
  rcases h with h | h
  · rw [← UqSl2.E_F_comm, Units.val_inv_eq_inv_val, map_smul, inv_smul_smul₀ (sub_inv_ne_zero h)]
  · obtain rfl : ℓ = 1 := by omega
    have hE : toSmall ζ 1 (gen .E) = 0 := by
      simpa using UqSl2.Small.toSmall_E_pow (q := ζ) (ℓ := 1)
    have hK : toSmall ζ 1 (gen .K) = 1 := by
      simpa using UqSl2.Small.toSmall_K_pow (q := ζ) (ℓ := 1)
    have hKi : toSmall ζ 1 (gen .Kinv) = 1 := by rw [toSmall_Kinv, Nat.sub_self, pow_zero]
    simp [hE, hK, hKi]

/-- The relations of `U_ζ(sl₂)` hold in the official algebra. -/
private theorem smallGen_rel (h : (ζ : k) ^ 2 ≠ 1 ∨ ℓ ≤ 1)
    ⦃x y : FreeAlgebra k UqSl2.Gen⦄ (r : UqSl2.Rel ζ x y) :
    FreeAlgebra.lift k (smallGen ζ ℓ) x = FreeAlgebra.lift k (smallGen ζ ℓ) y := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact subsingleton_smallSlTwo.elim _ _
  cases r
  · simp [smallGen, ← pow_succ', Nat.sub_add_cancel hℓ, SmallSlTwo.K_pow]
  · simp [smallGen, ← pow_succ, Nat.sub_add_cancel hℓ, SmallSlTwo.K_pow]
  · simp [smallGen, SmallSlTwo.K_mul_E]
  · simp [smallGen, SmallSlTwo.K_mul_F, zpow_neg]
  · simp only [map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply, smallGen,
      Units.val_inv_eq_inv_val, SmallSlTwo.E_mul_F_sub]
    rcases h with h | h
    · rw [smul_inv_smul₀ (sub_inv_ne_zero h)]
    · obtain rfl : ℓ = 1 := by omega
      have hK : SmallSlTwo.K ζ 1 = 1 := by simpa using SmallSlTwo.K_pow ζ 1
      simp [hK]

/-- For `ζ² = 1` there is a representation of the quotient of `U_ζ(sl₂)` on which `E` and `F` do
not commute. -/
private theorem not_commute (hζ : (ζ : k) ^ 2 = 1) (hℓ : 2 ≤ ℓ) :
    toSmall ζ ℓ (gen .E * gen .F - gen .F * gen .E) ≠ 0 := by
  have h0 : (ζ : k) - ((ζ⁻¹ : kˣ) : k) = 0 := by
    rw [sub_eq_zero, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left (by rw [← sq, hζ])
  have h2 : ((ζ ^ (-2 : ℤ) : kˣ) : k) = 1 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, zpow_ofNat, Units.val_pow_eq_pow_val, hζ, inv_one]
  let x : UqSl2.Gen → Matrix (Fin 2) (Fin 2) k
    | .E => !![0, 1; 0, 0]
    | .F => !![0, 0; 1, 0]
    | .K => 1
    | .Kinv => 1
  have hE : x .E ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, sq, Matrix.mul_apply]
  have hF : x .F ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, sq, Matrix.mul_apply]
  let ρ : UqSl2.U ζ →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k x, by
      rintro _ _ ⟨⟩
      · simp [x]
      · simp [x]
      · simp [x, hζ]
      · rw [map_smul, h2, one_smul, map_mul, map_mul]
        simp [x]
      · rw [map_smul, h0, zero_smul, map_sub]
        simp [x]⟩
  have hρ : ∀ g, ρ (gen g) = x g := fun g => by simp [ρ]
  let σ : UqSl2.SmallU ζ ℓ →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    RingQuot.liftAlgHom k ⟨ρ, by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
      rintro _ _ ⟨⟩
      · rw [map_pow, hρ, pow_add, hE, zero_mul, map_zero]
      · rw [map_pow, hρ, pow_add, hF, zero_mul, map_zero]
      · rw [map_pow, hρ, map_one]
        exact one_pow _⟩
  intro h
  have h' : ρ (gen .E * gen .F - gen .F * gen .E) = 0 := by
    have := congrArg σ h
    rwa [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at this
  have := congrFun (congrFun h' 0) 0
  simp [hρ, x] at this

variable (ζ ℓ)

/-- The quotient `UqSl2.SmallU ζ ℓ` of `U_ζ(sl₂)` is the official algebra
`QuantumGroup.SmallSlTwo ζ ℓ`, by an isomorphism that sends the classes of `E`, `F` and `K` to the
generators of the same names, for all `ζ` and `ℓ` except `ζ² = 1` with `ℓ ≥ 2`. -/
theorem exists_algEquiv_smallSlTwo_iff :
    (∃ e : UqSl2.SmallU ζ ℓ ≃ₐ[k] SmallSlTwo ζ ℓ, e (toSmall ζ ℓ (gen .E)) = SmallSlTwo.E ζ ℓ ∧
      e (toSmall ζ ℓ (gen .F)) = SmallSlTwo.F ζ ℓ ∧
      e (toSmall ζ ℓ (gen .K)) = SmallSlTwo.K ζ ℓ) ↔ (ζ : k) ^ 2 ≠ 1 ∨ ℓ ≤ 1 := by
  constructor
  · rintro ⟨e, hE, hF, -⟩
    by_contra! h
    have h0 : (ζ : k) - (ζ : k)⁻¹ = 0 := sub_eq_zero.2 <|
      eq_inv_of_mul_eq_one_left (by rw [← sq, h.1])
    refine not_commute h.1 h.2 (e.injective ?_)
    rw [map_zero, map_sub (toSmall ζ ℓ), map_mul (toSmall ζ ℓ), map_mul (toSmall ζ ℓ), map_sub,
      map_mul, map_mul, hE, hF, SmallSlTwo.E_mul_F_sub, h0, inv_zero, zero_smul]
  · intro h
    let f : SmallSlTwo ζ ℓ →ₐ[k] UqSl2.SmallU ζ ℓ :=
      SmallSlTwo.lift (toSmall ζ ℓ (gen .E)) (toSmall ζ ℓ (gen .F)) (toSmall ζ ℓ (gen .K))
        (by rw [← map_pow, UqSl2.Small.toSmall_K_pow])
        (by rw [← map_pow, UqSl2.Small.toSmall_E_pow])
        (by rw [← map_pow, UqSl2.Small.toSmall_F_pow])
        (by rw [← map_mul, UqSl2.K_mul_E, map_smul, map_mul, Units.val_pow_eq_pow_val])
        (by rw [← map_mul, UqSl2.K_mul_F, map_smul, map_mul, zpow_neg, Units.val_inv_eq_inv_val,
          zpow_ofNat, Units.val_pow_eq_pow_val])
        (toSmall_commutator h)
    let g₀ : UqSl2.U ζ →ₐ[k] SmallSlTwo ζ ℓ :=
      RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (smallGen ζ ℓ), smallGen_rel h⟩
    have hg₀ : ∀ g, g₀ (gen g) = smallGen ζ ℓ g := fun g => by simp [g₀]
    let g : UqSl2.SmallU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ := RingQuot.liftAlgHom k ⟨g₀, by
      rintro _ _ ⟨⟩ <;>
        simp [hg₀, smallGen, SmallSlTwo.E_pow, SmallSlTwo.F_pow, SmallSlTwo.K_pow]⟩
    have hg : ∀ x, g (toSmall ζ ℓ (gen x)) = smallGen ζ ℓ x := fun x =>
      (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (hg₀ x)
    refine ⟨AlgEquiv.ofAlgHom g f ?_ ?_, hg .E, hg .F, hg .K⟩
    · exact SmallSlTwo.algHom_ext ζ ℓ (by simp [f, hg, smallGen]) (by simp [f, hg, smallGen])
        (by simp [f, hg, smallGen])
    · exact UqSl2.Small.smallAlgHom_ext fun x => by
        cases x <;> simp [f, hg, smallGen, toSmall_Kinv]

end Algebra

section Root

variable [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] SmallSlTwo.isSmallRoot

/-- For `ℓ` odd and `ζ` a primitive `ℓ`-th root of unity there is exactly one isomorphism of
bialgebras from the quotient `UqSl2.SmallU ζ ℓ` of `U_ζ(sl₂)` to the official small quantum group
`QuantumGroup.SmallSlTwo ζ ℓ` that sends the classes of `E`, `F` and `K` to the generators of the
same names. -/
theorem existsUnique_bialgEquiv_smallSlTwo :
    ∃! e : UqSl2.SmallU ζ ℓ ≃ₐc[k] SmallSlTwo ζ ℓ,
      e (toSmall ζ ℓ (gen .E)) = SmallSlTwo.E ζ ℓ ∧
      e (toSmall ζ ℓ (gen .F)) = SmallSlTwo.F ζ ℓ ∧
      e (toSmall ζ ℓ (gen .K)) = SmallSlTwo.K ζ ℓ := by
  refine ⟨(SmallSlTwo.equivQuotient ζ ℓ).symm, ⟨SmallSlTwo.ofQuotient_gen ζ ℓ .E,
    SmallSlTwo.ofQuotient_gen ζ ℓ .F, SmallSlTwo.ofQuotient_gen ζ ℓ .K⟩, fun e h => ?_⟩
  refine BialgEquiv.ext fun x => DFunLike.congr_fun
    (f := (e : UqSl2.SmallU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ)) (g := SmallSlTwo.ofQuotient ζ ℓ)
    (UqSl2.Small.smallAlgHom_ext fun g => ?_) x
  change e (toSmall ζ ℓ (gen g)) = SmallSlTwo.ofQuotient ζ ℓ (toSmall ζ ℓ (gen g))
  rw [SmallSlTwo.ofQuotient_gen]
  cases g
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · rw [SmallSlTwo.toSmall_Kinv, map_pow, h.2.2]
    rfl

/-- For `ℓ ≥ 2` odd and `ζ` a primitive `ℓ`-th root of unity the natural representation of
`UqSl2.SmallU ζ ℓ` by matrices is the official simple module
`QuantumGroup.SmallSlTwo.simpleRep ζ ℓ 1` of dimension two, along the isomorphism that matches the
generators. -/
theorem toLin'_smallNatRep (hζ : (ζ : k) ^ ℓ = 1) (hℓ : 2 ≤ ℓ) (x : SmallSlTwo ζ ℓ) :
    Matrix.toLin' (UqSl2.smallNatRep ζ ℓ hζ hℓ (SmallSlTwo.equivQuotient ζ ℓ x)) =
      SmallSlTwo.simpleRep ζ ℓ 1 hℓ x := by
  refine DFunLike.congr_fun
    (f := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
      ((UqSl2.smallNatRep ζ ℓ hζ hℓ).comp (SmallSlTwo.algEquivQuotient ζ ℓ :
        SmallSlTwo ζ ℓ →ₐ[k] UqSl2.SmallU ζ ℓ)))
    (g := SmallSlTwo.simpleRep ζ ℓ 1 hℓ) (SmallSlTwo.algHom_ext ζ ℓ ?_ ?_ ?_) x
  · change Matrix.toLinAlgEquiv' (UqSl2.smallNatRep ζ ℓ hζ hℓ
      (SmallSlTwo.algEquivQuotient ζ ℓ (SmallSlTwo.E ζ ℓ))) =
        Matrix.toLinAlgEquiv' (SmallSlTwo.lift _ _ _ _ _ _ _ _ _ (SmallSlTwo.E ζ ℓ))
    rw [SmallSlTwo.algEquivQuotient_E, UqSl2.smallNatRep_toSmall, UqSl2.natRep_gen,
      SmallSlTwo.lift_E]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UqSl2.natGen, SmallSlTwo.eMatrix, SmallSlTwo.eWeight, balancedInt]
  · change Matrix.toLinAlgEquiv' (UqSl2.smallNatRep ζ ℓ hζ hℓ
      (SmallSlTwo.algEquivQuotient ζ ℓ (SmallSlTwo.F ζ ℓ))) =
        Matrix.toLinAlgEquiv' (SmallSlTwo.lift _ _ _ _ _ _ _ _ _ (SmallSlTwo.F ζ ℓ))
    rw [SmallSlTwo.algEquivQuotient_F, UqSl2.smallNatRep_toSmall, UqSl2.natRep_gen,
      SmallSlTwo.lift_F]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UqSl2.natGen, SmallSlTwo.fMatrix]
  · change Matrix.toLinAlgEquiv' (UqSl2.smallNatRep ζ ℓ hζ hℓ
      (SmallSlTwo.algEquivQuotient ζ ℓ (SmallSlTwo.K ζ ℓ))) =
        Matrix.toLinAlgEquiv' (SmallSlTwo.lift _ _ _ _ _ _ _ _ _ (SmallSlTwo.K ζ ℓ))
    rw [SmallSlTwo.algEquivQuotient_K, UqSl2.smallNatRep_toSmall, UqSl2.natRep_gen,
      SmallSlTwo.lift_K]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UqSl2.natGen, SmallSlTwo.kMatrix]

end Root

end Published2.Links.QuantumGroup
