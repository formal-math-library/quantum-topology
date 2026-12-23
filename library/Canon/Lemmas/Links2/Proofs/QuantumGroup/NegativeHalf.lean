import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.StandardForms.CanonicalBasis.NegativePart
import Canon.Other.Proofs.Lemmas.QuantumGroup.CongrModQ
import Canon.Other.Proofs.QuantumGroup.CanonicalBasis
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic

/-!
# The structure of Lusztig's algebra `f`

The library has a second version of Lusztig's algebra `f` inside its proofs,
`Canon.NegativeHalf`, presented by the quantum Serre relations. By the theorem of Gabber and Kac
it is isomorphic to `QuantumGroup.LusztigAlgebraB`, the quotient of the free algebra by the radical
of Lusztig's form; the isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` is given by `θ_i ↦ θ_i`.
Every Cartan datum of the one structure comes from exactly one of the other, by
`SharedLemmasB.toOther_bijective`, so the statements below are about all Cartan data. They say that
the isomorphism carries along the rest of the structure of `f`.

## Main results

* `Published2.Links.NegativeHalf.map_weightSpace`: the homogeneous components.
* `Published2.Links.NegativeHalf.form_ofOther`: Lusztig's bilinear form.
* `Published2.Links.NegativeHalf.ofOther_kashiwaraE`: Kashiwara's operators `ẽ_i`.
* `Published2.Links.NegativeHalf.isAlmostOrthonormal_image_iff`: almost orthonormal sets.
* `Published2.Links.NegativeHalf.image_canonicalBasis`: the canonical basis.
* `Published2.Links.NegativeHalf.injective_and_image_integralForm`: the integral form, as a form of
  the negative part of the quantum group.
-/

namespace Published2.Links.NegativeHalf

open QuantumGroup
open LusztigAlgebraB (ofOther ofOther_theta ofOther_dividedPower ofOther_mem_integralForm_iff)

variable {I : Type*} (C : CartanDatum I)

/-- **The homogeneous components.** The isomorphism of the two versions of `f` carries the
component `f_ν` of the one onto the component `f_ν` of the other, for every `ν ∈ ℕ[I]`. -/
theorem map_weightSpace (ν : I →₀ ℕ) :
    (Canon.NegativeHalf.weightSpace (D := C.toOther) ν).map (ofOther C).toLinearMap =
      LusztigAlgebraB.weightSpace C ν := by
  rw [Canon.NegativeHalf.weightSpace, Submodule.map_span, LusztigAlgebraB.weightSpace]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl, rfl⟩, rfl⟩
    refine ⟨w, rfl, ?_⟩
    simp [LusztigAlgebraB.mk_word_eq_prod, map_list_prod, Function.comp_def]
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨_, ⟨w, rfl, rfl⟩, ?_⟩
    simp [LusztigAlgebraB.mk_word_eq_prod, map_list_prod, Function.comp_def]

/-- The skew derivations `e'_i` of the two versions of `f` agree. -/
theorem ofOther_skewDerivation (i : I) (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.skewDerivation i x) =
      LusztigAlgebraB.der C i (ofOther C x) := by
  classical
  have htwist : ∀ y, ofOther C (Canon.NegativeHalf.twist i y) =
      LusztigAlgebraB.twist C i (ofOther C y) := by
    have h : (ofOther C).toAlgHom.comp (Canon.NegativeHalf.twist i) =
        (LusztigAlgebraB.twist C i).comp (ofOther C).toAlgHom :=
      Canon.NegativeHalf.algHom_ext fun j => by
        simp [Canon.CartanDatum.dot, CartanDatum.pairing]
    exact DFunLike.congr_fun h
  induction x using Canon.NegativeHalf.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta j =>
    rw [Canon.NegativeHalf.skewDerivation_theta, ofOther_theta, LusztigAlgebraB.der_theta]
    split_ifs <;> simp
  | mul a b ha hb =>
    rw [Canon.NegativeHalf.skewDerivation_mul, map_add, map_mul, map_mul, map_mul, ha, hb, htwist,
      LusztigAlgebraB.der_mul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The bar involutions of the two versions of `f` agree. -/
theorem ofOther_bar (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.bar x) = LusztigAlgebraB.bar C (ofOther C x) := by
  have h : ∀ r, Canon.barQ r = ratFuncBar r := fun _ => rfl
  induction x using Canon.NegativeHalf.induction with
  | algebraMap r => simp [LusztigAlgebraB.bar_algebraMap, h]
  | theta i => simp
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **Lusztig's form.** The bilinear forms on the two versions of `f` agree. -/
theorem form_ofOther (x y : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.form C (ofOther C x) (ofOther C y) =
      Canon.NegativeHalf.form C.toOther x y := by
  have hone : ∀ y, LusztigAlgebraB.form C 1 (ofOther C y) =
      Canon.NegativeHalf.augmentation C.toOther y := fun y => by
    induction y using Canon.NegativeHalf.induction with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | theta i => simp [LusztigAlgebraB.form_one_theta]
    | mul a b ha hb => rw [map_mul, LusztigAlgebraB.form_one_mul, ha, hb, map_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  -- both forms satisfy the same recursion in the first variable
  suffices key : ∀ a w : Canon.NegativeHalf C.toOther,
      (∀ y, LusztigAlgebraB.form C (ofOther C w) (ofOther C y) =
        Canon.NegativeHalf.form C.toOther w y) →
      ∀ y, LusztigAlgebraB.form C (ofOther C (a * w)) (ofOther C y) =
        Canon.NegativeHalf.form C.toOther (a * w) y by
    simpa using key x 1 (fun y => by rw [map_one, hone, Canon.NegativeHalf.form_one_left]) y
  intro a
  induction a using Canon.NegativeHalf.induction with
  | algebraMap r =>
    intro w hw y
    simp [← Algebra.smul_def, hw]
  | theta i =>
    intro w hw y
    rw [map_mul, ofOther_theta, LusztigAlgebraB.form_theta_mul, ← ofOther_skewDerivation, hw,
      Canon.NegativeHalf.form_theta_mul, Canon.NegativeHalf.formWeight]
    simp
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb =>
    intro w hw y
    rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha _ hw,
      hb _ hw]

/-- **Kashiwara's operators.** The operators `ẽ_i` on the two versions of `f` agree. -/
theorem ofOther_kashiwaraE (i : I) (x : Canon.NegativeHalf C.toOther) :
    ofOther C (Canon.NegativeHalf.kashiwaraE C.toOther i x) =
      LusztigAlgebraB.kashiwaraE C i (ofOther C x) := by
  have hker : ∀ u, LusztigAlgebraB.der C i u = 0 →
      Canon.NegativeHalf.skewDerivation i ((ofOther C).symm u) = 0 := fun u hu =>
    (ofOther C).injective <| by
      rw [ofOther_skewDerivation, AlgEquiv.apply_symm_apply, hu, map_zero]
  have h := LusztigAlgebraB.eq_kashiwaraE C i
    ((ofOther C).toLinearEquiv.conj (Canon.NegativeHalf.kashiwaraE C.toOther i))
    (fun u hu => ?_) fun n u hu => ?_
  · rw [← h]
    simp [LinearEquiv.conj_apply]
  · simp [LinearEquiv.conj_apply, Canon.NegativeHalf.kashiwaraE_eq_zero (hker u hu)]
  · rw [← ofOther_dividedPower, ← ofOther_dividedPower]
    simp [LinearEquiv.conj_apply, Canon.NegativeHalf.kashiwaraE_dividedPower_mul (hker u hu)]

open scoped RatFunc in
/-- The condition `x ∈ e + q ℤ[[q]]`, read on the expansion of `x` at `q = 0`. -/
theorem isCongrModQ_iff {x : RatFunc ℚ} {e : ℤ} :
    Canon.NegativeHalf.IsCongrModQ x e ↔ ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) x = (e : LaurentSeries ℚ) +
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  have h : ∀ p : PowerSeries ℤ, (e : LaurentSeries ℚ) +
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.X * p + PowerSeries.C e)) := fun p => by
    simp [add_comm]
  rw [Canon.NegativeHalf.isCongrModQ_iff_coe]
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact ⟨_, hf.trans (by rw [h, ← PowerSeries.eq_X_mul_shift_add_const f])⟩
  · rintro ⟨p, hp⟩
    exact ⟨PowerSeries.X * p + PowerSeries.C e, by simp, hp.trans (h p)⟩

/-- **Almost orthonormal sets.** A subset of the one version of `f` is almost orthonormal exactly
when its image in the other is. -/
theorem isAlmostOrthonormal_image_iff (B : Set (Canon.NegativeHalf C.toOther)) :
    LusztigAlgebraB.IsAlmostOrthonormal C (ofOther C '' B) ↔
      Canon.NegativeHalf.IsAlmostOrthonormal B := by
  simp only [LusztigAlgebraB.IsAlmostOrthonormal, Canon.NegativeHalf.IsAlmostOrthonormal,
    Set.forall_mem_image, form_ofOther, isCongrModQ_iff, (ofOther C).injective.eq_iff,
    Int.cast_one, Int.cast_zero]
  refine forall₂_congr fun b hb => ⟨fun h => ⟨by simpa using h hb, fun b' hb' hne => ?_⟩,
    fun h b' hb' => ?_⟩
  · simpa [hne.symm] using h hb'
  · rcases eq_or_ne b b' with rfl | hne
    · simpa using h.1
    · simpa [hne] using h.2 b' hb' hne.symm

/-- The signed bases of the two versions of `f` agree: that the elements are homogeneous, which is
asked for in the one definition only, follows from the other conditions. -/
theorem ofOther_mem_signedBasis_iff (x : Canon.NegativeHalf C.toOther) :
    ofOther C x ∈ LusztigAlgebraB.signedBasis C ↔
      x ∈ Canon.NegativeHalf.signedBasis C.toOther := by
  have hbar : LusztigAlgebraB.bar C (ofOther C x) = ofOther C x ↔ Canon.NegativeHalf.bar x = x := by
    rw [← ofOther_bar, (ofOther C).injective.eq_iff]
  have hnorm : LusztigAlgebraB.IsAlmostOrthonormal C {ofOther C x} ↔
      Canon.NegativeHalf.IsCongrModQ (Canon.NegativeHalf.form C.toOther x x) 1 := by
    rw [← Set.image_singleton, isAlmostOrthonormal_image_iff]
    simp [Canon.NegativeHalf.IsAlmostOrthonormal]
  refine ⟨fun h => ⟨(ofOther_mem_integralForm_iff C x).1 h.2.1, hbar.1 h.2.2.1, hnorm.1 h.2.2.2⟩,
    fun h => ?_⟩
  have h1 := (ofOther_mem_integralForm_iff C x).2 h.1
  have h2 := hbar.2 h.2.1
  have h3 := hnorm.2 h.2.2
  refine ⟨?_, h1, h2, h3⟩
  obtain ⟨b, hb, hx⟩ :=
    (LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C).exists_eq_or_eq_neg h1 h2 h3
  obtain ⟨ν, hν⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis
    (IntegrableModule.RootForm.loopOutput C) (LusztigAlgebraB.globalInv C) hb
  refine ⟨ν, ?_⟩
  rcases hx with hx | hx <;> rw [hx]
  · exact hν
  · exact neg_mem hν

/-- The leading terms `x ≡ θ_i^(n) y` modulo `θ_i^(n+1) f` of the two versions of `f` agree. -/
theorem exists_sub_dividedPower_mul_eq_iff (i : I) (n : ℕ) (x y : Canon.NegativeHalf C.toOther) :
    (∃ z, ofOther C x -
        dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) n * ofOther C y =
          LusztigAlgebraB.theta C i ^ (n + 1) * z) ↔
      ∃ z, x - Canon.NegativeHalf.dividedPower i n * y =
        Canon.NegativeHalf.theta i ^ (n + 1) * z := by
  rw [(ofOther C).surjective.exists]
  refine exists_congr fun z => ?_
  rw [← ofOther_dividedPower, ← ofOther_theta, ← map_pow, ← map_mul, ← map_mul, ← map_sub,
    (ofOther C).injective.eq_iff]

/-- **The canonical basis.** The isomorphism of the two versions of `f` carries the canonical basis
of the one onto the canonical basis of the other. -/
theorem image_canonicalBasis :
    ofOther C '' Canon.NegativeHalf.canonicalBasis C.toOther =
      LusztigAlgebraB.canonicalBasis C := by
  refine Set.Subset.antisymm ?_ fun G hG => ?_
  · rintro _ ⟨x, hx, rfl⟩ S hS
    induction hx with
    | one => rw [map_one]; exact hS.1
    | leading i n x y hn hx hy hyi hlead ih =>
      refine hS.2 i n _ _ ih ?_ ((ofOther_mem_signedBasis_iff C x).2 hx)
        ((exists_sub_dividedPower_mul_eq_iff C i n x y).2 hlead)
      rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := (ofOther C).surjective z
      rw [← ofOther_theta, ← map_mul] at hz
      exact hyi z ((ofOther C).injective hz)
  · -- every member of the global basis has a leading term `θ_i^(c) g` with `c ≥ 1`
    have h := IntegrableModule.RootForm.loopOutput C
    have hf := LusztigAlgebraB.globalInv C
    rw [LusztigAlgebraB.canonicalBasis_eq_globalBasis h hf] at hG
    obtain ⟨ξ, hξ⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis h hf hG
    induction hd : ξ.degree using Nat.strong_induction_on generalizing ξ G with
    | _ d ih =>
      by_cases h0 : ξ = 0
      · subst h0
        rw [LusztigAlgebraB.eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hξ]
        exact ⟨1, .one, map_one _⟩
      obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, he, -, hL⟩ :=
        LusztigAlgebraB.exists_sub_mem_lowerForm h hf h0 hG hξ
      have hlt : η.degree < d := by
        rw [← hd, ← hηξ, map_add, Finsupp.degree_single]
        omega
      obtain ⟨y, hy, rfl⟩ := ih η.degree hlt g hg η hgη rfl
      obtain ⟨x, rfl⟩ := (ofOther C).surjective G
      refine ⟨x, .leading i c x y hc ((ofOther_mem_signedBasis_iff C x).1
        (LusztigAlgebraB.mem_signedBasis_of_mem_globalBasis h hf hG)) hy ?_
          ((exists_sub_dividedPower_mul_eq_iff C i c x y).1
            (LusztigAlgebraB.exists_eq_theta_pow_mul_of_mem_lowerForm C i (c + 1) hL)), rfl⟩
      rintro z rfl
      rw [map_mul, ofOther_theta] at he hg
      have h1 := LusztigAlgebraB.kashiwaraF_mem_X_smul C i he
      rw [LusztigAlgebraB.kashiwaraF_kashiwaraE_theta_mul] at h1
      exact LusztigAlgebraB.notMem_X_smul_of_mem_globalBasis hg h1

section

variable {C} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- For every lattice datum there is exactly one algebra map from `f` to the quantum group with
`θ_i ↦ F_i`. -/
theorem existsUnique_algHom :
    ∃! φ : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R,
      ∀ i, φ (Canon.NegativeHalf.theta i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i := by
  obtain ⟨φ, hφ, -⟩ := StandardForms.CanonicalBasis.existsUnique_negHom R
  exact ⟨φ.comp (ofOther C).toAlgHom, fun i => by simp [hφ], fun ψ hψ =>
    Canon.NegativeHalf.algHom_ext fun i => by simp [hψ, hφ]⟩

variable {R}

/-- **The integral form.** The algebra map from `f` to the quantum group with `θ_i ↦ F_i` is
injective, and it carries the integral form of `f` onto the integral form of the negative part,
which the divided powers of the `F_i` generate. -/
theorem injective_and_image_integralForm
    {φ : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ) R}
    (hφ : ∀ i, φ (Canon.NegativeHalf.theta i) = Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) :
    Function.Injective φ ∧
      φ '' Canon.NegativeHalf.integralForm C.toOther = Uq.lusztigFormNeg ℤ ℚ R := by
  obtain ⟨ψ, hψ, -⟩ := StandardForms.CanonicalBasis.existsUnique_negHom R
  obtain rfl : φ = ψ.comp (ofOther C).toAlgHom :=
    Canon.NegativeHalf.algHom_ext fun i => by simp [hψ, hφ]
  refine ⟨(StandardForms.CanonicalBasis.negHom_injective ψ hψ).comp (ofOther C).injective, ?_⟩
  rw [← StandardForms.CanonicalBasis.image_integralForm ψ hψ]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (ofOther_mem_integralForm_iff C x).2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x, rfl⟩ := (ofOther C).surjective x
    exact ⟨x, (ofOther_mem_integralForm_iff C x).1 hx, rfl⟩

end

end Published2.Links.NegativeHalf
