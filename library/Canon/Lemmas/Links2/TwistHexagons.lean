import Canon.Lemmas.DrinfeldCategory.TwistPackage
import Canon.Lemmas.Lie.HexagonRelations
import Canon.Lemmas.Quantization.TwistAxioms

/-!
# Series over the tensor powers of an enveloping algebra

Lemmas on formal series over the tensor powers of `U(g)` for the tests of
`Canon.Published2.EnvelopingTwist`.

* `Published2.EnvelopingTwist.forall_commute_comul_iff`: the invariant series are those that commute
  with the iterated coproducts.
* `Published2.EnvelopingTwist.hexagons_iff`: the hexagon relations of the associator of a twist are
  the coproduct rules of the R-matrix.
-/

noncomputable section

namespace Published2.EnvelopingTwist

open scoped TensorProduct
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Series in `ℏ` over the `n`-th tensor power of `U(g)`. -/
private abbrev Series (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g] (n : ℕ) :=
  PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The coproduct of an element of the Lie algebra is its diagonal copy. -/
theorem map_comul_C (x : g) :
    PowerSeries.map (comul k g).toRingHom (PowerSeries.C (ι k x)) =
      PowerSeries.C (diag k g 2 x) := by
  rw [PowerSeries.map_C]
  congr 1
  change lift k _ (ι k x) = _
  rw [lift_ι_apply]
  rfl

/-- The two lowest coefficients of a product and of an inverse. -/
theorem coeff_zero_mul {A : Type*} [Ring A] (P Q : PowerSeries A) :
    PowerSeries.coeff 0 (P * Q) = PowerSeries.coeff 0 P * PowerSeries.coeff 0 Q := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

theorem coeff_one_mul {A : Type*} [Ring A] (P Q : PowerSeries A) :
    PowerSeries.coeff 1 (P * Q) =
      PowerSeries.coeff 1 P * PowerSeries.coeff 0 Q +
        PowerSeries.coeff 0 P * PowerSeries.coeff 1 Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons]
  simp [add_comm]

theorem coeff_inv {A : Type*} [Ring A] {J : (PowerSeries A)ˣ}
    (hJ : PowerSeries.coeff 0 (J : PowerSeries A) = 1) :
    PowerSeries.coeff 0 ((J⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) = 1 ∧
      PowerSeries.coeff 1 ((J⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) =
        -PowerSeries.coeff 1 (J : PowerSeries A) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hJ ⊢
  exact ⟨PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one J hJ,
    PowerSeries.coeff_one_inv_of_constantCoeff_eq_one J hJ⟩

/-- The coproduct of `U(g)` is cocommutative. -/
theorem map_swap_map_comul (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (PowerSeries.map (comul k g).toRingHom a) = PowerSeries.map (comul k g).toRingHom a := by
  have h : (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).comp (comul k g) = comul k g := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change legs k g _ (lift k _ (ι k x)) = lift k _ (ι k x)
    rw [lift_ι_apply, legs_swap_two]
    exact pull_diag k g _ (by decide) x
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact AlgHom.congr_fun h _

/-- In a monoid, the conjugates of `c` by the invertible elements `a` and `b` agree exactly when
`c` commutes with `b a⁻¹`. -/
theorem conj_eq_conj_iff {M : Type*} [Monoid M] {a a' b b' c : M} (ha : a * a' = 1)
    (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1) :
    a' * c * a = b' * c * b ↔ Commute c (b * a') := by
  constructor
  · intro h
    calc c * (b * a') = b * (b' * c * b) * a' := by
          simp only [← mul_assoc]
          rw [hb, one_mul]
      _ = b * a' * c := by
          rw [← h]
          simp only [mul_assoc]
          rw [ha, mul_one]
  · intro h
    calc a' * c * a = b' * (b * a' * c) * a := by
          simp only [← mul_assoc]
          rw [hb', one_mul]
      _ = b' * c * b := by
          rw [← h.eq]
          simp only [mul_assoc]
          rw [ha', mul_one]

/-- The two iterated coproducts agree. -/
theorem map_comulAt_map_comul (a : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (comulAt k g 1).toRingHom (PowerSeries.map (comul k g).toRingHom a) =
      PowerSeries.map (comulAt k g 0).toRingHom (PowerSeries.map (comul k g).toRingHom a) := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_map]
  exact comulAt_one_comul _

/-- A series over the third tensor power is invariant exactly when it commutes with the iterated
coproducts. -/
theorem forall_commute_comul_iff (Φ : Series k g 3) :
    (∀ a, Commute (PowerSeries.map (comulAt k g 0).toRingHom
        (PowerSeries.map (comul k g).toRingHom a)) Φ) ↔
      ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3 := by
  constructor
  · intro h n
    rw [invariants, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    have hx := h (PowerSeries.C (ι k x))
    rw [map_comul_C, PowerSeries.map_C] at hx
    have hd : (comulAt k g 0).toRingHom (diag k g 2 x) = diag k g 3 x := by
      change comulAt k g 0 _ = _
      rw [comulAt_zero_two]
      exact pull_diag k g _ (by decide) x
    rw [hd] at hx
    exact (PowerSeries.commute_C_iff_forall_coeff.mp hx n).eq
  · intro h a
    refine PowerSeries.commute_of_forall_commute_coeff fun i j => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact (commute_comulAt_comul_of_mem_invariants (h j) _).symm

/-- The first hexagon relation, for elements of a monoid in place of the cabled copies of the
twist `a`, its inverse `b`, the two R-matrices `r` and `ρ`, the associator `q` and its inverse
`q'`. -/
private theorem hexagon_fst_iff {M : Type*} [Monoid M]
    (a b r ρ : (Fin 3 → Option (Fin 2)) → M) (q q' : (Fin 3 → Option (Fin 3)) → M)
    (hab : ∀ e, a e * b e = 1) (hba : ∀ e, b e * a e = 1)
    (hq312 : q ![some 1, some 2, some 0] =
      b ![some 1, some 1, some 0] * b ![some 0, some 1, none] * a ![some 1, none, some 0] *
        a ![some 0, some 1, some 0])
    (hq132 : q' ![some 0, some 2, some 1] =
      b ![some 0, some 1, some 0] * b ![some 0, none, some 1] * a ![none, some 1, some 0] *
        a ![some 0, some 1, some 1])
    (hq : q ![some 0, some 1, some 2] =
      b ![some 0, some 1, some 1] * b ![none, some 0, some 1] * a ![some 0, some 1, none] *
        a ![some 0, some 0, some 1])
    (hρ : ρ ![some 0, some 0, some 1] =
      b ![some 1, some 1, some 0] * r ![some 0, some 0, some 1] * a ![some 0, some 0, some 1])
    (hρ13 : ρ ![some 0, none, some 1] =
      b ![some 1, none, some 0] * r ![some 0, none, some 1] * a ![some 0, none, some 1])
    (hρ23 : ρ ![none, some 0, some 1] =
      b ![none, some 1, some 0] * r ![none, some 0, some 1] * a ![none, some 0, some 1])
    (c1 : Commute (ρ ![some 0, none, some 1]) (b ![some 0, some 1, some 0]))
    (c2 : Commute (ρ ![none, some 0, some 1]) (b ![some 0, some 1, some 1])) :
    ρ ![some 0, some 0, some 1] =
        q ![some 1, some 2, some 0] * ρ ![some 0, none, some 1] * q' ![some 0, some 2, some 1] *
          ρ ![none, some 0, some 1] * q ![some 0, some 1, some 2] ↔
      a ![some 0, some 1, none] * r ![some 0, some 0, some 1] * b ![some 0, some 1, none] =
        r ![some 0, none, some 1] * r ![none, some 0, some 1] := by
  have hab' : ∀ e z, a e * (b e * z) = z := fun e z => by rw [← mul_assoc, hab, one_mul]
  have hba' : ∀ e z, b e * (a e * z) = z := fun e z => by rw [← mul_assoc, hba, one_mul]
  have hR : q ![some 1, some 2, some 0] * ρ ![some 0, none, some 1] *
        q' ![some 0, some 2, some 1] * ρ ![none, some 0, some 1] * q ![some 0, some 1, some 2] =
      b ![some 1, some 1, some 0] * (b ![some 0, some 1, none] * (r ![some 0, none, some 1] *
        (r ![none, some 0, some 1] * (a ![some 0, some 1, none] *
          a ![some 0, some 0, some 1])))) := by
    rw [hq312, hq132, hq]
    simp only [mul_assoc]
    rw [c1.left_comm, hab', c2.left_comm, hab', hρ13, hρ23]
    simp only [mul_assoc]
    rw [hab', hab', hab', hab']
  rw [hR, hρ]
  constructor
  · intro h
    have := congrArg (fun z => a ![some 0, some 1, none] * (a ![some 1, some 1, some 0] * z *
      b ![some 0, some 0, some 1]) * b ![some 0, some 1, none]) h
    simpa only [mul_assoc, hab', hab, mul_one] using this
  · intro h
    have h' : ∀ z, r ![some 0, none, some 1] * (r ![none, some 0, some 1] * z) =
        a ![some 0, some 1, none] * (r ![some 0, some 0, some 1] *
          (b ![some 0, some 1, none] * z)) := fun z => by
      have := congrArg (· * z) h.symm
      simpa only [mul_assoc] using this
    rw [h', hba', hba', mul_assoc]

/-- The second hexagon relation, in the notation of the first one. -/
private theorem hexagon_snd_iff {M : Type*} [Monoid M]
    (a b r ρ : (Fin 3 → Option (Fin 2)) → M) (q q' : (Fin 3 → Option (Fin 3)) → M)
    (hab : ∀ e, a e * b e = 1) (hba : ∀ e, b e * a e = 1)
    (hq231 : q' ![some 2, some 0, some 1] =
      b ![some 1, some 0, some 0] * b ![none, some 0, some 1] * a ![some 1, none, some 0] *
        a ![some 1, some 0, some 1])
    (hq213 : q ![some 1, some 0, some 2] =
      b ![some 1, some 0, some 1] * b ![some 0, none, some 1] * a ![some 1, some 0, none] *
        a ![some 0, some 0, some 1])
    (hq : q' ![some 0, some 1, some 2] =
      b ![some 0, some 0, some 1] * b ![some 0, some 1, none] * a ![none, some 0, some 1] *
        a ![some 0, some 1, some 1])
    (hρ : ρ ![some 0, some 1, some 1] =
      b ![some 1, some 0, some 0] * r ![some 0, some 1, some 1] * a ![some 0, some 1, some 1])
    (hρ13 : ρ ![some 0, none, some 1] =
      b ![some 1, none, some 0] * r ![some 0, none, some 1] * a ![some 0, none, some 1])
    (hρ12 : ρ ![some 0, some 1, none] =
      b ![some 1, some 0, none] * r ![some 0, some 1, none] * a ![some 0, some 1, none])
    (c1 : Commute (ρ ![some 0, none, some 1]) (b ![some 1, some 0, some 1]))
    (c2 : Commute (ρ ![some 0, some 1, none]) (b ![some 0, some 0, some 1])) :
    ρ ![some 0, some 1, some 1] =
        q' ![some 2, some 0, some 1] * ρ ![some 0, none, some 1] * q ![some 1, some 0, some 2] *
          ρ ![some 0, some 1, none] * q' ![some 0, some 1, some 2] ↔
      a ![none, some 0, some 1] * r ![some 0, some 1, some 1] * b ![none, some 0, some 1] =
        r ![some 0, none, some 1] * r ![some 0, some 1, none] := by
  have hab' : ∀ e z, a e * (b e * z) = z := fun e z => by rw [← mul_assoc, hab, one_mul]
  have hba' : ∀ e z, b e * (a e * z) = z := fun e z => by rw [← mul_assoc, hba, one_mul]
  have hR : q' ![some 2, some 0, some 1] * ρ ![some 0, none, some 1] *
        q ![some 1, some 0, some 2] * ρ ![some 0, some 1, none] * q' ![some 0, some 1, some 2] =
      b ![some 1, some 0, some 0] * (b ![none, some 0, some 1] * (r ![some 0, none, some 1] *
        (r ![some 0, some 1, none] * (a ![none, some 0, some 1] *
          a ![some 0, some 1, some 1])))) := by
    rw [hq231, hq213, hq]
    simp only [mul_assoc]
    rw [c1.left_comm, hab', c2.left_comm, hab', hρ13, hρ12]
    simp only [mul_assoc]
    rw [hab', hab', hab', hab']
  rw [hR, hρ]
  constructor
  · intro h
    have := congrArg (fun z => a ![none, some 0, some 1] * (a ![some 1, some 0, some 0] * z *
      b ![some 0, some 1, some 1]) * b ![none, some 0, some 1]) h
    simpa only [mul_assoc, hab', hab, mul_one] using this
  · intro h
    have h' : ∀ z, r ![some 0, none, some 1] * (r ![some 0, some 1, none] * z) =
        a ![none, some 0, some 1] * (r ![some 0, some 1, some 1] *
          (b ![none, some 0, some 1] * z)) := fun z => by
      have := congrArg (· * z) h.symm
      simpa only [mul_assoc] using this
    rw [h', hba', hba', mul_assoc]

/-- The image of the inverse of the associator of a twist under a cabling map. -/
private theorem map_pull_inv_twistAssociator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ → Option (Fin 3)) (F : (Series k g 2)ˣ) (Φ : (Series k g 3)ˣ)
    (hΦ : Φ.val = twistAssociator k g F)
    {e₁ e₂ e₃ e₄ : κ → Option (Fin 2)}
    (h₁ : (fun c => (e c).bind (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = e₁)
    (h₂ : (fun c => (e c).bind (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₂)
    (h₃ : (fun c => (e c).bind (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = e₃)
    (h₄ : (fun c => (e c).bind (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₄) :
    PowerSeries.map (pull k g e).toRingHom Φ⁻¹.val =
      PowerSeries.map (pull k g e₄).toRingHom F⁻¹.val *
        PowerSeries.map (pull k g e₃).toRingHom F⁻¹.val *
        PowerSeries.map (pull k g e₂).toRingHom F.val *
        PowerSeries.map (pull k g e₁).toRingHom F.val := by
  refine left_inv_eq_right_inv (PowerSeries.map_inv_mul_map _ Φ) ?_
  rw [hΦ, map_pull_twistAssociator k g e F h₁ h₂ h₃ h₄]
  simp only [mul_assoc]
  rw [PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv_mul,
    PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map]

/-- The two hexagon relations of a twisted associator and R-matrix are the two coproduct rules of
the R-matrix. -/
theorem hexagons_iff (F R R' : (Series k g 2)ˣ) (Φ : (Series k g 3)ˣ)
    (hΦ : Φ.val = twistAssociator k g F) (hR : R'.val = twistBraiding k g F R)
    (hinv : ∀ n, PowerSeries.coeff n R'.val ∈ invariants k g 2) :
    (PowerSeries.map (comulAt k g 0).toRingHom R'.val =
        PowerSeries.map (legs k g (finRotate 3).symm.toEmbedding).toRingHom Φ.val *
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R'.val *
          PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
            Φ⁻¹.val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R'.val * Φ.val ↔
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom F.val *
          PowerSeries.map (comulAt k g 0).toRingHom R.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom F⁻¹.val =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R.val) ∧
    (PowerSeries.map (comulAt k g 1).toRingHom R'.val =
        PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom Φ⁻¹.val *
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R'.val *
          PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
            Φ.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R'.val *
          Φ⁻¹.val ↔
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom F.val *
          PowerSeries.map (comulAt k g 1).toRingHom R.val *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom F⁻¹.val =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R.val *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R.val) := by
  have hid : (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some := by decide
  have hinv' : ∀ n, PowerSeries.coeff n R'.val ∈ invariantsOn k g (Fin 2) := hinv
  constructor
  · have h := hexagon_fst_iff
      (fun e => PowerSeries.map (pull k g e).toRingHom F.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom F⁻¹.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom R.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom R'.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom Φ.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom Φ⁻¹.val)
      (fun e => PowerSeries.map_mul_map_inv _ F) (fun e => PowerSeries.map_inv_mul_map _ F)
      (by rw [hΦ]; exact
        map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
      (map_pull_inv_twistAssociator _ F Φ hΦ (by decide) (by decide) (by decide) (by decide))
      (by rw [hΦ]; exact
        map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hinv').symm
      (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv').symm
    beta_reduce at h
    rw [hid, map_pull_some] at h
    rw [legs_finRotate_symm, legs_swap_one_two, legs_succAboveEmb_one_two, legs_succEmb_two,
      legs_castSuccEmb_two, comulAt_zero_two, ← pull_fin, ← pull_fin]
    exact h
  · have h := hexagon_snd_iff
      (fun e => PowerSeries.map (pull k g e).toRingHom F.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom F⁻¹.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom R.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom R'.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom Φ.val)
      (fun e => PowerSeries.map (pull k g e).toRingHom Φ⁻¹.val)
      (fun e => PowerSeries.map_mul_map_inv _ F) (fun e => PowerSeries.map_inv_mul_map _ F)
      (map_pull_inv_twistAssociator _ F Φ hΦ (by decide) (by decide) (by decide) (by decide))
      (by rw [hΦ]; exact
        map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
      (map_pull_inv_twistAssociator _ F Φ hΦ (by decide) (by decide) (by decide) (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (by rw [hR]; exact map_pull_twistBraiding k g _ F R (by decide))
      (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv').symm
      (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hinv').symm
    beta_reduce at h
    rw [hid, map_pull_some] at h
    rw [legs_finRotate, legs_swap_zero_one, legs_succAboveEmb_one_two, legs_succEmb_two,
      legs_castSuccEmb_two, comulAt_one_two, ← pull_fin, ← pull_fin]
    exact h

/-- The counit applied in either factor kills a two-tensor of `g`. -/
theorem counitAt_legPair (i : Fin 2) (t : g ⊗[k] g) :
    counitAt k g i (legPair k g 2 0 1 t) = 0 := by
  have h : ∀ x : g, counitAt k g i (legι k g 2 i x) = 0 := fun x => by
    rw [counitAt, tensorPowerMap_apply_legι, Finset.filter_false_of_mem, Finset.sum_empty]
    intro j _ hj
    exact Fin.succAbove_ne i j (Option.some.inj hj)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y =>
    rw [legPair_tmul, map_mul]
    fin_cases i
    · exact mul_eq_zero_of_left (h x) _
    · exact mul_eq_zero_of_right _ (h y)
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- The places of two commuting elements of `g` commute in every tensor power. -/
theorem commute_legι {a b : g} (hab : ⁅a, b⁆ = 0) (n : ℕ) (i j : Fin n) :
    Commute (legι k g n i a) (legι k g n j b) := by
  rcases eq_or_ne i j with rfl | h
  · have := legι_lie k g n i a b
    rw [hab, map_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · exact legι_commute k g n h a b

theorem commute_legPair {a b : g} (hab : ⁅a, b⁆ = 0) (n : ℕ) (i j i' j' : Fin n) :
    Commute (legPair k g n i j (a ⊗ₜ b)) (legPair k g n i' j' (a ⊗ₜ b)) := by
  have haa := commute_legι (k := k) (lie_self a) n
  have hbb := commute_legι (k := k) (lie_self b) n
  have hab' := commute_legι (k := k) hab n
  rw [legPair_tmul, legPair_tmul]
  exact ((haa i i').mul_right (hab' i j')).mul_left ((hab' i' j).symm.mul_right (hbb j j'))

/-- In a tensor power of `U(g)` over a nontrivial ring, `1` is not `0`. -/
theorem one_ne_zero_tensorPower [Nontrivial k] (n : ℕ) :
    (1 : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) ≠ 0 := fun h => by
  have := congrArg (tensorChar n (fun _ => (0 : g →ₗ[k] k)) fun _ _ _ => rfl) h
  rw [map_one, map_zero] at this
  exact one_ne_zero this

/-- The value of a homomorphism of `ℤ/4`-algebras at `1 + 2 a`. -/
private theorem map_one_add_two_smul {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod 4) A]
    [Algebra (ZMod 4) B] (f : A →ₐ[ZMod 4] B) (a : A) :
    f (1 + (2 : ZMod 4) • a) = 1 + (2 : ZMod 4) • f a := by
  rw [map_add, map_smul, map_one]

/-- In a `ℤ/4`-algebra `(1 + 2 a) (1 + 2 b) = 1 + 2 (a + b)`. -/
private theorem one_add_two_smul_mul {A : Type*} [Ring A] [Algebra (ZMod 4) A] (a b : A) :
    (1 + (2 : ZMod 4) • a) * (1 + (2 : ZMod 4) • b) = 1 + (2 : ZMod 4) • (a + b) := by
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    (by decide : (2 : ZMod 4) * 2 = 0), zero_smul, add_zero, smul_add, add_assoc]

/-- Over `ℤ/4` the constant series `1 + 2 x ⊗ x` is invertible, for the basis vector `x` of a Lie
algebra of rank one. -/
theorem isUnit_constant : IsUnit (PowerSeries.C (1 + (2 : ZMod 4) •
    (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) := by
  refine (IsNilpotent.isUnit_one_add ⟨2, ?_⟩).map PowerSeries.C
  rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, (by decide : (2 : ZMod 4) * 2 = 0),
    zero_smul]

/-- The counit takes the constant series `1 + 2 x ⊗ x` to `1`. -/
theorem map_counitAt_constant (i : Fin 2) :
    PowerSeries.map (counitAt (ZMod 4) (ZMod 4) i).toRingHom (PowerSeries.C (1 + (2 : ZMod 4) •
      (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) = 1 := by
  have h := counitAt_legPair (k := ZMod 4) (g := ZMod 4) i (1 ⊗ₜ 1)
  rw [legPair_tmul] at h
  rw [PowerSeries.map_C]
  change PowerSeries.C (counitAt (ZMod 4) (ZMod 4) i _) = _
  rw [map_one_add_two_smul, h, smul_zero, add_zero, map_one]

/-- The coproduct of the constant series `R = 1 + 2 x ⊗ x` in its first factor is `R₁₃ R₂₃`. -/
theorem map_comulAt_zero_constant :
    PowerSeries.map (comulAt (ZMod 4) (ZMod 4) 0).toRingHom (PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) =
      PowerSeries.map (legs (ZMod 4) (ZMod 4) (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.C (1 + (2 : ZMod 4) •
            (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) *
        PowerSeries.map (legs (ZMod 4) (ZMod 4) (Fin.succEmb 2)).toRingHom
          (PowerSeries.C (1 + (2 : ZMod 4) •
            (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) := by
  have h := comulAt_zero_apply_legPair (k := ZMod 4) (g := ZMod 4) (1 ⊗ₜ 1)
  simp only [legPair_tmul] at h
  rw [PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, ← map_mul]
  congr 1
  change comulAt (ZMod 4) (ZMod 4) 0 _ = legs _ _ _ _ * legs _ _ _ _
  simp only [map_one_add_two_smul, one_add_two_smul_mul, map_mul, legs_apply_legι] at h ⊢
  rw [h]
  rfl

/-- The coproduct of the constant series `R = 1 + 2 x ⊗ x` in its second factor is `R₁₃ R₁₂`. -/
theorem map_comulAt_one_constant :
    PowerSeries.map (comulAt (ZMod 4) (ZMod 4) 1).toRingHom (PowerSeries.C (1 + (2 : ZMod 4) •
        (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) =
      PowerSeries.map (legs (ZMod 4) (ZMod 4) (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.C (1 + (2 : ZMod 4) •
            (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) *
        PowerSeries.map (legs (ZMod 4) (ZMod 4) Fin.castSuccEmb).toRingHom
          (PowerSeries.C (1 + (2 : ZMod 4) •
            (legι (ZMod 4) (ZMod 4) 2 0 1 * legι (ZMod 4) (ZMod 4) 2 1 1))) := by
  have h := comulAt_one_apply_legPair (k := ZMod 4) (g := ZMod 4) (1 ⊗ₜ 1)
  simp only [legPair_tmul] at h
  rw [PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, ← map_mul]
  congr 1
  change comulAt (ZMod 4) (ZMod 4) 1 _ = legs _ _ _ _ * legs _ _ _ _
  simp only [map_one_add_two_smul, one_add_two_smul_mul, map_mul, legs_apply_legι] at h ⊢
  rw [h]
  exact congrArg (fun z => 1 + (2 : ZMod 4) • z) (add_comm _ _)

end Published2.EnvelopingTwist

end
