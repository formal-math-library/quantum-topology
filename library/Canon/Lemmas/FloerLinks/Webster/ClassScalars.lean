import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.QuantumGroup.IntegerExpansion
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Scalars for the two variables of the Euler form

The Euler form takes values in the rational functions of `q` with integral expansion at `q = 0`,
which are series in `q^(-1/D)` after `q` is replaced by `q^(-1)`.  In the variable in which the
form is antilinear the scalars are those whose bar conjugates have such expansions.  The second
contains `ℤ[q, q⁻¹]`.

## Main definitions

* `FloerLinks.Webster.qSubst`: the substitution in Laurent series.
* `FloerLinks.Webster.seriesHom`, `FloerLinks.Webster.barSeriesHom`: the two maps to series.
* `FloerLinks.Webster.barExpansion`: the scalars of the antilinear variable.
-/

noncomputable section

open FoamCat.Webster QuantumGroup QuantumGroup.RestrictedUq

open scoped LaurentPolynomial RatFunc

namespace FloerLinks.Webster

variable (D : ℕ) [NeZero D]

/-- The substitution of the `D`-th power of the variable. -/
def qSubst : LaurentSeries ℤ →+* QSeries :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (D : ℤ))
    (fun _ _ h => mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne D)) h)
    fun _ _ => mul_le_mul_iff_right₀ (Int.natCast_pos.2 (NeZero.pos D))

/-- The coefficient at a multiple of `D`. -/
theorem coeff_qSubst_mul (f : LaurentSeries ℤ) (n : ℤ) :
    QSeries.coeff (qSubst D f) (D * n) = f.coeff n :=
  HahnSeries.embDomain_coeff (a := n)

/-- The coefficient at other degrees. -/
theorem coeff_qSubst_eq_zero (f : LaurentSeries ℤ) {j : ℤ} (h : ¬ (D : ℤ) ∣ j) :
    QSeries.coeff (qSubst D f) j = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => h ⟨n, hn.symm⟩

/-- The image of a monomial. -/
theorem qSubst_single (n a : ℤ) :
    qSubst D (HahnSeries.single n a) = QSeries.single (D * n) a :=
  HahnSeries.embDomain_single

/-- The substitution is injective. -/
theorem qSubst_injective : Function.Injective (qSubst D) :=
  HahnSeries.embDomain_injective

/-- The integral series with the coefficients of an integral expansion. -/
def expansionNum (a : integerExpansion) : LaurentSeries ℤ :=
  ⟨fun t => ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t).num,
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).isPWO_support.mono fun _ ht h =>
      ht (Rat.num_eq_zero.2 h)⟩

/-- Its coefficients are those of the expansion. -/
theorem map_expansionNum (a : integerExpansion) :
    (expansionNum a).map (Int.castRingHom ℚ) = algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a := by
  refine HahnSeries.ext (funext fun t => ?_)
  obtain ⟨z, hz⟩ := a.2 t
  show ((((algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t).num : ℤ) : ℚ) = _
  rw [hz, Rat.num_intCast]

/-- The expansion of a function with integral expansion, as an integral series. -/
def integerSeries : integerExpansion →+* LaurentSeries ℤ :=
  have inj : Function.Injective fun f : LaurentSeries ℤ => f.map (Int.castRingHom ℚ) :=
    fun f g h => HahnSeries.ext (funext fun t => Int.cast_injective (α := ℚ)
      (congrArg (fun x : LaurentSeries ℚ => x.coeff t) h))
  { toFun := expansionNum
    map_one' := inj <| by
      show (expansionNum 1).map (Int.castRingHom ℚ) =
        (1 : LaurentSeries ℤ).map (Int.castRingHom ℚ)
      rw [map_expansionNum, OneMemClass.coe_one, map_one]
      exact (HahnSeries.map_one (Int.castRingHom ℚ).toMonoidWithZeroHom).symm
    map_mul' := fun a b => inj <| by
      show (expansionNum (a * b)).map (Int.castRingHom ℚ) =
        (expansionNum a * expansionNum b).map (Int.castRingHom ℚ)
      rw [map_expansionNum, Subring.coe_mul, map_mul, ← map_expansionNum, ← map_expansionNum]
      exact (HahnSeries.map_mul (Int.castRingHom ℚ : ℤ →ₙ+* ℚ)).symm
    map_zero' := inj <| by
      show (expansionNum 0).map (Int.castRingHom ℚ) =
        (0 : LaurentSeries ℤ).map (Int.castRingHom ℚ)
      rw [map_expansionNum, ZeroMemClass.coe_zero, map_zero]
      exact (HahnSeries.map_zero (Int.castRingHom ℚ).toAddMonoidHom.toZeroHom).symm
    map_add' := fun a b => inj <| by
      show (expansionNum (a + b)).map (Int.castRingHom ℚ) =
        (expansionNum a + expansionNum b).map (Int.castRingHom ℚ)
      rw [map_expansionNum, Subring.coe_add, map_add, ← map_expansionNum, ← map_expansionNum]
      exact (HahnSeries.map_add (Int.castRingHom ℚ).toAddMonoidHom).symm }

/-- The coefficients of the integral series are those of the expansion. -/
theorem cast_coeff_integerSeries (a : integerExpansion) (t : ℤ) :
    ((integerSeries a).coeff t : ℚ) = (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t :=
  congrArg (fun x : LaurentSeries ℚ => x.coeff t) (map_expansionNum a)

/-- The expansion is injective. -/
theorem integerSeries_injective : Function.Injective integerSeries := fun a b h =>
  Subtype.ext ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
    (HahnSeries.ext (funext fun t => by
      rw [← cast_coeff_integerSeries, ← cast_coeff_integerSeries, h])))

/-- The map to series of the variable in which the form is linear. -/
def seriesHom : integerExpansion →+* QSeries :=
  (qSubst D).comp integerSeries

/-- It is injective. -/
theorem seriesHom_injective : Function.Injective (seriesHom D) :=
  (qSubst_injective D).comp integerSeries_injective

/-- It takes the variable to `q^(-D/D)`. -/
theorem seriesHom_X : seriesHom D ⟨_, X_mem_integerExpansion⟩ = QSeries.single D 1 := by
  have h : integerSeries ⟨_, X_mem_integerExpansion⟩ = HahnSeries.single 1 1 :=
    HahnSeries.ext (funext fun t => Int.cast_injective (α := ℚ) (by
      rw [cast_coeff_integerSeries, RatFunc.coe_X, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp))
  rw [seriesHom, RingHom.comp_apply, h, qSubst_single, mul_one]

/-- The scalars of the variable in which the form is antilinear. -/
def barExpansion : Subring (RatFunc ℚ) :=
  integerExpansion.comap ratFuncBar

/-- The map to series of that variable. -/
def barSeriesHom : barExpansion →+* QSeries :=
  (seriesHom D).comp
    ((ratFuncBar.domRestrict barExpansion).codRestrict integerExpansion fun a => a.2)

/-- The Laurent polynomials are among these scalars. -/
theorem mem_barExpansion_of_mem_laurentSubalgebra {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℤ ℚ) : a ∈ barExpansion :=
  mem_integerExpansion_of_mem_laurentSubalgebra (ratFuncBar_mem_laurentSubalgebra_int ha)

/-- The inclusion of the Laurent polynomials. -/
def laurentToBar : laurentSubalgebra ℤ ℚ →+* barExpansion :=
  Subring.inclusion (S := (laurentSubalgebra ℤ ℚ).toSubring)
    (fun _ ha => mem_barExpansion_of_mem_laurentSubalgebra ha)

/-- On Laurent polynomials the second map is the specialisation at `q = T^D`. -/
theorem barSeriesHom_laurentToBar {q : QSeriesˣ}
    (hq : (q : QSeries) = algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T D))
    (a : laurentSubalgebra ℤ ℚ) :
    barSeriesHom D (laurentToBar a) = specializationHom QSeries q a := by
  have hX : (q : QSeries) = QSeries.single (-(D : ℤ)) 1 := by
    have hT : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ D = LaurentPolynomial.T D := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [hq, ← hT, map_pow]
    show (QSeries.ofPolynomial (LaurentPolynomial.T 1)) ^ D = _
    rw [QSeries.ofPolynomial, LaurentPolynomial.eval₂_T, zpow_one]
    show (HahnSeries.single (-1 : ℤ) (1 : ℤ)) ^ D = HahnSeries.single (-(D : ℤ)) 1
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
  let u : (laurentSubalgebra ℤ ℚ)ˣ := parameterUnit
  have hu : barSeriesHom D (laurentToBar u) = QSeries.single (-(D : ℤ)) 1 := by
    let b : integerExpansion := ⟨ratFuncBar ((laurentToBar (u : laurentSubalgebra ℤ ℚ)) :
      RatFunc ℚ), (laurentToBar (u : laurentSubalgebra ℤ ℚ)).2⟩
    have h := congrArg (seriesHom D) (Subtype.ext (a1 := b * ⟨_, X_mem_integerExpansion⟩)
      (a2 := (1 : integerExpansion)) (by
        show ratFuncBar (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1
        rw [ratFuncBar_X, inv_mul_cancel₀ RatFunc.X_ne_zero]))
    rw [map_mul, map_one, seriesHom_X, show seriesHom D b = barSeriesHom D (laurentToBar u) from rfl] at h
    calc barSeriesHom D (laurentToBar u)
        = barSeriesHom D (laurentToBar u) * (QSeries.single D 1 * QSeries.single (-(D : ℤ)) 1) := by
          have h1 : (QSeries.single D 1 * QSeries.single (-(D : ℤ)) 1 : QSeries) = 1 :=
            (HahnSeries.single_mul_single (Γ := ℤ) (R := ℤ)).trans (by
              rw [add_neg_cancel, one_mul, HahnSeries.single_zero_one]
              rfl)
          rw [h1, mul_one]
      _ = QSeries.single (-(D : ℤ)) 1 := by rw [← mul_assoc, h, one_mul]
  obtain ⟨a, ha⟩ := a
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    have h1 : specializationHom QSeries q (u : laurentSubalgebra ℤ ℚ) = q :=
      congrArg Units.val (map_parameterUnit QSeries q)
    rcases hx with rfl | rfl
    · exact hu.trans (hX.symm.trans h1.symm)
    · show barSeriesHom D (laurentToBar ↑u⁻¹) = specializationHom QSeries q ↑u⁻¹
      refine (Units.mul_left_inj (Units.map (specializationHom QSeries q).toMonoidHom u)).1 ?_
      show _ * specializationHom QSeries q u = _ * specializationHom QSeries q u
      rw [← map_mul, Units.inv_mul, map_one, h1, hX, ← hu, ← map_mul, ← map_mul, Units.inv_mul,
        map_one, map_one]
  | algebraMap m =>
    show barSeriesHom D (laurentToBar (algebraMap ℤ (laurentSubalgebra ℤ ℚ) m)) =
      specializationHom QSeries q (algebraMap ℤ (laurentSubalgebra ℤ ℚ) m)
    simp only [eq_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    show barSeriesHom D (laurentToBar (⟨x, hx⟩ + ⟨y, hy⟩)) =
      specializationHom QSeries q (⟨x, hx⟩ + ⟨y, hy⟩)
    simp only [map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    show barSeriesHom D (laurentToBar (⟨x, hx⟩ * ⟨y, hy⟩)) =
      specializationHom QSeries q (⟨x, hx⟩ * ⟨y, hy⟩)
    simp only [map_mul, ihx, ihy]

end FloerLinks.Webster
