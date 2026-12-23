/-
The series that the q-character gives for the eigenvalues of transfer matrices, over any ring.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.QuantumGroup.QuantumAffineTransferMatrix
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ratios of Baxter series along a q-character

With `Y_{i,a}` replaced by a scalar times `g_i(z a q_i⁻¹) / g_i(z a q_i)`, `g_i = Q_i f_i`, a
q-character becomes a power series in `z`, as every `g_i` starts with `1`.  This makes sense over
any ring with the coefficients of the `Q_i` as its arguments, and commutes with ring maps, so it
can be specialised; over a field it is the expansion of the quotient of Laurent series.

## Main declarations

* `GarsideBaxter.Transfer.eigenSeries`: the series, over a ring.
* `GarsideBaxter.Transfer.spectrumSeries`: the quotient of Laurent series, over a field.
* `GarsideBaxter.Transfer.map_eigenSeries`, `ofPowerSeries_eigenSeries`: the two links.
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

section Generic

variable {S S' : Type*} [CommRing S] [CommRing S'] {X : Type*}

/-- A power series with constant term `1`, as a unit. -/
noncomputable def oneUnit (p : PowerSeries S) (hp : constantCoeff p = 1) : (PowerSeries S)ˣ where
  val := p
  inv := invOfUnit p 1
  val_inv := mul_invOfUnit p 1 (by simpa using hp)
  inv_val := by rw [mul_comm]; exact mul_invOfUnit p 1 (by simpa using hp)

/-- The constant term survives rescaling. -/
theorem constantCoeff_rescale (a : S) (p : PowerSeries S) :
    constantCoeff (rescale a p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- The series `κ G(a z) / G(b z)` as a unit. -/
noncomputable def ratioUnit (κ : Sˣ) (a b : S) (G : PowerSeries S) (hG : constantCoeff G = 1) :
    (PowerSeries S)ˣ :=
  Units.map (PowerSeries.C : S →+* PowerSeries S).toMonoidHom κ *
      oneUnit (rescale a G) ((constantCoeff_rescale a G).trans hG) /
    oneUnit (rescale b G) ((constantCoeff_rescale b G).trans hG)

/-- The sum over the monomials of `χ` of the products of powers of the units `r`. -/
noncomputable def ratioSum (χ : (X →₀ ℤ) →₀ ℤ) (r : X → (PowerSeries S)ˣ) : PowerSeries S :=
  χ.sum fun mon c =>
    (c : PowerSeries S) * ((mon.prod fun x e => r x ^ e : (PowerSeries S)ˣ) : PowerSeries S)

/-- Ring maps act on the units `r`. -/
theorem map_ratioSum (g : S →+* S') (χ : (X →₀ ℤ) →₀ ℤ) (r : X → (PowerSeries S)ˣ) :
    PowerSeries.map g (ratioSum χ r) =
      ratioSum χ fun x => Units.map (PowerSeries.map g).toMonoidHom (r x) := by
  rw [ratioSum, ratioSum, map_finsuppSum]
  refine Finsupp.sum_congr fun mon _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  have h : (Units.map (PowerSeries.map g).toMonoidHom (mon.prod fun x e => r x ^ e) :
      PowerSeries S') =
      PowerSeries.map g (mon.prod fun x e => r x ^ e : (PowerSeries S)ˣ) := rfl
  rw [← h, map_finsuppProd]
  simp only [map_zpow]

/-- Ring maps act on the data of a ratio. -/
theorem map_ratioUnit (g : S →+* S') (κ : Sˣ) (a b : S) (G : PowerSeries S)
    (hG : constantCoeff G = 1) (hG' : constantCoeff (PowerSeries.map g G) = 1) :
    Units.map (PowerSeries.map g).toMonoidHom (ratioUnit κ a b G hG) =
      ratioUnit (Units.map g.toMonoidHom κ) (g a) (g b) (PowerSeries.map g G) hG' := by
  rw [ratioUnit, ratioUnit, map_div, map_mul]
  refine congrArg₂ (· / ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact Units.ext (map_C g (κ : S))
  · exact Units.ext (rescale_map g a G).symm
  · exact Units.ext (rescale_map g b G).symm

end Generic

section Field

variable {F : Type*} [Field F] {X : Type*}

/-- Over a field the sum is a sum of products of powers of Laurent series. -/
theorem ofPowerSeries_ratioSum (χ : (X →₀ ℤ) →₀ ℤ) (r : X → (PowerSeries F)ˣ) :
    HahnSeries.ofPowerSeries ℤ F (ratioSum χ r) = χ.sum fun mon c => (c : LaurentSeries F) *
      mon.prod fun x e => HahnSeries.ofPowerSeries ℤ F (r x : PowerSeries F) ^ e := by
  rw [ratioSum, map_finsuppSum]
  refine Finsupp.sum_congr fun mon _ => ?_
  rw [map_mul, map_intCast]
  congr 1
  have h : (Units.map (HahnSeries.ofPowerSeries ℤ F).toMonoidHom (mon.prod fun x e => r x ^ e) :
      LaurentSeries F) = HahnSeries.ofPowerSeries ℤ F
        (mon.prod fun x e => r x ^ e : (PowerSeries F)ˣ) := rfl
  rw [← h, map_finsuppProd]
  simp [Finsupp.prod, Units.coe_prod]

/-- Over a field a ratio is a quotient of Laurent series. -/
theorem ofPowerSeries_ratioUnit (κ : Fˣ) (a b : F) (G : PowerSeries F)
    (hG : constantCoeff G = 1) :
    HahnSeries.ofPowerSeries ℤ F (ratioUnit κ a b G hG : PowerSeries F) =
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.C (κ : F)) *
          HahnSeries.ofPowerSeries ℤ F (rescale a G) /
        HahnSeries.ofPowerSeries ℤ F (rescale b G) := by
  set f := (HahnSeries.ofPowerSeries ℤ F).toMonoidHom
  change ((Units.map f (ratioUnit κ a b G hG) : (LaurentSeries F)ˣ) : LaurentSeries F) = _
  rw [ratioUnit, map_div, map_mul, Units.val_div_eq_div_val, Units.val_mul]
  rfl

end Field

variable {I : Type}

section Polynomials

variable {S S' : Type*} [CommRing S] [CommRing S'] (ht : I → ℕ)

/-- The polynomial `1 + ∑_k c_{i,k} z^{k+1}` of degree at most `ht_i`. -/
noncomputable def polyOf (c : (Σ i, Fin (ht i)) → S) (i : I) : Polynomial S :=
  1 + ∑ k : Fin (ht i), Polynomial.monomial ((k : ℕ) + 1) (c ⟨i, k⟩)

/-- The constant term is `1`. -/
theorem coeff_zero_polyOf (c : (Σ i, Fin (ht i)) → S) (i : I) : (polyOf ht c i).coeff 0 = 1 := by
  simp [polyOf, Polynomial.coeff_monomial]

/-- The degree is at most `ht_i`. -/
theorem natDegree_polyOf_le (c : (Σ i, Fin (ht i)) → S) (i : I) :
    (polyOf ht c i).natDegree ≤ ht i :=
  (Polynomial.natDegree_add_le _ _).trans <| max_le (by simp) <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_monomial_le _).trans k.2

/-- Ring maps act on the coefficients. -/
theorem map_polyOf (g : S →+* S') (c : (Σ i, Fin (ht i)) → S) (i : I) :
    (polyOf ht c i).map g = polyOf ht (g ∘ c) i := by
  simp [polyOf, Polynomial.map_sum]

variable {ht} in
/-- A polynomial of degree at most `ht_i` with constant term `1` is given by its coefficients. -/
theorem polyOf_coeff {Q : I → Polynomial S} (h0 : ∀ i, (Q i).coeff 0 = 1)
    (hle : ∀ i, (Q i).natDegree ≤ ht i) (i : I) :
    polyOf ht (fun x => (Q x.1).coeff ((x.2 : ℕ) + 1)) i = Q i := by
  conv_rhs => rw [(Q i).as_sum_range' (ht i + 1) (Nat.lt_succ_of_le (hle i))]
  rw [Finset.sum_range_succ', h0, polyOf, add_comm, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.monomial (k + 1) ((Q i).coeff (k + 1))) (ht i)]
  simp

end Polynomials

variable [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (h : ℂ) (ω : I → ℤ)
  (top : I × ℂˣ →₀ ℤ) (ht : I → ℕ)

/-- The constant `q_i^{ht_i} q^{-(ω_i, ω)}`. -/
noncomputable def shiftConst (i : I) : ℂˣ :=
  (q ^ C.d i) ^ ht i *
    Units.mk0 (Complex.exp (-h * (weightPairing C (Pi.single i 1) ω : ℂ))) (Complex.exp_ne_zero _)

/-- The value of the constant. -/
theorem coe_shiftConst (i : I) : (shiftConst C q h ω ht i : ℂ) =
    ((q : ℂ) ^ C.d i) ^ ht i * Complex.exp (-h * (weightPairing C (Pi.single i 1) ω : ℂ)) := by
  simp [shiftConst]

section Ring

variable {S S' : Type*} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

/-- The series `g_i = Q_i f_i` of the coefficients `c` of the `Q_i`. -/
noncomputable def modelSeries (c : (Σ i, Fin (ht i)) → S) (i : I) : PowerSeries S :=
  (polyOf ht c i : PowerSeries S) * (baxterSeries C q top i).map (algebraMap ℂ S)

/-- The series `f_i` starts with `1`. -/
theorem constantCoeff_baxterSeries (i : I) : constantCoeff (baxterSeries C q top i) = 1 := by
  rw [baxterSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, expCoeff_zero]

/-- The series `g_i` starts with `1`. -/
theorem constantCoeff_modelSeries (c : (Σ i, Fin (ht i)) → S) (i : I) :
    constantCoeff (modelSeries C q top ht c i) = 1 := by
  rw [modelSeries, map_mul, Polynomial.constantCoeff_coe, coeff_zero_polyOf, one_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_baxterSeries, map_one]

/-- The q-character with `Y_{i,a}` replaced by `q_i^{ht_i} a_i u_i g_i(z a q_i⁻¹) / g_i(z a q_i)`,
`c` being the coefficients of the `Q_i`. -/
noncomputable def eigenSeries (u : I → Sˣ) (c : (Σ i, Fin (ht i)) → S) (V : TypeOneModule C q) :
    PowerSeries S :=
  ratioSum (qCharacter C q V).coeff fun x =>
    ratioUnit (Units.map (algebraMap ℂ S).toMonoidHom (shiftConst C q h ω ht x.1) * u x.1)
      (algebraMap ℂ S ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
      (algebraMap ℂ S ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
      (modelSeries C q top ht c x.1) (constantCoeff_modelSeries C q top ht c x.1)

/-- An algebra map carries the series to that of the images. -/
theorem map_eigenSeries (g : S →ₐ[ℂ] S') (u : I → Sˣ) (c : (Σ i, Fin (ht i)) → S)
    (V : TypeOneModule C q) :
    PowerSeries.map g.toRingHom (eigenSeries C q h ω top ht u c V) =
      eigenSeries C q h ω top ht (fun i => Units.map g.toRingHom.toMonoidHom (u i)) (g ∘ c) V := by
  rw [eigenSeries, map_ratioSum, eigenSeries]
  congr 1
  funext x
  have hG : PowerSeries.map g.toRingHom (modelSeries C q top ht c x.1) =
      modelSeries C q top ht (g ∘ c) x.1 := by
    rw [modelSeries, modelSeries, map_mul, ← Polynomial.polynomial_map_coe, map_polyOf,
      ← RingHom.comp_apply, ← PowerSeries.map_comp,
      show g.toRingHom.comp (algebraMap ℂ S) = algebraMap ℂ S' from g.comp_algebraMap]
    rfl
  rw [map_ratioUnit _ _ _ _ _ _ (hG ▸ constantCoeff_modelSeries C q top ht _ x.1), map_mul]
  congr 1
  · exact congrArg (· * _) (Units.ext (g.commutes _))
  · exact g.commutes _
  · exact g.commutes _

end Ring

section Field

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- The quotient of Laurent series that replaces the q-character of `V`, for given `u` and `Q`. -/
noncomputable def spectrumSeries (u : I → F) (Q : I → Polynomial F) (V : TypeOneModule C q) :
    LaurentSeries F :=
  (qCharacter C q V).coeff.sum fun mon c => (c : LaurentSeries F) *
    mon.prod fun x e =>
      (HahnSeries.ofPowerSeries ℤ F (PowerSeries.C
          (algebraMap ℂ F (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
            Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ))) * u x.1)) *
        HahnSeries.ofPowerSeries ℤ F (rescale
          (algebraMap ℂ F ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹))
          ((Q x.1 : PowerSeries F) * (baxterSeries C q top x.1).map (algebraMap ℂ F))) /
        HahnSeries.ofPowerSeries ℤ F (rescale
          (algebraMap ℂ F ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1))
          ((Q x.1 : PowerSeries F) * (baxterSeries C q top x.1).map (algebraMap ℂ F)))) ^ e

/-- Over a field the series is the expansion of the quotient of Laurent series. -/
theorem ofPowerSeries_eigenSeries (u : I → Fˣ) (c : (Σ i, Fin (ht i)) → F)
    (V : TypeOneModule C q) :
    HahnSeries.ofPowerSeries ℤ F (eigenSeries C q h ω top ht u c V) =
      spectrumSeries C q h ω top ht (fun i => (u i : F)) (polyOf ht c) V := by
  rw [eigenSeries, ofPowerSeries_ratioSum, spectrumSeries]
  refine Finsupp.sum_congr fun mon _ => congrArg _ (Finsupp.prod_congr fun x _ => ?_)
  rw [ofPowerSeries_ratioUnit, Units.val_mul, ← coe_shiftConst]
  rfl

end Field

end GarsideBaxter.Transfer
